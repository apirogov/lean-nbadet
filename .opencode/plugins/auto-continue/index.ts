// Auto-continue plugin (OpenCode V2).
//
// Keeps an opencode work stretch running without the assistant stopping after
// every few minutes, while still respecting genuine blockers, decisions, user
// aborts, and a time box.
//
// Behaviour:
// - When a session goes idle, if the assistant's last message is a normal
//   progress report (not a blocker/decision request, not an abort), send a
//   continuation prompt so work proceeds.
// - A "stretch" starts at every real user prompt. After the configured number
//   of minutes (default 120), the plugin instead sends a single wrap-up prompt
//   asking for a progress summary; after that summary the session is allowed
//   to stop and wait for the user.
// - Subagent child sessions are never auto-continued.
//
// Config: read at RUNTIME (on every idle event) from
// `.opencode/auto-continue.json` (e.g. {"minutes": 120, "maxTurns": 200}),
// falling back to env AUTO_CONTINUE_MINUTES / AUTO_CONTINUE_MAX_TURNS, then to
// defaults (120 min, 200 turns). Because it is read per event, editing the
// JSON file takes effect immediately without restarting opencode (the plugin
// code itself is still loaded once at startup).
//
// Disabling: set {"disabled": true} (or {"enabled": false}) in the JSON file,
// or AUTO_CONTINUE_DISABLED=1 in the environment. When disabled the plugin
// does nothing on idle events (no continuation, no wrap-up). The flag is read
// per event, so it can be toggled without restarting opencode.
//
// Migration note: this is the OpenCode 2 port of the former V1 plugin. A V2
// plugin default-exports a definition with an `id` and a `setup(ctx)`; this
// one exports a plain `{ id, setup }` object so it has no npm dependency
// (`Plugin.define` is just a validating helper around the same shape). The old
// `chat.message` hook becomes `ctx.session.hook("prompt", ...)`, and the old
// `event` hook becomes `ctx.event.subscribe(...)`.

import { appendFileSync, readFileSync } from "node:fs"

const DBG = "/tmp/ac-debug.log"
const dbg = (m: string) => {
  try {
    appendFileSync(DBG, `${new Date().toISOString()} AC ${m}\n`)
  } catch {}
}

const MARKER = "[auto-continue]"

const CONTINUE_PROMPT = `${MARKER} Keep working on the current task. Do not stop to report progress or ask for confirmation. Build after every .lean edit (lake build), run scripts/check-quality.sh, and commit when green. Only stop if you are genuinely blocked (unfixable build/tool failure, missing information) or a decision only the user can make.`

const WRAPUP_PROMPT = `${MARKER} Time box reached. Do not start new work. NEVER revert or discard work: if the tree is mid-refactor and not green, commit it to a new WIP branch (git checkout -b wip/<name>; git add -A; git commit --no-verify). If it is green, commit on the current branch. Then write a concise progress summary: what was done this stretch, commit hashes, build/quality status, and the exact next step. Then end your turn and wait for the user.`

const BLOCKED_RE =
  /(genuinely blocked|i am blocked|i'm blocked|need(?:s)? (?:a |your )?decision|waiting for (?:your|the) (?:input|decision)|please (?:confirm|choose|decide)|requires? (?:your|a) decision|which (?:option|approach) (?:do you|should)|cannot proceed|can't proceed|unfixable)/i

const positive = (v: number) => (Number.isFinite(v) && v > 0 ? v : undefined)

interface Config {
  disabled: boolean
  stretchMs: number
  wrapupLeadMs: number
  maxTurns: number
}

/** Read the runtime config; `dir` is the opencode working directory. */
const readConfig = (dir: string): Config => {
  let file: Record<string, unknown> = {}
  try {
    file = JSON.parse(readFileSync(`${dir}/.opencode/auto-continue.json`, "utf8"))
  } catch {
    file = {}
  }
  const minutes =
    positive(Number(file.minutes)) ??
    positive(Number(process.env.AUTO_CONTINUE_MINUTES)) ??
    120
  const maxTurns =
    positive(Number(file.maxTurns)) ??
    positive(Number(process.env.AUTO_CONTINUE_MAX_TURNS)) ??
    200
  const envDisabled = ["1", "true", "yes"].includes(
    String(process.env.AUTO_CONTINUE_DISABLED ?? "").toLowerCase(),
  )
  const disabled =
    file.disabled === true || file.enabled === false || envDisabled
  return {
    disabled,
    stretchMs: minutes * 60_000,
    wrapupLeadMs: 5 * 60_000,
    maxTurns,
  }
}

export default {
  id: "auto-continue",
  async setup(ctx: any) {
    const directory = ctx.location.directory

    /** @type {Map<string, { start: number, turns: number, wrapping: boolean }>} */
    const stretches = new Map<
      string,
      { start: number; turns: number; wrapping: boolean }
    >()

    const state = (sid: string) => {
      let s = stretches.get(sid)
      if (!s) {
        s = { start: Date.now(), turns: 0, wrapping: false }
        stretches.set(sid, s)
      }
      return s
    }

    const lastAssistantText = async (sid: string) => {
      try {
        const msgs = await ctx.session.context({ sessionID: sid })
        if (!Array.isArray(msgs)) return { text: "", error: undefined as unknown }
        for (let i = msgs.length - 1; i >= 0; i--) {
          const m = msgs[i]
          if (m?.type !== "assistant") continue
          const text = (m.content ?? [])
            .filter((p) => p?.type === "text")
            .map((p) => (p as { text?: string }).text ?? "")
            .join("\n")
          return { text, error: (m as { error?: unknown }).error }
        }
      } catch {
        // On any failure, be conservative and do not auto-continue.
        return { text: "", error: { name: "unknown" } as unknown }
      }
      return { text: "", error: undefined as unknown }
    }

    const isChildSession = async (sid: string) => {
      try {
        const s = await ctx.session.get({ sessionID: sid })
        return Boolean(s?.parentID)
      } catch {
        return false
      }
    }

    const send = async (sid: string, text: string) => {
      dbg(`SEND ${text.slice(0, 25)}`)
      try {
        await ctx.session.prompt({ sessionID: sid, text })
      } catch (e) {
        console.error(`[auto-continue] failed to continue session ${sid}: ${String(e)}`)
      }
    }

    // V1 `chat.message` -> V2 prompt-admission hook. A real user prompt starts
    // a new stretch; our own continuation (which carries MARKER) does not.
    await ctx.session.hook("prompt", (event) => {
      const sid = event?.sessionID
      if (!sid) return
      const text = event?.prompt?.text ?? ""
      if (text.includes(MARKER)) return
      stretches.set(sid, { start: Date.now(), turns: 0, wrapping: false })
    })

    // V1 `event` hook -> V2 public event subscription.
    const controller = new AbortController()
    void (async () => {
      try {
        for await (const event of ctx.event.subscribe({
          types: ["session.execution.succeeded", "session.idle"],
          signal: controller.signal,
        })) {
          // This OpenCode build emits `session.execution.succeeded` when a turn
          // completes; `session.idle` is not delivered to plugins here, so accept
          // both (and only act when the assistant actually stopped without error).
          if (
            event?.type !== "session.execution.succeeded" &&
            event?.type !== "session.idle"
          )
            continue
          const sid = event.data?.sessionID
          if (!sid) continue
          if (await isChildSession(sid)) continue

          const { disabled, stretchMs, wrapupLeadMs, maxTurns } = readConfig(directory)
          if (disabled) continue // hook disabled via config/env: never auto-continue

          const s = state(sid)
          const { text, error } = await lastAssistantText(sid)
          dbg(`IDLE sid=${sid} turns=${s.turns} err=${!!error} blocked=${BLOCKED_RE.test(text)} elapsed=${Date.now() - s.start} ${(error ? String((error as any)?.name ?? error) : "")}`)
          if (s.turns >= maxTurns) continue
          if (error) continue // aborted by the user / errored: stay stopped
          if (BLOCKED_RE.test(text)) continue // genuine blocker or decision

          const elapsed = Date.now() - s.start

          if (s.wrapping) continue // wrap-up summary written: stop and wait

          if (elapsed >= stretchMs - wrapupLeadMs) {
            s.wrapping = true
            s.turns += 1
            await send(sid, WRAPUP_PROMPT)
            continue
          }

          s.turns += 1
          await send(sid, CONTINUE_PROMPT)
        }
      } catch (e) {
        if (!controller.signal.aborted) {
          console.error(`[auto-continue] event loop error: ${String(e)}`)
        }
      }
    })()

    return () => controller.abort()
  },
}
