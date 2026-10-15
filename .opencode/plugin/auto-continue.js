// Auto-continue plugin: keeps an opencode work stretch running without the
// assistant stopping after every few minutes, while still respecting genuine
// blockers, decisions, user aborts, and a time box.
//
// Behaviour:
// - When a session goes idle, if the assistant's last message is a normal
//   progress report (not a blocker/decision request, not an abort), send a
//   continuation prompt so work proceeds.
// - A "stretch" starts at every real user message.  After the configured
//   number of minutes (default 120), the plugin instead sends a single
//   wrap-up prompt asking for a progress summary; after that summary the
//   session is allowed to stop and wait for the user.
// - Subagent child sessions are never auto-continued.
//
// Config: read at RUNTIME (on every idle event) from
// `.opencode/auto-continue.json` (e.g. {"minutes": 120, "maxTurns": 200}),
// falling back to env AUTO_CONTINUE_MINUTES / AUTO_CONTINUE_MAX_TURNS, then
// to defaults (120 min, 200 turns).  Because it is read per event, editing the
// JSON file takes effect immediately without restarting opencode (the plugin
// code itself is still loaded once at startup).
//
// Disabling: set {"disabled": true} (or {"enabled": false}) in the JSON file,
// or AUTO_CONTINUE_DISABLED=1 in the environment.  When disabled the plugin
// does nothing on idle events (no continuation, no wrap-up).  The flag is read
// per event, so it can be toggled without restarting opencode.

import { readFileSync } from "node:fs"

const MARKER = "[auto-continue]"

const CONTINUE_PROMPT = `${MARKER} Keep working on the current task. Do not stop to report progress or ask for confirmation. Build after every .lean edit (lake build), run scripts/check-quality.sh, and commit when green. Only stop if you are genuinely blocked (unfixable build/tool failure, missing information) or a decision only the user can make.`

const WRAPUP_PROMPT = `${MARKER} Time box reached. Do not start new work. NEVER revert or discard work: if the tree is mid-refactor and not green, commit it to a new WIP branch (git checkout -b wip/<name>; git add -A; git commit --no-verify). If it is green, commit on the current branch. Then write a concise progress summary: what was done this stretch, commit hashes, build/quality status, and the exact next step. Then end your turn and wait for the user.`

const BLOCKED_RE =
  /(genuinely blocked|i am blocked|i'm blocked|need(?:s)? (?:a |your )?decision|waiting for (?:your|the) (?:input|decision)|please (?:confirm|choose|decide)|requires? (?:your|a) decision|which (?:option|approach) (?:do you|should)|cannot proceed|can't proceed|unfixable)/i

const positive = (v) => (Number.isFinite(v) && v > 0 ? v : undefined)

/** Read the runtime config; `dir` is the opencode working directory. */
const readConfig = (dir) => {
  let file = {}
  try {
    file = JSON.parse(readFileSync(`${dir}/.opencode/auto-continue.json`, "utf8"))
  } catch {
    file = {}
  }
  const minutes = positive(Number(file.minutes)) ??
    positive(Number(process.env.AUTO_CONTINUE_MINUTES)) ?? 120
  const maxTurns = positive(Number(file.maxTurns)) ??
    positive(Number(process.env.AUTO_CONTINUE_MAX_TURNS)) ?? 200
  const envDisabled = ["1", "true", "yes"].includes(
    String(process.env.AUTO_CONTINUE_DISABLED ?? "").toLowerCase(),
  )
  const disabled = file.disabled === true || file.enabled === false || envDisabled
  return {
    disabled,
    stretchMs: minutes * 60_000,
    wrapupLeadMs: 5 * 60_000,
    maxTurns,
  }
}

export const AutoContinuePlugin = async ({ client, directory }) => {
  /** @type {Map<string, { start: number, turns: number, wrapping: boolean }>} */
  const stretches = new Map()

  const state = (sid) => {
    let s = stretches.get(sid)
    if (!s) {
      s = { start: Date.now(), turns: 0, wrapping: false }
      stretches.set(sid, s)
    }
    return s
  }

  const lastAssistantText = async (sid) => {
    try {
      const res = await client.session.messages({ path: { id: sid } })
      const msgs = res?.data ?? res
      if (!Array.isArray(msgs)) return { text: "", error: undefined }
      for (let i = msgs.length - 1; i >= 0; i--) {
        const m = msgs[i]
        if (m?.info?.role !== "assistant") continue
        const text = (m.parts ?? [])
          .filter((p) => p?.type === "text")
          .map((p) => p.text ?? "")
          .join("\n")
        return { text, error: m.info?.error }
      }
    } catch {
      // On any failure, be conservative and do not auto-continue.
      return { text: "", error: { name: "unknown" } }
    }
    return { text: "", error: undefined }
  }

  const isChildSession = async (sid) => {
    try {
      const res = await client.session.get({ path: { id: sid } })
      const s = res?.data ?? res
      return Boolean(s?.parentID)
    } catch {
      return false
    }
  }

  const send = async (sid, text) => {
    try {
      await client.session.prompt({
        path: { id: sid },
        body: { parts: [{ type: "text", text }] },
      })
    } catch (e) {
      await client.app
        .log({
          body: {
            service: "auto-continue",
            level: "error",
            message: `failed to continue session ${sid}: ${String(e)}`,
          },
        })
        .catch(() => {})
    }
  }

  return {
    "chat.message": async (input, output) => {
      const sid = input?.sessionID
      if (!sid) return
      const parts = output?.parts ?? []
      const text = parts
        .filter((p) => p?.type === "text")
        .map((p) => p.text ?? "")
        .join("\n")
      if (text.includes(MARKER)) return // our own continuation
      // A real user message starts a new stretch.
      stretches.set(sid, { start: Date.now(), turns: 0, wrapping: false })
    },

    event: async ({ event }) => {
      if (event?.type !== "session.idle") return
      const sid = event.properties?.sessionID
      if (!sid) return
      if (await isChildSession(sid)) return

      const { disabled, stretchMs, wrapupLeadMs, maxTurns } = readConfig(directory)
      if (disabled) return // hook disabled via config/env: never auto-continue

      const s = state(sid)
      if (s.turns >= maxTurns) return

      const { text, error } = await lastAssistantText(sid)
      if (error) return // aborted by the user / errored: stay stopped
      if (BLOCKED_RE.test(text)) return // genuine blocker or decision

      const elapsed = Date.now() - s.start

      if (s.wrapping) return // wrap-up summary written: stop and wait

      if (elapsed >= stretchMs - wrapupLeadMs) {
        s.wrapping = true
        s.turns += 1
        await send(sid, WRAPUP_PROMPT)
        return
      }

      s.turns += 1
      await send(sid, CONTINUE_PROMPT)
    },
  }
}

export default AutoContinuePlugin
