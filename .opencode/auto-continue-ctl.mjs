#!/usr/bin/env node
// Control the auto-continue hook config (.opencode/auto-continue.json).
//
// Usage:
//   node .opencode/auto-continue-ctl.mjs on        # enable the hook
//   node .opencode/auto-continue-ctl.mjs off       # disable the hook
//   node .opencode/auto-continue-ctl.mjs status    # print current config
//   node .opencode/auto-continue-ctl.mjs 60        # set timebox to 60 minutes
//   node .opencode/auto-continue-ctl.mjs minutes 60
//
// The plugin reads this JSON at runtime, so changes take effect immediately.

import { readFileSync, writeFileSync } from "node:fs"
import { fileURLToPath } from "node:url"
import { dirname, join } from "node:path"

const here = dirname(fileURLToPath(import.meta.url))
const configPath = join(here, "auto-continue.json")

let cfg = {}
try {
  cfg = JSON.parse(readFileSync(configPath, "utf8"))
} catch {
  cfg = {}
}

const args = process.argv.slice(2)
const cmd = String(args[0] ?? "status").toLowerCase()
const isPositive = (v) => Number.isFinite(Number(v)) && Number(v) > 0

const save = () => writeFileSync(configPath, JSON.stringify(cfg, null, 2) + "\n")

switch (cmd) {
  case "on":
  case "enable":
  case "true":
    cfg.disabled = false
    delete cfg.enabled
    save()
    break
  case "off":
  case "disable":
  case "false":
    cfg.disabled = true
    delete cfg.enabled
    save()
    break
  case "status":
    break
  case "minutes":
  case "timebox": {
    const n = Number(args[1])
    if (!isPositive(n)) {
      console.error("usage: auto-continue-ctl.mjs minutes <positive number>")
      process.exit(1)
    }
    cfg.minutes = n
    save()
    break
  }
  default: {
    if (isPositive(cmd)) {
      cfg.minutes = Number(cmd)
      save()
    } else {
      console.error(`unknown argument: ${cmd} (expected on | off | status | <minutes>)`)
      process.exit(1)
    }
  }
}

const enabled = cfg.disabled !== true && cfg.enabled !== false
const minutes = isPositive(cfg.minutes) ? Number(cfg.minutes) : 120
const maxTurns = isPositive(cfg.maxTurns) ? Number(cfg.maxTurns) : 200
console.log(
  `auto-continue: ${enabled ? "ENABLED" : "DISABLED"} (minutes=${minutes}, maxTurns=${maxTurns})`,
)
