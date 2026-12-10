#!/usr/bin/env python3
"""Control the auto-continue hook config (.opencode/auto-continue.json).

Usage:
  python3 .opencode/auto-continue-ctl.py on        # enable the hook
  python3 .opencode/auto-continue-ctl.py off       # disable the hook
  python3 .opencode/auto-continue-ctl.py status    # print current config
  python3 .opencode/auto-continue-ctl.py 60        # set timebox to 60 minutes
  python3 .opencode/auto-continue-ctl.py minutes 60

The plugin reads this JSON at runtime, so changes take effect immediately.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONFIG = HERE / "auto-continue.json"


def positive(value: object) -> float | None:
    try:
        number = float(value)  # type: ignore[arg-type]
    except (TypeError, ValueError):
        return None
    return number if number > 0 else None


def load() -> dict[str, object]:
    try:
        data = json.loads(CONFIG.read_text())
    except (OSError, json.JSONDecodeError):
        return {}
    return data if isinstance(data, dict) else {}


def save(cfg: dict[str, object]) -> None:
    CONFIG.write_text(json.dumps(cfg, indent=2) + "\n")


def main() -> int:
    cfg = load()
    args = sys.argv[1:]
    cmd = str(args[0] if args else "status").lower()

    if cmd in ("on", "enable", "true"):
        cfg["disabled"] = False
        cfg.pop("enabled", None)
        save(cfg)
    elif cmd in ("off", "disable", "false"):
        cfg["disabled"] = True
        cfg.pop("enabled", None)
        save(cfg)
    elif cmd == "status":
        pass
    elif cmd in ("minutes", "timebox"):
        value = positive(args[1]) if len(args) > 1 else None
        if value is None:
            print("usage: auto-continue-ctl.py minutes <positive number>", file=sys.stderr)
            return 1
        cfg["minutes"] = value
        save(cfg)
    else:
        if positive(cmd) is not None:
            cfg["minutes"] = positive(cmd)
            save(cfg)
        else:
            print(f"unknown argument: {cmd} (expected on | off | status | <minutes>)", file=sys.stderr)
            return 1

    enabled = cfg.get("disabled") is not True and cfg.get("enabled") is not False
    minutes = positive(cfg.get("minutes")) or 120
    max_turns = positive(cfg.get("maxTurns")) or 200
    state = "ENABLED" if enabled else "DISABLED"
    print(f"auto-continue: {state} (minutes={minutes:g}, maxTurns={max_turns:g})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
