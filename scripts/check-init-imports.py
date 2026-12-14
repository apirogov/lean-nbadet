#!/usr/bin/env python3
"""Check that every library module transitively imports `Cslib.Init`.

CSLib requires all of its modules to see the shared init module (linters,
tactics, and attributes).  This project follows the same convention: every
`LeanNbadet` module must reach `Cslib.Init` through the local import graph.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

LIBRARIES = (Path("LeanNbadet"), Path("LeanNbadetExec"))
IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)


def module_name(path: Path) -> str:
    return ".".join(path.with_suffix("").parts)


def main() -> int:
    modules: dict[str, list[str]] = {}
    for library in LIBRARIES:
        for path in sorted(library.rglob("*.lean")):
            text = path.read_text(encoding="utf-8")
            modules[module_name(path)] = IMPORT_RE.findall(text)

    reverse: dict[str, list[str]] = {}
    for name, imports in modules.items():
        for imported in imports:
            reverse.setdefault(imported, []).append(name)

    local = set(modules)
    seen: set[str] = set()
    stack = ["Cslib.Init"]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        stack.extend(reverse.get(name, ()))

    missing = sorted(local - seen)
    if missing:
        print("error: the following modules do not transitively import `Cslib.Init`:", file=sys.stderr)
        for name in missing:
            print(f"  {name}", file=sys.stderr)
        return 1

    print(f"Init imports OK: all {len(local)} library modules reach `Cslib.Init`.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
