# LeanNbadet

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi automata → deterministic parity automata) and its
optimizations, following Anton Pirogov's PhD thesis
*"Determinization and Ambiguity of Classical and Probabilistic Büchi Automata"*.

## Status

Skeleton. Builds clean against `leanprover/lean4:v4.31.0-rc2` on top of
[`leanprover/cslib`](https://github.com/leanprover/cslib) (Computer Science
Library: deterministic automata, ω-words, ω-acceptors) and `mathlib4`.

See **[`MASTER_PLAN.md`](./MASTER_PLAN.md)** for the full roadmap, scope,
module layout, design decisions, and the Lean-for-Haskellers reading guide.

## Build

```bash
cd lean-nbadet
lake build           # build the library
lake build LeanNbadet.Parity   # build a single module
```

First build fetches `cslib` (pinned git dep) and reuses the mathlib cache.
The dependency footprint is large (mathlib); subsequent builds are fast.

## Layout

```
lean-nbadet/
├── lakefile.toml          # project + cslib git dependency (pinned)
├── lean-toolchain         # leanprover/lean4:v4.31.0-rc2
├── LeanNbadet.lean        # library root (re-exports modules)
└── LeanNbadet/
    ├── Basic.lean         # placeholder
    └── Parity.lean        # calibration slice: DPA defn + "DBA is a parity" (WIP)
```
