# WP-D progress (final model and graph half: T9, T10, T11)

Plan: LEAN-PIECES-PLAN.md §4–§5. Directories: `E739/Final/`, `E739/Graph/`, plus `E739/Interfaces.lean`.

## Design
- The final model is a first-order membership structure of lanxinge/YesMetaZFC@fdf328e (YM).
  YM proves cardinal arithmetic inside arbitrary models of ZFC. BZ has no internal cardinal
  arithmetic, and chromatic numbers are not absolute, so T10 has to be done inside the model.
- Contract with the forcing packages: `E739.Contract Hyp` (Interfaces.lean). It asks for a model
  `N` of ZFC with `FinalExtension N`: an inaccessible θ, GCH below θ, and `C(κ)` at every
  successor κ < θ.
- Separate obligation, BZ→YM bridge: `E739.Final.BZBridge` (Final/BridgeObligation.lean). It says
  BZ's `ModelsZFC M` gives YM's `Models ZFC` for `ofBZ M`. `ContractBZ.toContract` turns the BZ form
  of the contract into the YM form. Owner: not yet assigned.
- Target (T11): `E739.Final.Statement`, a model of YM's `ZFC_GCH` in which GI holds internally
  (`Graph.GI_d`). `statement_of : Contract Hyp → Open → Hyp → Statement`.
- Open WP-D obligations (named hypotheses in `E739.Final.Open`, not axioms): `cut` (T9) and `graph` (T10).

## Log
| Time (UTC) | Event | Lines | Theorems |
| --- | --- | --- | --- |
| 2026-12-25 17:45 | start; plan, Layer 1, BZ, YM read through `gh api` | 0 | 0 |
| 2026-12-25 18:15 | design: YM as base for T9/T10; long pole reported to main | 0 | 0 |
| 2026-12-25 19:10 | Interfaces, Graph/Basic, Final/Statement, Final/BridgeObligation; YM require; fast CI job | 330 | 3 |

## Obligations
| Item | Status |
| --- | --- |
| `Contract` (forcing packages) | open: WP-A/B/C |
| `BZBridge` (separate) | open: owner to be assigned |
| `Open.cut` (T9 cut at least inaccessible ρ, V_ρ ⊨ ZFC + FinalModel_d) | open: WP-D, next |
| `Open.graph` (T10 internal Theorem 4) | open: WP-D, long pole (4k–8k+ lines) |
| T9 forcing steps (Col(ω,u₀), F×D×T, four successors, exhaustion, GCH) | inside `Contract`; need WP-B/WP-C interfaces |

## Pace
- To be measured once the YM build time in CI is known. YM modules are only built in CI (rule 3).

## Blockers and risks
- T10 is the long pole: Layer 1's 1,243 lines are Mathlib level. Inside a model, every cardinal fact
  goes through YM's API. Estimate: 4k–8k+ lines.
- YM closure for WP-D: about 400 modules and 86k lines, built in CI only. Its build time is not yet measured.
- Files that import both YM and Mathlib/BZ (BridgeObligation) may meet syntax clashes. Checked in CI.
