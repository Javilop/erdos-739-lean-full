# WP-D progress (final model and graph half: T9, T10, T11)

Plan: LEAN-PIECES-PLAN.md §4–§5. Directories: `E739/Final/`, `E739/Graph/`, plus `E739/Interfaces.lean`.

**State: paused at a checkpoint (2026-12-25 18:25 UTC), on the coordinator's budget pause. #739 is now second priority behind #1154.**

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
  (`Graph.GI_d`). `statement_of : Contract Hyp → Open → Hyp → Statement` is proved.
- Open WP-D obligations (named hypotheses in `E739.Final.Open`, not axioms): `cut` (T9) and `graph` (T10).

## CI state
| Commit | Workflow | Result |
| --- | --- | --- |
| 1381b42 (main) | wpd.yml | failure: `IsOmega` not imported in Interfaces.lean |
| e2d6ec8 (main) | wpd.yml | **success**: E739.Interfaces, E739.Graph.Basic, E739.Final.Statement build |
| 1381b42, e2d6ec8 (main) | build.yml (WP-A, full build + audit) | cancelled by newer pushes; BridgeObligation (BZ and YM in one file) not yet checked |
| wpd-cut (branch) | wpd.yml, manual run 51828449220 | started at the checkpoint, result not yet read |

YM build cost in CI: the WP-D closure of about 230 YM modules builds from source in about 1 minute.
With the cache, the WP-D build step takes seconds, and a whole run takes about 5 minutes (mostly cache restore and save).

## Log
| Time (UTC) | Event | Lines | Theorems |
| --- | --- | --- | --- |
| 2026-12-25 17:45 | start; plan, Layer 1, BZ, YM read through `gh api` | 0 | 0 |
| 2026-12-25 17:55 | design: YM as base for T9/T10; long pole reported to main | 0 | 0 |
| 2026-12-25 18:02 | push 1381b42: Interfaces, Graph/Basic, Final/Statement, Final/BridgeObligation; YM require; fast CI job | 330 | 3 |
| 2026-12-25 18:15 | push e2d6ec8: import fix; three WP-D modules green in CI | 331 | 3 |
| 2026-12-25 18:20 | `E739/Final/Cut.lean` (T9 cut, whole proof of `Open.cut`) pushed to branch `wpd-cut` | +391 | +37 |

## Open items and size estimates
| Item | Status | Estimate |
| --- | --- | --- |
| **T9 cut**, `Open.cut` (least inaccessible ρ ≤ θ, `V_ρ ⊨ ZFC`, GCH, no inaccessible, `C(κ)` transfer) | Complete proof written, sorry-free: `E739/Final/Cut.lean` on branch `wpd-cut`. Not yet elaborated in CI, so the YM signatures are unconfirmed. Merge to main once wpd.yml is green. | 1–3 CI iterations (about 1–2 h) |
| **T10 graph half**, `Open.graph` (internal Theorem 4: Lemma function/lemma5, Prop test, Lemma limit with König, countable step, induction on chromatic number) | Not started. Notions are in `Graph/Basic.lean`. | 4k–8k lines; at 100–150 lines/h with CI-only compilation, 30–60 agent-hours. Long pole of #739. |
| **BZ→YM bridge**, `BZBridge` | Statement done; **unowned**. Translate BZ `Formula.sat` and its ZFC axiom list to YM `Formula.satisfies` and YM's `ZFC`, axiom by axiom, including the separation and replacement schemes. | 1.5k–3k lines, 12–25 h |
| `Contract` (forcing T1–T8 plus the §9 forcing steps: Col(ω,u₀), F×D×T, four successors, exhaustion, GCH) | WP-A/B/C; WP-D consumes it only through `FinalExtension` | outside WP-D |
| Optional: syntactic `Con(ZFC+huge) → Con(ZFC+GCH+GI)` via YM `consistent_of_models` (GI as a YM sentence) | not started | 300–600 lines |
| Optional: vendor Layer 1 (fc32105) under `E739/Layer1/` and link `FinalModel θ` to `Graph.FinalModel_d` | not started | about 200 lines |

## Pace
- About 330 lines in the first 75 minutes (including design and the reuse search). Cut.lean, 391 lines, took about 1 h but is not yet checked.
- Realistic sustained pace with CI-only compilation: 100–150 checked lines per hour.

## Blockers and risks
- T10 is the long pole: Layer 1's 1,243 lines are Mathlib level. Inside a model, every cardinal fact
  goes through YM's API.
- BZBridge has no owner. Until someone owns it, the forcing packages must deliver the YM form of `Contract` directly.
- BridgeObligation imports both YM and BZ/Mathlib; whether they coexist is still unchecked (WP-A's build.yml runs were cancelled).
- Security reviews before each push: VERDICT PASS for 1381b42, e2d6ec8, wpd-cut and this checkpoint. One LOW finding (YM release
  archives fetched by preferReleaseBuild) has been fixed by WP-A in c4a712d.
