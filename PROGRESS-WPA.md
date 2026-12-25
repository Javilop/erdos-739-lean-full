# WP-A progress (large-cardinal core: T1, T2, T5, T6)

Plan: LEAN-PIECES-PLAN.md §4–§5 (T1, T2, T5, T6; toolkit pieces G3, G5).

| Time (UTC) | Event | Lines | Theorems |
| --- | --- | --- | --- |
| 2026-12-25 17:45 | start; plan read; bases read through `gh api` | 0 | 0 |
| 2026-12-25 17:55 | lakefile with the pinned bases, CI (build, pins, sorry scan, axiom audit), smoke test | 0 | 0 |
| 2026-12-25 18:09 | toolkit `ForcingToolkit/BV/LargeCardinal/{Centered,ForcedIdeal,Preserve,IdealFromLift}` (G5): `CenteredBy`, forced `C(κ)`, T6 Lemma preserve, T5 core `LiftHom.forcedCentered`, `LiftFilter.toLiftHom`; CI green on real BZ, axiom audit clean | 615 | 31 |
| 2026-12-25 18:15 | toolkit `Huge` (G3, T1): huge measures over BZ samples, inaccessibility, `TwoHuge.toHuge` | 94 | 6 |
| 2026-12-25 18:22 | toolkit `Tower` (G3, T2a/b): almost-huge towers in measure form, `Huge.tower`, derived normal measure | 190 | 12 |
| 2026-12-25 18:30 | `E739/LargeCardinal/Hypothesis.lean` (T1 adapter): `Hyp` = GCH + huge, for WP-D's `Contract Hyp` | 52 | 3 |
| 2026-12-25 18:34 | toolkit `TowerLift` (T2 d, consumer half): direct-limit `LiftFilter`/`Factor`, BZ's lemmas re-proved, `TowerLift.forcedCentered_crit`, canonical representative of `κ` | 425 | 22 |
| 2026-12-25 18:40 | `E739/LargeCardinal/Gap.lean`: `GapLift R κ` (WP-A's interface for Lemma `gap`) and `GapLift.centered`; toolkit pin bumped to 6094341 (includes WP-B's Radin fix 4622705) | 55 | 1 |

Measured rate so far: about 950 lines of Lean in 45 minutes of writing, compiled locally
against Mathlib fc4f59e and an interface mock of the BZ signatures, then built on real BZ in CI.

## Plan for T2 (long pole)
- (a) towers in measure form: done (`Tower`).
- (b) huge ⇒ tower: done (`Huge.tower`).
- (c) reflection (paper §6, E p. 17): measure-one many `α < β` with `α` almost huge to `β`.
  Needs a Łoś-type transport of the tower along the samples; stated as a `Prop` obligation.
- (d) tower lifting (E 2.9): `TowerLift` (direct-limit `LiftFilter`) ⇒ `LiftHom`; and a
  tower `Factor` ⇒ `TowerLift`. The construction of the factor from `(κ,λ)`-niceness is the
  remaining obligation.
- (e) the quotient `D` presented as `R × C` (needs WP-C's Lemma term): `Prop` obligation.

## Blockers and risks
- T2 (c)–(e) is the long pole: about 3k–6k lines; reported to main at 18:25.
- No blocker. Lean-full CI depends on the toolkit BV package through `subDir`; first run pending.
