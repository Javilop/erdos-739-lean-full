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
| 2026-12-25 18:43 | toolkit `TowerIter` (T2 d, two-step part of Eskew 2.9): `IterLift` (the filter `K̂` read through the first lift) and `IterLift.lift` (a tower lift for BZ's `OrderName.iter`); `E29` restated as a tower lift; `E29.of_iter` | 235 | 5 |
| 2026-12-25 18:50 | toolkit `TowerLos` (T2 shared): pressing down, ordinals and subsets of `j '' δ` represented, `j κ ≤ l` | 147 | 7 |
| 2026-12-25 18:55 | `Hypothesis.lean`: `HypReflect` (`Hyp` + the reflection of §6) for use while T2 (c) is open; toolkit pin bumped to 926767a (CI green) | 15 | 1 |
| 2026-12-25 18:57 | toolkit `TowerLos` (ee76362): order isomorphisms and regularity (`CofinalFull`) reflect along samples, both directions | 118 | 4 |
| 2026-12-25 19:12 | toolkit `CollapsePull` + `TowerSample` (39792cf; T2 d, E 2.9 piece (ii)): pullback of `R(m,l)` conditions along coordinate embeddings, `restrictK : R(m,λ) → R(m,κ)`; samples as embeddings (`samp`, `nice_ae`, regular labels in order-type form, normality for nodes and positions). Paused here on main's request | 704 | 40 |

Measured rate so far: about 2200 lines of Lean in about 95 minutes of writing (the
proof-heavy collapse transport runs at about 350 lines/hour). Code is compiled locally
against Mathlib fc4f59e and an interface mock of the BZ signatures, then built on real BZ in
CI (toolkit CI green through ee76362; 39792cf pending at pause time; axiom audit clean).

## T2 status and what remains (paused 19:12 UTC)
- (a) towers in measure form: done (`Tower`, `AlmostHuge`).
- (b) huge ⇒ tower: done (`Huge.tower`, `Huge.normal`).
- (c) reflection (paper §6, E p. 17): stated only (`Huge.ReflectsTowers`, `HypReflect`). The
  proof is a Łoś argument for the ultrapower by the huge measure (represent the length-`l`
  tower at almost every sample). `TowerLos` has the first layer (pressing down; ordinals,
  subsets, isomorphisms and regularity are represented). Estimate 3k–5k lines.
- (d) Eskew 2.9, three pieces:
  (i) consumer side: done. `TowerLift` ⇒ `LiftHom` ⇒ forced `C(κ)`
  (`TowerLift.forcedCentered_crit`, `GapLift.centered`); two-step glue `IterLift.lift`,
  `E29.of_iter`.
  (ii) first factor `j(R(m,κ)) = R(m,λ)` as a `TowerFactor (frame m κ) (frame m λ) 𝒯 restrictK`:
  in progress. Done: `CollapsePull` (pullback along `Emb`, counting bounds, `restrictK`) and
  `TowerSample` (`samp` for nice samples, `nice_ae`, `sampF_inter`/`mem_D_inter`,
  `diagonal_node`/`diagonal_pos`, `regLabel_iff_cofinalFull`). **Stopped before** module
  `TowerCollapse`. Next steps, in order:
  1. `Supp c γ` and the stage of `c` (above the support and above `κ`).
  2. `pullVal_inter`.
  3. Łoś for the two counting clauses (`exists_code`: injections into `Iio z` with
     `ord z < lab t`, closed under almost every sample by `diagonal_node`/`diagonal_pos`).
  4. `Good`, `repF`, `map`; `mono`; `master` (via `exists_bound` and `ae_subset`).
  5. `refine`: decode a representative into a condition of `R(m,λ)`. This needs `bounded`,
     `press`, uniqueness via `pos_injective`, a preimage of positions (`Emb.exists_pos`),
     and backward Łoś for the counts.
  Remaining estimate: 700–1100 lines.
  (iii) the filter `K̂` (`IterLift`): master conditions from directed infima, `λ`-cc of
  `j(Q)` in `M[Ĝ]`, a count of `λ` dense sets, and a length-`λ` recursion with closure.
  Estimate 1.5k–3k lines.
- (e) `D` as `R × C` with `C` `κ`-centered: part of `GapLift`; needs WP-C's Lemma `term`
  and Lemma `center`.

## Blockers and risks
- T2 (c)–(e) is the long pole: about 6k–10k lines in total (estimates above); reported to
  main at 18:25 and 18:41.
- No blocker. Lean-full CI builds the toolkit BV package through `subDir` (run 51829126946
  green).
