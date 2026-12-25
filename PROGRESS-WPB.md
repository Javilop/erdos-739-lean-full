# WP-B progress (Radin forcing: T7; B1 generic core, B2 interleaving)

Plan: LEAN-PIECES-PLAN.md §4–§5 (T7). Generic pieces go to `Javilop/lean-forcing-toolkit`,
`ForcingToolkit/BV/Radin/` (B1); paper-specific code goes to `E739/Radin/` (B2).

| Time (UTC) | Event | Lines | Declarations |
| --- | --- | --- | --- |
| 2026-12-25 17:45 | start; plan, paper §7–§9 read; bases (BZ, PL, XC, TauCeti) read through `gh api` | 0 | 0 |
| 2026-12-25 18:16 | toolkit `Radin/{PrikryType,System,Cond,DirectClosure,Centered,Split,Prikry,Bridge}` (a8b7d48; CI green, 492 declarations audited, 0 violations) | 1661 | 135 |
| 2026-12-25 18:22 | toolkit `Radin/Bridge`: BZ `Distributes` from the Prikry property (50f59e6) | 1681 | 137 |
| 2026-12-25 18:25 | `E739/Radin/Interface.lean`: the facts §§8–9 use, in BZ and Mathlib vocabulary (daa5d03) | 139 | 9 |
| 2026-12-25 18:35 | `Interface.lean` on the toolkit (pinned 13c45a9 by WP-A): duplicates dropped; Cor. 6.7 over a small factor now proved (`Facts.smallFactor`) (0a041cf) | 135 | 8 |
| 2026-12-25 18:31 | **correctness fix** (toolkit 4622705): `Decides D q` is now "D dense below q, or no extension of q in D"; the old "q ∈ D or ..." is false for nontrivial Prikry/Radin forcing, so the old `PrikryAt` was unsatisfiable. BZ `Distributes` corollaries removed (Radin forcing is not distributive); replaced by `DecisiveAt.read` (names for small subsets agree with ground sets) | 1700 | 138 |
| 2026-12-25 18:40 | `Interface.lean` on the corrected toolkit (pin 6094341 by WP-A): `smallFactor` decides sections, new `Facts.read` | 147 | 9 |
| 2026-12-25 19:05 | **toolkit b6c9e77: the Prikry property of Radin forcing, unconditionally** (`Radin/{Ops,Limit,Top}`, `System.limit`, `Bridge.prikryProperty`; CI green, 741 declarations audited, 0 violations) | 2761 | 217 |

Measured rate: about 1,700 lines in 0.6 h for the Mathlib-level combinatorics (checked locally,
then in CI); the top-only Prikry argument took about 1,060 lines in 0.3 h, against an estimate
of 2–4k lines and 6–12 h. The BZ-level bridges are checked in CI only (about 2 min a run).

## Done (no sorry, standard axioms only; toolkit CI green on b6c9e77)
- **The Prikry property of Radin forcing** (`Radin.Cond.prikryProperty v β : PrikryProperty
  (Cond S v β)`), with `Cond.decisiveAt` (decisiveness below the least nontrivial critical
  cardinal) and `Cond.read` (no new small subsets, BZ form), from the measure-system fields alone.
  Top-only case (`Cond.prikryAt_of_isTop`, `Top.lean`), after Cummings–Friedman–Golshani,
  arXiv:1601.03482, Lemma 3.32: diagonalisation over lower parts (`exists_diag`, few lower parts
  of each rank: `Low.card_lt`), the union trick (`exists_large_of_diag`), the limit lemma
  (`limit_lemma`, `Limit.lean`: the set `A₃ = A₂ ∩ (X ∪ Y ∪ Z)` and its three cases, using the
  trichotomy of measures and point insertion), and a minimal-counterexample induction on the
  number of points (`exists_fewer`). Operations in `Ops.lean`: `restrict`, `insert` (a point
  from a measure-one set into its gap), `topF`, lower parts `Low` with `gl`, `decomp`,
  `glue_assoc`, `card_glue`.
- New measure-system field `limit` (typed integration): if `f x` is `x`-measure-one for
  `U`-almost all `x`, then for every measure `U'` below `U`, `U'`-almost every `y` lies in `f x`
  with `f x ∩ V_y` measure-one for `y`, for `U`-almost all `x`. True for a measure sequence `u`
  via `B = j(f)(u ↾ α)` (derivation in the header of `System.lean`; it is downward absolute to
  `u ↾ α`, so it reflects to a measure-one set of points). The untyped "integration" (`B ∩ V_x ⊆
  f x` for all `x ∈ B`) is not what the proof needs and is not assumed.
- Prikry-type forcings in general (`PrikryType`): direct order, `Decides`, `PrikryAt`,
  `DecisiveAt`; no new subsets (`mem_iInter_of_dense`) and its small-product-factor version
  (`reduce_prod`, E Cor. 6.7); Prikry property of products with a small factor; transfer along
  retracts.
- Abstract measure systems (`System`): measure sequences with completeness, normality (diagonal
  intersections), reflection, coherence and the strong-limit bound.
- Radin forcing `R_u` (`Cond`): conditions as finite point sets with measure-one sets, the
  extension and direct orders, `nxt` (next point).
- Direct closure (`DirectClosure`): the direct order below `p` is `κ`-closed for `κ` at most every
  nontrivial critical cardinal of `p`.
- Stems (`Centered`): finitely many conditions with one stem have a common direct extension;
  with WP-A's `CenteredBy.chainBound`, antichains have at most `#stems` elements (`Bridge`).
- Factorisation at a point (`Split`): `low`, `up`, `glue`, `glue_low_up`, `split`, and the Prikry
  property through the factorisation (`prikryAt_of_split`).
- Counting and the reduction (`Prikry`): `#R_x < crit u`; the Prikry property of every `R_v`
  reduces to the top-only case (`prikryAt_of_top`, induction on the critical cardinal).
- BZ bridges (`Bridge`): BZ's `refine_many` gives decisiveness from direct closure (discharging
  `hBaire`); `DecisiveAt.read` / `Cond.read_of_prikry` (every BZ name for a subset of a small
  set agrees with a ground set below a direct extension: no new subsets); Prikry decides BZ
  `Truth` values; `prikryAt_all_of_top`.
- `E739/Radin/Interface.lean`: `Facts` (Prikry, direct closure, factorisation
  `F_u × D_{u,v} × T_v` with Lemma lower) and `Top` (Lemma top, owned by T8); proved from
  `Facts`: decisiveness, Cor. 6.7 over a small product factor, decision of BZ truth values.

## Next (in order) and estimates
1. ~~Top-only case `htop` of the Prikry property~~: done (b6c9e77).
2. B2 plan (paused 19:25 UTC; resume here). The forcing is E's `R_w` with
   `P = Q = Col(α^{+4}, β)`, `π = id`: Cummings' class `R'_u`, whose Prikry property is E Thm 6.5
   (Cummings 1992, §3.4). It goes to the toolkit as generic "guided Radin forcing" over an abstract
   interleaving system `P(α, β)`; only the choice of `Col` is paper-specific.
   - Conditions: B1's `Cond S u lo` (`lo` = the fixed first point `κ₀`) plus, at each trivial
     point `x`, a collapse condition in `P(pred x, crit x)`; at each nontrivial point `x`, `h_x`
     (`h_x(y) ∈ P(pred x, crit y)`) and `H_x` (`H_x(y, z) ∈ P(crit y, crit z)`) with
     `H_x ∈ guide x`. Order: E p. 24, (3a)–(4b).
   - Reduction to top-only: as in B1 (`prikryAt_of_split`, `prikryAt_prod`). Collapse factors
     have `≤* = ≤`, so they are trivially Prikry and are small (E Lemma 6.3).
   - Top-only case: B1's argument (`exists_diag`, `exists_large_of_diag`, `limit_lemma`,
     `exists_fewer`), with the collapse data carried along. It needs new **guide axioms**, each
     to be derived from the two-step ultrapower `N₂` and the guiding generic `g`, as the paper
     does for direct closure in §7:
     (G1) the guide is a filter modulo `U²`-null sets;
     (G2) normal diagonal lower bounds (`H(α, β) ≤ H_ℓ(α, β)` for all `ℓ` of rank `< α`, for
     `U²`-almost all pairs);
     (G3) reflection of `H ∈ guide x` to `F_x`-almost every nontrivial `w`;
     (G4) genericity (dense sets met almost everywhere);
     (G5) a `limit`-type integration for collapse data;
     (G6) classes `[h]_U ∈ P(a, b)` (for Lemma lower).
     These are the main risk. Fetch Cummings §3.4 (the author's text timed out on 25 Dec) and
     check each axiom against it before formalising.
   - Then: direct closure of the guided forcing (paper §7, with (G2) for `H`), factorisation
     (E 6.3), Lemma lower (b-centred by stem plus `[h]_U`, using (G1), (G2), (G6)), and
     discharging `Interface.Facts`.
3. (Old item 2, kept for the estimate.) B2: interleaving with `Col(α^{+4}, β)` (pairs and quadruples, guiding functions `H`, `h`),
   transfer of the Prikry property and direct closure through the retract lemma: 3–5k lines,
   10–20 h.
3. B2: Lemma lower (size `≤ b⁺`, `b`-centred with the class of the last `h`, finitely many
   classes version): 1–2k lines, 4–8 h.
4. Discharge `Interface.Facts` for the B2 forcing; add the generic-club facts (E Lemma 6.4) in
   BZ's name vocabulary once T9 fixes how it reads the generic club.
Remaining WP-B total: about 4–7k lines; at the measured rate 3–10 h of agent time (B2 has the
same shape as B1 plus collapse entries and guiding functions, so the B1 proof is the template).

## Blockers and risks
- **`MeasureSystem.limit` caveat**: the Prikry property now rests on one more assumed field of
  the abstract measure system (typed integration, `System.lean`). Its derivation from `j`
  (`B = j(f)(u ↾ α)`) is checked on paper only. Whoever builds a `MeasureSystem` from the
  extender must prove `limit` as well as `coherent`, `reflect`, `normal`, `small`.
- E739 pins the toolkit (WP-A owns the pin; 6094341 includes the correctness fix 4622705).
- The measure systems of B1 are abstract (fields assumed, now including `limit`); building them
  from an extender or a huge embedding (the paper's `w` cut at a repeat point) belongs to WP-A's large-cardinal core
  and is not yet scheduled.
- BZ-dependent modules are type-checked locally only against a hand-written signature mock of
  galvin (no third-party code built locally); CI is their first real check.

## Search record
`gh search code --language lean` on 25 Dec 2026: `Radin forcing`, `Prikry`, `PrikryProperty`,
`direct extension`, `measure sequence`, `IsCentered`, `ClosedBelow`: hits only in
xccElephant/zfc-forcing-lean (Prikry forcing inside a model of ZFC, not reusable externally),
TauCeti (`Set.IsCentered`, Lean v4.38.0-rc2, not importable), and supercompact-galvin
(`ClosedBelow`, `refine_many`, reused). Each toolkit module header has its own record.
