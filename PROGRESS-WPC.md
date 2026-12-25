# WP-C progress (collapses and Easton preparation: T3, T4, T8, T12)

Plan: LEAN-PIECES-PLAN.md §4–§5. Generic pieces go to `Javilop/lean-forcing-toolkit`,
`ForcingToolkit/BV/Collapse/` (toolkit piece G4); paper-specific code goes to `E739/Collapse/`.

| Time (UTC) | Event | Lines | Declarations |
| --- | --- | --- | --- |
| 2026-12-25 17:45 | start; plan, paper §4 and prep/top read; bases read through `gh api` | 0 | 0 |
| 2026-12-25 18:05 | toolkit `Collapse/Tree.lean`: R(m,l) (Def 4.1) and the Lemma 4.2 combinatorics (pushed e146314) | 818 | 86 |
| 2026-12-25 18:10 | toolkit BV lakefile fix: glob only existing directories (e6ca024; CI green) | | |
| 2026-12-25 18:15 | toolkit `Collapse/Subtree.lean` (subtree copy of R(κ,l), product projection) and `Collapse/BZ.lean` (R(m,l) as a galvin `Frame`) (750a6b0) | 1280 | 126 |
| 2026-12-25 18:25 | toolkit `Collapse/Root.lean` + `BZ.forces_eq_succ`: R(m,l) forces l = m⁺ (47939a6). **Paused** (budget; #739 second priority) | 1529 | 141 |

Measured rate so far: about 1,530 lines in 0.7 h of Mathlib-only combinatorics. The BZ-level work
(names, iteration) will be far slower: each galvin-dependent build is checked in CI only (about
3 min a run), and the proofs are deeper.

## Done (no sorry, standard axioms only)
- `Cond m l`, the tree R(m,l), as a partial order in `Type u` (coordinates `l.ord.ToType`).
- Lemma 4.2, combinatorial clauses: unions of fewer than m agreeing conditions, directed
  infima, compatibility iff agreement, level count, restriction to labels below t as a
  projection, |{p | p.Low β}| < l, |R(m,l)| ≤ l, and the l-chain condition for Mahlo l
  (Fodor via Mathlib's `exists_isStationary_preimage_singleton`).
- Subtrees: R(m,l) at a node of label κ is a copy of R(κ,l); `(restrict t, sub)` is a
  projection for t ≤ lab c (paper, proof of Lemma 5.1, first projection).
- galvin interface: `frame m l`, `chainBound`, `keepsRegular`, `preserves_of_lt` (b ≥ l),
  `directedBelow`, `closedBelow`, `distributes`, `preserves_of_le` (b ≤ m), `projects_pair`.
- Lemma 4.2, forcing clause: `forces_eq_succ` (m and l preserved, every b in (m,l) collapsed onto
  m by the generic root function). Lemma 4.2 is therefore complete except the unused bound
  |R(m,l)| ≥ l.
- Caveat: `BZ.lean` was typechecked locally only against a hand-written signature mock of
  galvin (no third-party code built locally); its first real check is the toolkit CI run on
  47939a6 or later.

## Next (in order) and estimates
1. Confirm the toolkit CI is green on 47939a6+ (fix any mismatch against galvin's real signatures).
2. Low iso `{p : Cond m λ // p.Low κ.ord} ≃o Cond m κ`, so the first factor of the product
   projection is literally R(m,κ) (WP-A gap lemma): 250–400 lines, 1–2 h.
3. Lemma 4.3 (term forcing absorbs R(a,l)) and Lemma 4.4 (centering the old tree) via galvin
   `OrderName`/`Term`, with a `TreeName` for R(a,l) in the extension modelled on galvin's
   `Graph`: 2–4k lines, 8–15 h. Long pole of T3.
4. T4, Prop. prep, on galvin's `Stages`/`Easton`/`Rules`/`prepare` instantiated with R(b(a),c(a)),
   plus the GCH cases A–D: 3–6k lines, 12–25 h. Long pole of WP-C.
5. T8, Lemma top: 2–4k lines, 8–15 h, after T4.
6. T12, porting the PL Easton lemma into galvin's representation: 2–5k lines, only if T4 needs it.
Remaining WP-C total: about 9–19k lines, 30–60 h of agent time at the BZ-level rate.

## Search record
`gh search code --language lean` on 25 Dec 2026: `Foreman Laver`, `Shioya`,
`absorption collapse`, `term forcing projection`, `Kunen collapse`, `Silver collapse`,
`Mahlo antichain`, `Mahlo chain condition`, `Levy collapse Mahlo`, `Easton lemma distributive`,
`kappa-centered`, `pressing down antichain`, `IsStationary antichain`, `Easton preparation GCH`,
`projection forcing lift refinement`, `quotient forcing projection generic`: no relevant hit.
`Easton support iteration` and `reverse Easton`: only supercompact-galvin (imported).
`centered forcing`: σ-centered posets only (topology-by-example), not reusable here.

## Blockers and risks
- Long pole: T4 (Easton iteration with names, 4–7k lines) and T8 (2–4k) depend on galvin's
  iteration API; those builds can only be checked in CI.
- Contract gap (shared with WP-D): galvin forcing is Boolean-valued over Lean's universe,
  while the WP-D contract asks for a YesMetaZFC `Structure`; the BZ→YM bridge has no owner yet.
