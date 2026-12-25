# WP-C progress (collapses and Easton preparation: T3, T4, T8, T12)

Plan: LEAN-PIECES-PLAN.md §4–§5. Generic pieces go to `Javilop/lean-forcing-toolkit`,
`ForcingToolkit/BV/Collapse/` (toolkit piece G4); paper-specific code goes to `E739/Collapse/`.

| Time (UTC) | Event | Lines | Declarations |
| --- | --- | --- | --- |
| 2026-12-25 17:45 | start; plan, paper §4 and prep/top read; bases read through `gh api` | 0 | 0 |
| 2026-12-25 18:05 | toolkit `Collapse/Tree.lean`: R(m,l) (Def 4.1) and the Lemma 4.2 combinatorics (pushed e146314) | 818 | 86 |
| 2026-12-25 18:10 | toolkit BV lakefile fix: glob only existing directories (e6ca024; CI green) | | |
| 2026-12-25 18:15 | toolkit `Collapse/Subtree.lean` (subtree copy of R(κ,l), product projection) and `Collapse/BZ.lean` (R(m,l) as a galvin `Frame`) (750a6b0) | 1280 | 126 |

Measured rate so far: about 1,280 lines in 0.5 h of Mathlib-only combinatorics. The BZ-level work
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

## Next
1. Low iso `{p : Cond m λ // p.Low κ.ord} ≃o Cond m κ`, so the first factor is literally R(m,κ).
2. Root factor Col(m,b) and "R(m,l) forces l = m⁺" (needs a pullback of names along a
   surjective order map; galvin's `Projects` is for one carrier only).
3. Lemma 4.3 (term forcing absorbs R(a,l)) and Lemma 4.4 (centering) through galvin `OrderName`.
4. T4: Prop. prep over galvin's `Stages`/`Easton`/`Rules`; T8: Lemma top.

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
