/-
WP-D, T11 (25 Dec 2026): the target statement of #739's forcing half and its assembly.

Paper: Javilop/erdos-739-chromatic-interpolation@fc32105, Theorem 1 and §9.
The paper's Theorem 1 says: if ZFC + GCH + a huge cardinal is consistent, so is
ZFC + GCH + GI. Here the hypothesis is WP-A's large-cardinal hypothesis `Hyp`, stated in
Lean's ambient universe as in SerafimBatzoglou/supercompact-galvin's `from_two_huge`. The
conclusion `Statement` is a model of ZFC + GCH (YM's theory `ZFC_GCH`) in which GI holds,
read inside the model (`E739.Graph.GI_d`).

`statement_of` assembles the conclusion from:
* `Contract Hyp` (E739/Interfaces.lean), owed by the forcing packages;
* `Open`, the two WP-D obligations still being formalized: T9's cut at the least
  inaccessible and T10's internal Theorem 4. These are named hypotheses (structure
  fields), not axioms. PROGRESS-WPD.md tracks them, and `Open` disappears when both are
  proved.

## Reuse search record (rule 1), 25 Dec 2026
* YM fdf328e: `SetTheory/GeneralizedContinuum.lean` (`GCH_d`, `gch_sentence_l`,
  `ZFC_GCH`, `gch_sat_l`); `SetTheory/InnerModel/GCH/Model.lean` (`l_model_gch_l`, the
  pattern used for `zfc_gch_of`).
* BZ e1705c5: `Galvin/Independence.lean` (`Independence`, `from_two_huge`), the template
  for a semantic consistency statement from an ambient large cardinal.
* XC 4839a99: `Erdos623/Main.lean` (`erdos623_consistent_pos`), a template for a
  syntactic conclusion; not imported.
-/
import E739.Graph.Basic

namespace E739.Final

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe v

/-- The target of #739's forcing half, in semantic form: a model of ZFC + GCH (YM's
`ZFC_GCH` with Kuratowski pairs) in which Galvin's statement `GI` holds. -/
def Statement : Prop :=
  ∃ M : Structure.{v}, M.Models (ZFC_GCH kpair_convention_l) ∧
    ∃ h : M.Models ZFC, Graph.GI_d (pairs h)

/-- The WP-D obligations still open. They are not owed by other packages.
* `cut` (T9): `V_ρ` of the final extension, for the least inaccessible `ρ ≤ θ`, is a model
  of ZFC satisfying `FinalModel_d` (GCH, no inaccessible, `C(κ)` at successors).
* `graph` (T10): the internal form of Layer 1's `gi_of_globalFinalModel`. -/
structure Open : Prop where
  cut : ∀ N : Structure.{v}, FinalExtension N →
    ∃ M : Structure.{v}, ∃ h : M.Models ZFC, Graph.FinalModel_d (pairs h)
  graph : ∀ (M : Structure.{v}) (h : M.Models ZFC), Graph.FinalModel_d (pairs h) →
    Graph.GI_d (pairs h)

/-- GCH in the form `GCH_d` gives a model of YM's theory `ZFC_GCH`. -/
theorem zfc_gch_of {M : Structure.{v}} (h : M.Models ZFC) (g : GCH_d (pairs h)) :
    M.Models (ZFC_GCH kpair_convention_l) := by
  refine ⟨h.1, fun s hs => ?_⟩
  rcases hs with hs | rfl
  · exact h.2 s hs
  · rw [Structure.satisfiesSentence_iff]
    exact fun f => (gch_sat_l (pairs h) h.1 ⟨Fin.elim0, f⟩).mpr g

/-- Assembly: the forcing packages' contract and the open WP-D obligations give the
target statement. -/
theorem statement_of {Hyp : Prop} (C : Contract.{v} Hyp) (W : Open.{v}) (hyp : Hyp) :
    Statement.{v} := by
  obtain ⟨N, hN⟩ := C.final hyp
  obtain ⟨M, h, hM⟩ := W.cut N hN
  exact ⟨M, zfc_gch_of h hM.gch, h, W.graph M h hM⟩

end E739.Final
