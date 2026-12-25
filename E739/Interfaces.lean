/-
WP-D interface (25 Dec 2026): what the forcing packages owe the final assembly of #739.

Paper: Javilop/erdos-739-chromatic-interpolation@fc32105, paper.tex v2, §9.
Plan: LEAN-PIECES-PLAN.md §4 (T9–T11) and §5 (WP-D).

## Representation

The final model is handled as a first-order membership structure of
lanxinge/YesMetaZFC@fdf328e (`YesMetaZFC.SetTheory.Structure`, Apache-2.0, Lean 4.36.0,
no dependencies). YesMetaZFC (YM) interprets every set-theoretic notion inside the
model and proves its cardinal arithmetic for arbitrary models of ZFC. Among the results
used downstream are the regularity of cardinal successors (`cardinal_succ_regular_l`),
that V_δ models ZFC when δ is regular and strong limit (`zc_inaccessible_l`), GCH as
`GCH_d` with theory `ZFC_GCH`, and soundness (`consistent_of_models`).

## What is owed, and by whom

* `Contract Hyp` (WP-A, WP-B, WP-C, with the forcing steps of T9): from the
  large-cardinal hypothesis `Hyp` of WP-A, a model `N` of ZFC with `FinalExtension N`.
  `FinalExtension` records what §9 proves of the final forcing extension below θ:
  θ is strongly inaccessible, GCH holds below θ, and `C(κ)` holds at every successor
  `κ < θ`.
* Separate obligation, the BZ→YM bridge (`E739/Final/BridgeObligation.lean`). If the
  forcing side ends with a SerafimBatzoglou/supercompact-galvin ordinary model
  (`Galvin.Diagram.Model`, `ModelsZFC`), it must be read as a YM structure satisfying YM's ZFC.
  That file states the obligation `BZBridge` and the BZ form `ContractBZ` of the contract.
* WP-D itself (not owed by others): T9 cut at the least inaccessible ρ ≤ θ, T10
  internal graph half, T11 statement. See `E739/Final/Statement.lean`.

All obligations are `Prop`-valued structures taken as hypotheses; nothing here is
assumed as an axiom or left unproved.

## Reuse search record (rule 1), 25 Dec 2026
* BZ e1705c5: `Galvin/Language.lean` (`Model`), `Galvin/OrdinaryZFC.lean` (`ModelsZFC`),
  `Galvin/OrdinaryArithmetic.lean` (`IsCard`, `Cofinality`, `NextCard`, `Parameters`),
  `Galvin/Inclusion.lean` (`Cut`), `Galvin/Scope.lean` (cuts only at ambient inaccessibles,
  for forcings of size below them). There is no internal cardinal arithmetic, no
  inaccessible cut inside a model and no graph notion.
* Flypitch4 (inside BZ): Boolean-valued functions, injections and `Ord`. It has no
  successor regularity, cofinality or König.
* YM fdf328e: `SetTheory/Card/*` (equinumerosity, Hartogs, cofinality, successor
  regularity, strong limits), `SetTheory/GeneralizedContinuum.lean` (`GCH_d`,
  `ZFC_GCH`), `Model/SetTheory/Reflection/ZfcTransfer.lean` (`zc_inaccessible_l`),
  `Model/Semantics/Background.lean` (`consistent_of_models`). There is no graph,
  coloring, chromatic number or centered ideal: grep `chromatic|Coloring|centered`
  over the 4,647 YM files gives no set-theoretic hit.
* Layer 1 (Javilop/erdos-739-chromatic-interpolation@fc32105 formal/): Mathlib level
  only. `FinalModel θ` in Final.lean is mirrored internally by `E739.Graph.FinalModel_d`.
* GitHub code search (`--language lean`): "chromatic number" with "ZFC model", and
  "centered ideal", give no internal hit (plan §6 lists the forcing-side searches).
-/
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.Ord.Natural

namespace E739

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe v

/-- The Kuratowski pair interpretation that YM attaches to a model of ZFC. -/
noncomputable def pairs {M : Structure.{v}} (h : M.Models ZFC) :
    kpair_convention_l.Interpretation M :=
  InnerModel.kp_pair_l (ZF.modelsKP (ZFC.models_zf_l h))

section Internal

variable {M : Structure.{v}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- `θ` is strongly inaccessible in `M`: above `ω`, regular and strong limit. These are
the hypotheses of YM's `zc_inaccessible_l`. -/
def Inaccessible_d (ω θ : M.Domain) : Prop :=
  M.mem ω θ ∧ M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ

/-- GCH at every infinite cardinal `κ < θ`, in the form of YM's `GCH_d`: `P(κ)` is
equinumerous with the Hartogs number of `κ`, which is `κ⁺`. -/
def GCHBelow_d (ω θ : M.Domain) : Prop :=
  ∀ κ P h, M.mem κ θ → M.IsInfiniteCardinal I ω κ → M.IsPowerSetOf P κ →
    M.IsHartogsNumber I h κ → M.Equinumerous I P h

/-- The paper's `C(κ)` (§3), read inside `M`. There is a proper uniform `κ`-complete ideal
`J` on `κ` and a labelling `lab : P(κ) → κ`. For each label `ξ`, all `J`-positive sets with
label `ξ` lie in one family `H` that avoids `J` and is closed under binary intersections.
In ZF this is equivalent to the paper's form, in which every nonempty finite family of
positive sets with a common label has positive intersection: one direction takes `H` to be
the finite intersections. No normality is required, as in the paper. -/
def CenteredIdeal_d (κ : M.Domain) : Prop :=
  ∃ P J lab, M.IsPowerSetOf P κ ∧ M.MemberSubset J P ∧
    ¬ M.mem κ J ∧
    (∀ A B, M.mem B J → M.MemberSubset A B → M.mem A J) ∧
    (∀ A, M.mem A P → M.CardinalLess I A κ → M.mem A J) ∧
    (∀ S U, M.MemberSubset S J → M.CardinalLess I S κ → M.IsUnionOf U S → M.mem U J) ∧
    M.IsSetFunctionFromTo I lab P κ ∧
    ∀ ξ, M.mem ξ κ → ∃ H, M.MemberSubset H P ∧
      (∀ A, M.mem A H → ¬ M.mem A J) ∧
      (∀ A, M.mem A P → ¬ M.mem A J → M.PairMember I A ξ lab → M.mem A H) ∧
      (∀ A B C, M.mem A H → M.mem B H → (∀ x, M.mem x C ↔ M.mem x A ∧ M.mem x B) →
        M.mem C H)

/-- `C(κ)` at every successor `κ = μ⁺ < θ` of an infinite cardinal `μ`. -/
def CenteredBelow_d (ω θ : M.Domain) : Prop :=
  ∀ μ κ, M.IsInfiniteCardinal I ω μ → M.IsCardinalSuccessor I κ μ → M.mem κ θ →
    CenteredIdeal_d I κ

end Internal

/-- The properties of the top cardinal θ of the final extension `N` (paper §9): θ is
strongly inaccessible, GCH holds below θ, and `C(κ)` holds at every successor `κ < θ`. -/
def FinalTop (N : Structure.{v}) (zfc : N.Models ZFC) : Prop :=
  ∃ ω θ, N.IsOmega ω ∧ Inaccessible_d (pairs zfc) ω θ ∧
    GCHBelow_d (pairs zfc) ω θ ∧ CenteredBelow_d (pairs zfc) ω θ

/-- What §9 of the paper proves of the final forcing extension `N`: `N` models ZFC and
its top cardinal θ satisfies `FinalTop`. The cut at the least inaccessible `ρ ≤ θ` belongs
to WP-D (T9). -/
structure FinalExtension (N : Structure.{v}) : Prop where
  zfc : N.Models ZFC
  top : FinalTop N zfc

/-- The obligation of the forcing packages (WP-A, WP-B, WP-C, and the forcing steps of
T9: `Col(ω,u₀)`, the factorization `F × D × T`, the four successors, exhaustion and GCH).
`Hyp` is WP-A's large-cardinal hypothesis, stated in Lean's ambient universe. -/
structure Contract (Hyp : Prop) : Prop where
  final : Hyp → ∃ N : Structure.{v}, FinalExtension N

end E739
