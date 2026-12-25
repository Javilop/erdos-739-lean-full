/-
WP-D (25 Dec 2026): the BZ→YM bridge, stated as a separate obligation.

The forcing packages build on SerafimBatzoglou/supercompact-galvin@e1705c5 (BZ). There a
forcing construction ends with an ordinary membership structure `Galvin.Diagram.Model X`
satisfying `Galvin.Diagram.ModelsZFC`. BZ's `Sample.cut_zfc` builds such models, for
example. WP-D works with YesMetaZFC structures (E739/Interfaces.lean). This file states:

* `ofBZ`: a BZ model read as a YM structure, with the same carrier and membership;
* `BZBridge`: the obligation that BZ's ZFC gives YM's ZFC for `ofBZ M`. Its owner is
  not yet assigned. The proof translates YM's pure-membership formulas into BZ formulas,
  which use only variables, and checks every axiom and schema instance;
* `ContractBZ`: the forcing contract in BZ form, and `ContractBZ.toContract`, which shows
  that it gives the YM contract once the bridge is proved.

The bridge is about ZFC only. The properties in `FinalTop` are stated on `ofBZ M`
directly. They mention only membership, so the forcing side can prove them on the BZ
carrier.

## Reuse search record (rule 1), 25 Dec 2026
* BZ e1705c5: `Galvin/Language.lean` (`Model`, `Formula.sat`), `Galvin/OrdinaryZFC.lean`
  (`ModelsZFC`, `Separates`, `Collects`). There is no translation to any other model format.
* YM fdf328e: `Model/SetTheory/Structure.lean` (`Structure`), `Model/SetTheory/Theory.lean`
  (`Models`). There is no import of BZ or Flypitch.
* GitHub code search "ModelsZFC" with "YesMetaZFC": no hit.
-/
import E739.Interfaces
import Galvin.OrdinaryZFC

namespace E739.Final

universe v

/-- A BZ ordinary model read as a YesMetaZFC structure: same carrier, same membership. -/
def ofBZ {X : Type v} (M : Galvin.Diagram.Model X) : YesMetaZFC.SetTheory.Structure.{v} where
  Domain := X
  nonempty := ⟨M.empty⟩
  mem := M.mem

/-- Separate obligation (BZ→YM bridge): BZ's ZFC implies YM's ZFC for the same membership
structure. -/
def BZBridge : Prop :=
  ∀ {X : Type v} (M : Galvin.Diagram.Model X), Galvin.Diagram.ModelsZFC M →
    (ofBZ M).Models YesMetaZFC.SetTheory.ZFC

/-- The forcing contract in BZ form: from the large-cardinal hypothesis, a BZ model of ZFC
whose top cardinal has the properties of `FinalTop`, read in `ofBZ M`. -/
structure ContractBZ (Hyp : Prop) : Prop where
  final : Hyp → ∃ (X : Type v) (M : Galvin.Diagram.Model X), Galvin.Diagram.ModelsZFC M ∧
    ∀ z : (ofBZ M).Models YesMetaZFC.SetTheory.ZFC, FinalTop (ofBZ M) z

/-- With the bridge, the BZ form of the contract gives the YM form. -/
theorem ContractBZ.toContract {Hyp : Prop} (b : BZBridge.{v}) (c : ContractBZ.{v} Hyp) :
    Contract.{v} Hyp where
  final hyp := by
    obtain ⟨X, M, hM, top⟩ := c.final hyp
    exact ⟨ofBZ M, b M hM, top (b M hM)⟩

end E739.Final
