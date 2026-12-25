/-
Copyright (c) 2026 Javi Lopez. Released under the Apache 2.0 license.

# T9, the cut: from the final extension to a model of ZFC + GCH + C(κ) + "no inaccessible"

Paper §9, last paragraph. Let `N` be the final extension, with top cardinal `θ` strongly
inaccessible, GCH below `θ` and `C(κ)` at every successor `κ < θ` (this is
`E739.FinalExtension`). Let `ρ ≤ θ` be the least inaccessible of `N`. Then `V_ρ` of `N`,
taken as the structure on the members of the set `V_ρ`, models ZFC, has no inaccessible,
satisfies GCH, and satisfies `C(κ)` at every successor `κ`. This file proves that, which is
the field `Open.cut` of `E739/Final/Statement.lean`.

All notions are internal to `N` (YesMetaZFC structures), so the proof is about
absoluteness between `V_ρ` and `N`:

* membership and subsets are absolute because `V_ρ` is transitive;
* functions, injections and bijections between members of `V_ρ` are members of `V_ρ`
  because `ρ` is a limit (`fn_mem`), so cardinal comparisons are absolute;
* ordinals of `V_ρ` are the ordinals below `ρ`, so cardinals, successors and Hartogs numbers
  computed in `V_ρ` are the ones of `N` (for Hartogs numbers this uses that `ρ` is a
  cardinal, through Cantor–Bernstein);
* an inaccessible of `V_ρ` is an inaccessible of `N` (YesMetaZFC `sc_v_inaccessible_up_l`),
  hence it is not below `ρ`; since it is an ordinal of `V_ρ`, it does not exist.

## Reuse search record (rule 1)

* YesMetaZFC @ fdf328e (grep of the pinned tree): `V_ρ ⊨ ZFC` for inaccessible `ρ` is
  `zc_inaccessible_l` + `Zc_model_d.membership_l` (Model/SetTheory/Reflection/ZfcTransfer);
  absoluteness for transitive sets is `rt_ordinal_iff_l`, `rt_omega_eq_l`, `rt_union_l`,
  `rt_kpair_l`, `rt_function_from_l`, `rt_bijection_l`, `rt_injection_l`
  (Model/SetTheory/Reflection/TransitiveSequence); closure of `V_ρ` is `v_subset_mem_l`,
  `v_joint_bound_l`, `v_relation_mem_l`, `v_power_mem_l`, `sc_v_pair_l`; ordinals of `V_ρ`
  are below `ρ` by `KP.v_ordinal_height_l`; inaccessibility goes up by
  `sc_v_inaccessible_up_l`; Cantor–Bernstein is `ZF.equinumerous_of_cardinalLessOrEqual`.
  YesMetaZFC has no statement "least inaccessible" and no transfer of GCH or of a filter
  property to `V_ρ`; those are written here.
* galvin (BZ) @ e1705c5: `Scope.below` cuts only at inaccessibles of the ambient Lean
  universe and has no internal cardinal arithmetic, so it cannot express GCH inside `V_ρ`.
* PaperLib @ 73c76b4, zfc-forcing-lean @ 4839a99, Mathlib @ fc4f59e: no internal-model
  cut at an inaccessible.
* `gh search code "least inaccessible" --language lean`: only external-universe
  statements (solid-lean, MeTTapedia), not usable for an internal structure.
-/
import E739.Graph.Basic
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.CumulativeClosure
import YesMetaZFC.SetTheory.CumulativeOrdinalHeight
import YesMetaZFC.SetTheory.Card.CantorBernstein
import YesMetaZFC.SetTheory.FunctionConstruction

namespace E739.Final

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Internal

universe v

/-- Two interpretations of the same pair convention on the same structure are equal as
soon as they code the same pairs (the other fields are propositions). -/
theorem interp_ext {M : Structure.{v}} {𝒞 : OrderedPairConvention} (I J : 𝒞.Interpretation M)
    (h : I.Codes = J.Codes) : I = J := by
  cases I
  cases J
  cases h
  rfl

section Least

variable {M : Structure.{v}} (zfc : M.Models ZFC)

/-- Below any inaccessible `θ` there is a least inaccessible `ρ ≤ θ`. -/
theorem least_inaccessible {ω θ : M.Domain} (hθ : Inaccessible_d (pairs zfc) ω θ) :
    ∃ ρ, Inaccessible_d (pairs zfc) ω ρ ∧ M.MemberSubset ρ θ ∧
      ∀ κ, M.mem κ ρ → ¬ Inaccessible_d (pairs zfc) ω κ := by
  have hZF : M.Models ZF := ZFC.models_zf_l zfc
  have hKP : M.Models KP := ZF.modelsKP hZF
  let I := pairs zfc
  obtainₛ S, hS := ⟪κ ∈ θ | Sc_inaccessible_check_d(ω, κ)⟫ using I
  have read : ∀ κ, M.mem κ S ↔ M.mem κ θ ∧ Inaccessible_d I ω κ := fun κ => hS κ
  have tθ : M.TransitiveSet θ := hθ.2.1.1.1.transitive
  by_cases hne : ∃ κ, M.mem κ S
  · obtain ⟨ρ, hρS, hmin⟩ := KP.mem_minimal_exists_d hKP hne
    obtain ⟨hρθ, hρ⟩ := (read ρ).mp hρS
    exact ⟨ρ, hρ, fun x hx => tθ ρ hρθ x hx,
      fun κ hκ hi => hmin κ ((read κ).mpr ⟨tθ ρ hρθ κ hκ, hi⟩) hκ⟩
  · exact ⟨θ, hθ, fun _ h => h, fun κ hκ hi => hne ⟨κ, (read κ).mpr ⟨hκ, hi⟩⟩⟩

/-- A function between two members of `V_δ`, `δ` limit, is a member of `V_δ`. -/
theorem fn_mem {δ X A B f : M.Domain} (hX : V_d (pairs zfc) δ X) (hδ : M.IsLimitOrdinal δ)
    (hA : M.mem A X) (hB : M.mem B X) (hf : M.IsSetFunctionFromTo (pairs zfc) f A B) :
    M.mem f X := by
  obtain ⟨Y, hY, hAY, hBY⟩ := v_joint_bound_l (pairs zfc) hX hA hB
  refine v_relation_mem_l (pairs zfc) hX hδ hY (fun p hp => ?_)
  obtain ⟨a, b, code⟩ := hf.1.1 p hp
  exact ⟨a, hAY a (hf.input_mem_of_pairMember ⟨p, code, hp⟩), b,
    hBY b (hf.output_mem_of_pairMember ⟨p, code, hp⟩), code⟩

end Least

/-- The data of the cut: a model `M` of ZFC, its `ω`, an inaccessible `ρ` and the set
`X = V_ρ`. -/
structure CutData (M : Structure.{v}) where
  zfc : M.Models ZFC
  ω : M.Domain
  ρ : M.Domain
  X : M.Domain
  hω : M.IsOmega ω
  inacc : Inaccessible_d (pairs zfc) ω ρ
  rank : V_d (pairs zfc) ρ X

namespace CutData

variable {M : Structure.{v}} (C : CutData M)

theorem zf : M.Models ZF := ZFC.models_zf_l C.zfc

theorem kp : M.Models KP := ZF.modelsKP C.zf

theorem limit : M.IsLimitOrdinal C.ρ := C.inacc.2.1.isLimitOrdinal

theorem ρ_ordinal : M.IsOrdinal C.ρ := C.inacc.2.1.1.1

theorem tr : M.TransitiveSet C.X := v_transitive_l (pairs C.zfc) C.rank

theorem ω_mem : M.mem C.ω C.X := ZF.v_ordinal_mem_l (pairs C.zfc) C.zf C.rank C.inacc.1

theorem nx : Nonempty {x // M.mem x C.X} := ⟨⟨C.ω, C.ω_mem⟩⟩

/-- The cut `V_ρ`, as the structure on the members of `X`. -/
noncomputable abbrev Q : Structure.{v} := rt_model_l C.X C.nx

theorem hp : ∀ a b, M.mem a C.X → M.mem b C.X → ∃ p, M.mem p C.X ∧ Pair_d M p a b :=
  sc_v_pair_l C.kp C.limit C.rank

/-- `V_ρ` models ZFC. -/
theorem zQ : C.Q.Models ZFC := by
  obtain ⟨c, R, s, zc⟩ := zc_inaccessible_l C.zfc C.hω C.inacc.1 C.inacc.2.1 C.inacc.2.2 C.rank
  exact zc.membership_l (pairs C.zfc) C.zf C.hω s C.nx

theorem pairs_eq : pairs C.zQ = rt_pair_l C.tr C.nx C.zfc.1 C.hp :=
  interp_ext _ _ rfl

theorem sub_mem {A B : M.Domain} (hA : M.mem A C.X) (h : M.MemberSubset B A) : M.mem B C.X :=
  v_subset_mem_l (pairs C.zfc) C.rank hA h

theorem ordinal_mem {α : M.Domain} (hα : M.IsOrdinal α) (h : M.mem α C.X) : M.mem α C.ρ :=
  KP.v_ordinal_height_l C.kp C.rank hα h

/-- An ordinal that is not in `V_ρ` is at least `ρ`. -/
theorem ordinal_above {α : M.Domain} (hα : M.IsOrdinal α) (h : ¬ M.mem α C.X) :
    M.MemberSubset C.ρ α := by
  rcases KP.ordinal_trichotomy_l C.kp hα C.ρ_ordinal with e | e | e
  · rw [e]
    exact fun x hx => hx
  · exact absurd (ZF.v_ordinal_mem_l (pairs C.zfc) C.zf C.rank e) h
  · exact fun x hx => hα.transitive C.ρ e x hx

/-! ### Absoluteness between `V_ρ` and `M` -/

theorem codes (p a b : C.Q.Domain) :
    (pairs C.zQ).Codes p a b ↔ (pairs C.zfc).Codes p.val a.val b.val := by
  rw [C.pairs_eq]
  first
  | exact rt_kpair_l (hE := C.zfc.1) (hP := KP.exists_pair C.kp) (hZ := C.tr) (nz := C.nx)
      (pair := C.hp) p a b
  | exact rt_kpair_l C.zfc.1 (KP.exists_pair C.kp) C.tr C.nx C.hp p a b

theorem pairMember (a b f : C.Q.Domain) :
    C.Q.PairMember (pairs C.zQ) a b f ↔ M.PairMember (pairs C.zfc) a.val b.val f.val := by
  constructor
  · rintro ⟨p, hc, hpf⟩
    exact ⟨p.val, (C.codes p a b).mp hc, hpf⟩
  · rintro ⟨p, hc, hpf⟩
    let p' : C.Q.Domain := ⟨p, C.tr f.val f.property p hpf⟩
    exact ⟨p', (C.codes p' a b).mpr hc, hpf⟩

theorem memberSubset (A B : C.Q.Domain) :
    C.Q.MemberSubset A B ↔ M.MemberSubset A.val B.val :=
  ⟨fun h x hx => h ⟨x, C.tr A.val A.property x hx⟩ hx, fun h x hx => h x.val hx⟩

theorem union (U S : C.Q.Domain) : C.Q.IsUnionOf U S ↔ M.IsUnionOf U.val S.val :=
  rt_union_l C.tr C.nx U S

theorem ordinal (a : C.Q.Domain) : C.Q.IsOrdinal a ↔ M.IsOrdinal a.val :=
  rt_ordinal_iff_l C.tr C.nx C.kp a

theorem fnFromTo (f A B : C.Q.Domain) :
    C.Q.IsSetFunctionFromTo (pairs C.zQ) f A B ↔
      M.IsSetFunctionFromTo (pairs C.zfc) f.val A.val B.val := by
  rw [C.pairs_eq]
  first
  | exact rt_function_from_l (hX := C.tr) (hn := C.nx) (hE := C.zfc.1)
      (hP := KP.exists_pair C.kp) (hp := C.hp) f A B
  | exact rt_function_from_l C.tr C.nx C.zfc.1 (KP.exists_pair C.kp) C.hp f A B

theorem injection (f A B : C.Q.Domain) :
    C.Q.IsSetInjectionFromTo (pairs C.zQ) f A B ↔
      M.IsSetInjectionFromTo (pairs C.zfc) f.val A.val B.val := by
  rw [C.pairs_eq]
  first
  | exact rt_injection_l (hX := C.tr) (hn := C.nx) (hE := C.zfc.1)
      (hP := KP.exists_pair C.kp) (hp := C.hp) f A B
  | exact rt_injection_l C.tr C.nx C.zfc.1 (KP.exists_pair C.kp) C.hp f A B

theorem bijection (f A B : C.Q.Domain) :
    C.Q.IsSetBijectionFromTo (pairs C.zQ) f A B ↔
      M.IsSetBijectionFromTo (pairs C.zfc) f.val A.val B.val := by
  rw [C.pairs_eq]
  first
  | exact rt_bijection_l (hX := C.tr) (hn := C.nx) (hE := C.zfc.1)
      (hP := KP.exists_pair C.kp) (hp := C.hp) f A B
  | exact rt_bijection_l C.tr C.nx C.zfc.1 (KP.exists_pair C.kp) C.hp f A B

theorem equinumerous (A B : C.Q.Domain) :
    C.Q.Equinumerous (pairs C.zQ) A B ↔ M.Equinumerous (pairs C.zfc) A.val B.val := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.val, (C.bijection f A B).mp hf⟩
  · rintro ⟨f, hf⟩
    have hfX : M.mem f C.X := fn_mem C.zfc C.rank C.limit A.property B.property hf.1.1
    exact ⟨⟨f, hfX⟩, (C.bijection ⟨f, hfX⟩ A B).mpr hf⟩

theorem cardLE (A B : C.Q.Domain) :
    C.Q.CardinalLessOrEqual (pairs C.zQ) A B ↔
      M.CardinalLessOrEqual (pairs C.zfc) A.val B.val := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.val, (C.injection f A B).mp hf⟩
  · rintro ⟨f, hf⟩
    have hfX : M.mem f C.X := fn_mem C.zfc C.rank C.limit A.property B.property hf.1
    exact ⟨⟨f, hfX⟩, (C.injection ⟨f, hfX⟩ A B).mpr hf⟩

theorem cardLT (A B : C.Q.Domain) :
    C.Q.CardinalLess (pairs C.zQ) A B ↔ M.CardinalLess (pairs C.zfc) A.val B.val :=
  and_congr (C.cardLE A B) (not_congr (C.equinumerous A B))

theorem cardinal (κ : C.Q.Domain) :
    C.Q.IsCardinal (pairs C.zQ) κ ↔ M.IsCardinal (pairs C.zfc) κ.val := by
  constructor
  · rintro ⟨ho, hc⟩
    refine ⟨(C.ordinal κ).mp ho, fun α hα he => ?_⟩
    let α' : C.Q.Domain := ⟨α, C.tr κ.val κ.property α hα⟩
    exact hc α' hα ((C.equinumerous α' κ).mpr he)
  · rintro ⟨ho, hc⟩
    exact ⟨(C.ordinal κ).mpr ho, fun α hα he => hc α.val hα ((C.equinumerous α κ).mp he)⟩

theorem powerSet (P A : C.Q.Domain) : C.Q.IsPowerSetOf P A ↔ M.IsPowerSetOf P.val A.val := by
  constructor
  · intro h B
    constructor
    · intro hB x hx
      have hBX : M.mem B C.X := C.tr P.val P.property B hB
      let B' : C.Q.Domain := ⟨B, hBX⟩
      exact (h B').mp hB ⟨x, C.tr B hBX x hx⟩ hx
    · intro hsub
      let B' : C.Q.Domain := ⟨B, C.sub_mem A.property hsub⟩
      exact (h B').mpr (fun x hx => hsub x.val hx)
  · intro h B
    constructor
    · intro hB x hx
      exact (h B.val).mp hB x.val hx
    · intro hsub
      exact (h B.val).mpr (fun x hx => hsub ⟨x, C.tr B.val B.property x hx⟩ hx)

/-- The `ω` of `V_ρ` is the `ω` of `M`. -/
theorem omega_eq (w : C.Q.Domain) (hw : C.Q.IsOmega w) : w.val = C.ω :=
  rt_omega_eq_l C.tr C.nx C.kp C.hω w (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C.zQ))) hw

theorem infCard_up {w κ : C.Q.Domain} (hw : C.Q.IsOmega w)
    (h : C.Q.IsInfiniteCardinal (pairs C.zQ) w κ) :
    M.IsInfiniteCardinal (pairs C.zfc) C.ω κ.val := by
  have e := C.omega_eq w hw
  have h2 := (C.cardLE w κ).mp h.2
  rw [e] at h2
  exact ⟨(C.cardinal κ).mp h.1, h2⟩

theorem succ_up {κ μ : C.Q.Domain} (h : C.Q.IsCardinalSuccessor (pairs C.zQ) κ μ) :
    M.IsCardinalSuccessor (pairs C.zfc) κ.val μ.val := by
  obtain ⟨hκ, hμκ, hmin⟩ := h
  have hκM := (C.cardinal κ).mp hκ
  refine ⟨hκM, hμκ, fun c hc hμc => ?_⟩
  by_cases hcX : M.mem c C.X
  · rcases hmin ⟨c, hcX⟩ ((C.cardinal ⟨c, hcX⟩).mpr hc) hμc with e | e
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr e
  · exact Or.inr (C.ordinal_above hc.1 hcX κ.val (C.ordinal_mem hκM.1 κ.property))

theorem hartogs_up {h κ : C.Q.Domain} (hκ : M.IsCardinal (pairs C.zfc) κ.val)
    (hh : C.Q.IsHartogsNumber (pairs C.zQ) h κ) :
    M.IsHartogsNumber (pairs C.zfc) h.val κ.val := by
  obtain ⟨ho, hmem⟩ := hh
  refine ⟨(C.ordinal h).mp ho, fun α hα => ?_⟩
  by_cases hαX : M.mem α C.X
  · let α' : C.Q.Domain := ⟨α, hαX⟩
    exact (hmem α' ((C.ordinal α').mpr hα)).trans (C.cardLE α' κ)
  · constructor
    · intro hαh
      exact absurd (C.tr h.val h.property α hαh) hαX
    · intro hle
      exfalso
      have hκρ : M.mem κ.val C.ρ := C.ordinal_mem hκ.1 κ.property
      obtain ⟨i, hi⟩ := ZF.exists_inclusionInjection C.zf (pairs C.zfc) (C.ordinal_above hα hαX)
      obtain ⟨g, hg⟩ := hle
      obtain ⟨k, hk⟩ := ZF.exists_compositionInjection C.zf (pairs C.zfc) hi hg
      obtain ⟨j, hj⟩ := ZF.exists_inclusionInjection C.zf (pairs C.zfc)
        (fun x hx => C.ρ_ordinal.transitive κ.val hκρ x hx)
      have he := ZF.equinumerous_of_cardinalLessOrEqual C.zf (pairs C.zfc) ⟨j, hj⟩ ⟨k, hk⟩
      exact C.inacc.2.1.1.2 κ.val hκρ he

/-! ### The three properties of `V_ρ` -/

theorem gch {θ : M.Domain} (hg : GCHBelow_d (pairs C.zfc) C.ω θ) (hρθ : M.MemberSubset C.ρ θ) :
    GCH_d (pairs C.zQ) := by
  intro w κ P h hw hκ hP hh
  have hκM := C.infCard_up hw hκ
  have hκρ : M.mem κ.val C.ρ := C.ordinal_mem hκM.1.1 κ.property
  have hhM := C.hartogs_up hκM.1 hh
  exact (C.equinumerous P h).mpr
    (hg κ.val P.val h.val (hρθ κ.val hκρ) hκM ((C.powerSet P κ).mp hP) hhM)

theorem noInaccessible (hmin : ∀ κ, M.mem κ C.ρ → ¬ Inaccessible_d (pairs C.zfc) C.ω κ) :
    Graph.NoInaccessible_d (pairs C.zQ) := by
  intro w κ hw hκ
  have hs : Sc_inaccessible_d w.val C.X κ.val := by
    refine ⟨w.property, κ.property, ?_⟩
    have ext := rt_model_ext_l C.zfc.1 C.tr C.nx
    simp only [sc_inaccessible_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_isRegularCardinal_iff (rt_pair_l C.tr C.nx C.zfc.1 C.hp) ext,
      Formula.satisfies_isStrongLimitCardinal_iff (rt_pair_l C.tr C.nx C.zfc.1 C.hp) ext]
    rw [← C.pairs_eq]
    exact hκ
  obtain ⟨h1, h2, h3⟩ := sc_v_inaccessible_up_l C.kp C.limit C.rank hs
  rw [C.omega_eq w hw] at h1
  exact hmin κ.val (C.ordinal_mem h2.1.1 κ.property) ⟨h1, h2, h3⟩

theorem centered {θ : M.Domain} (cen : CenteredBelow_d (pairs C.zfc) C.ω θ)
    (hρθ : M.MemberSubset C.ρ θ) :
    ∀ w μ κ : C.Q.Domain, C.Q.IsOmega w → C.Q.IsInfiniteCardinal (pairs C.zQ) w μ →
      C.Q.IsCardinalSuccessor (pairs C.zQ) κ μ → CenteredIdeal_d (pairs C.zQ) κ := by
  intro w μ κ hw hμ hκ
  have hμM := C.infCard_up hw hμ
  have hκM := C.succ_up hκ
  have hκρ : M.mem κ.val C.ρ := C.ordinal_mem hκM.1.1 κ.property
  obtain ⟨P, J, lab, hP, hJP, hκJ, hdown, hsmall, hunion, hlab, hH⟩ :=
    cen μ.val κ.val hμM hκM (hρθ κ.val hκρ)
  have PX : M.mem P C.X := v_power_mem_l (pairs C.zfc) C.rank C.limit κ.property hP
  have JX : M.mem J C.X := C.sub_mem PX hJP
  have labX : M.mem lab C.X := fn_mem C.zfc C.rank C.limit PX κ.property hlab
  let P' : C.Q.Domain := ⟨P, PX⟩
  let J' : C.Q.Domain := ⟨J, JX⟩
  let lab' : C.Q.Domain := ⟨lab, labX⟩
  refine ⟨P', J', lab', (C.powerSet P' κ).mpr hP, (C.memberSubset J' P').mpr hJP, hκJ,
    ?_, ?_, ?_, (C.fnFromTo lab' P' κ).mpr hlab, ?_⟩
  · intro A B hB hAB
    exact hdown A.val B.val hB ((C.memberSubset A B).mp hAB)
  · intro A hA hlt
    exact hsmall A.val hA ((C.cardLT A κ).mp hlt)
  · intro S U hS hlt hU
    exact hunion S.val U.val ((C.memberSubset S J').mp hS) ((C.cardLT S κ).mp hlt)
      ((C.union U S).mp hU)
  · intro ξ hξ
    obtain ⟨H, hHP, hHJ, hHall, hHint⟩ := hH ξ.val hξ
    have HX : M.mem H C.X := C.sub_mem PX hHP
    let H' : C.Q.Domain := ⟨H, HX⟩
    refine ⟨H', (C.memberSubset H' P').mpr hHP, fun A hA => hHJ A.val hA,
      fun A hA hAJ hlabA => hHall A.val hA hAJ ((C.pairMember A ξ lab').mp hlabA),
      fun A B D hA hB hD => hHint A.val B.val D.val hA hB (fun x => ?_)⟩
    constructor
    · intro hx
      exact (hD ⟨x, C.tr D.val D.property x hx⟩).mp hx
    · intro hx
      exact (hD ⟨x, C.tr A.val A.property x hx.1⟩).mpr hx

end CutData

/-- **T9, the cut** (field `Open.cut`): the final extension gives a model of ZFC with GCH,
no inaccessible, and `C(κ)` at every successor `κ`. -/
theorem cut (N : Structure.{v}) (hN : FinalExtension N) :
    ∃ M : Structure.{v}, ∃ h : M.Models ZFC, Graph.FinalModel_d (pairs h) := by
  obtain ⟨ω, θ, hω, hθ, hg, hc⟩ := hN.top
  obtain ⟨ρ, hρ, hρθ, hmin⟩ := least_inaccessible hN.zfc hθ
  obtain ⟨X, hX⟩ := ZF.v_exists_l (pairs hN.zfc) (ZFC.models_zf_l hN.zfc) hρ.2.1.1.1
  let C : CutData N := ⟨hN.zfc, ω, ρ, X, hω, hρ, hX⟩
  exact ⟨C.Q, C.zQ,
    { gch := C.gch hg hρθ
      noInaccessible := C.noInaccessible hmin
      centered := C.centered hc hρθ }⟩

end E739.Final
