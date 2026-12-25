/-
WP-B interface (25 Dec 2026): what §§8–9 use of the interleaved Radin forcing of §7.

Paper: Javilop/erdos-739-chromatic-interpolation@fc32105, paper.tex v2, §7 ("Facts used from
E", "Direct closure", Lemma lower), §8 (Lemma top), §9 ("Factorization at consecutive points").
Plan: LEAN-PIECES-PLAN.md §4 (T7) and §5 (WP-B).

## Representation

The forcing `P` is a Mathlib preorder (smaller is stronger) with a direct order, that is, an
instance of the toolkit's `ForcingToolkit.Prikry.PrikryType` (Javilop/lean-forcing-toolkit,
`ForcingToolkit.BV.Radin`, pinned at 6094341). Boolean values are
SerafimBatzoglou/supercompact-galvin's (BZ) through the toolkit's `frameOf P`.

The structures are `Prop`-valued obligations taken as hypotheses; nothing is assumed as an axiom.

## Who discharges what

* `Facts.prikry`: E, Thm 6.5 (Cummings), with `Decides D q` meaning that the open set `D` is
  dense below `q` or misses the cone of `q`. Generic core done in the toolkit
  (`ForcingToolkit.Radin.Cond.prikryAt_all_of_top`, 4622705) modulo the top-only case `htop`
  (WP-B, in progress); B2 transfers it to the interleaved forcing.
* `Facts.directClosed`: §7 "Direct closure". Generic core: toolkit `Cond.directClosedAt`.
* `Facts.smallFactor`, `Facts.read` (E, Cor. 6.7, also over a small product factor) are proved
  here from `prikry` and `directClosed`, by the toolkit's `Prikry.decisiveAt_of_directClosedAt`
  (BZ `refine_many`), `Prikry.DecisiveAt.reduce_prod` and `Prikry.DecisiveAt.read`.
* `Facts.factor`: the split at a quadruple (toolkit `Cond.glue_low_up`, `Cond.split`) and
  Lemma lower (centredness by stems: toolkit `Cond.centeredBy_stems`); B2 adds the collapse
  coordinates and the class of the last one-variable function.
* `Top.keepsRegular`: Lemma top (§8), plan item T8 (WP-C).
* Not yet here: the generic club of ground Mahlo points (E, Lemma 6.4) and the density of
  conditions displaying consecutive points of it. They are statements about names and will be
  added in BZ's name vocabulary when T9 fixes how it reads the generic club.

## Reuse search record (rule 1), 25 Dec 2026

* BZ e1705c5: `WeakBounds/Truth.lean` (`Frame`, `Truth`, `SubName`, `ground`),
  `WeakBounds/Names.lean` (`Agrees`), `WeakBounds/Fusion.lean`
  (`ClosedBelow`, `refine_many`), `WeakBounds/Collapse.lean` (`Col t L`, the collapse used for
  `Col(u^{+4}, v)`), `WeakBounds/Preparation.lean` (`KeepsRegular`). BZ has no Prikry or Radin
  forcing, no direct order and no frame built from a Mathlib preorder.
* Toolkit (Javilop/lean-forcing-toolkit 4622705): `PrikryType`, `PrikryAt`, `DecisiveAt`,
  `DirectClosedAt`, `frameOf`, `decisiveAt_of_directClosedAt`, `reduce_prod`, `read` (WP-B) and
  `ForcingToolkit.BV.CenteredBy` (WP-A), all imported.
* PaperLib 73c76b4, XC 4839a99 (`Erdos623/Prikry/*`, internal Prikry forcing), Mathlib fc4f59e:
  no Radin forcing and no external Prikry property.
-/
module

public import ForcingToolkit.BV.Radin.Bridge
public import ForcingToolkit.BV.LargeCardinal.Centered
public import WeakBounds.Preparation
public import WeakBounds.Collapse

@[expose] public section

namespace E739.Radin

open Cardinal WeakBounds WeakBounds.Forcing ForcingToolkit.Prikry

universe u

variable {P : Type u} [Preorder P] [PrikryType P]

/-- The cardinal `a^{+n}`. -/
noncomputable def plus (n : ℕ) (a : Cardinal.{u}) : Cardinal.{u} := Order.succ^[n] a

/-- The cone below `p`. -/
abbrev Cone {Q : Type u} [Preorder Q] (p : Q) := {q : Q // q ≤ p}

/-- The splitting of a cone at consecutive points `u < v` (§9, "Factorization at consecutive
points"): the cone below `p` is `F_u × D_{u,v} × T_v`, where `F_u` is the lower factor through
`u`, of size `≤ u⁺` and `u`-centred (Lemma lower, and the finite product description when `u`
is the minimum or a successor point); `D_{u,v}` is a cone of `Col(u^{+4}, v)`; and `T_v` is
(isomorphic to) the cone of a condition whose first point is `v`. -/
def Factorization (start : P → Cardinal.{u}) (p : P) (u v : Cardinal.{u}) : Prop :=
  ∃ (F D T : Type u) (_ : Preorder F) (_ : Preorder D) (_ : Preorder T),
    Nonempty (Cone p ≃o F × D × T) ∧
    #F ≤ Order.succ u ∧ ForcingToolkit.BV.CenteredBy (frameOf F) u ∧
    (∃ c : Col (plus 4 u) v, Nonempty (D ≃o Cone c)) ∧
    (∃ t : P, start t = v ∧ Nonempty (T ≃o Cone t))

variable (P) in
/-- **What §9 uses of the interleaved Radin forcing of §7**, below the fixed two-entry
condition. The direct order is the `PrikryType` instance; `start p` is the first point of `p`
(the cardinal `a` of "a cone starting at `a`"); `Display p u v` says that `u < v` are
consecutive points displayed by `p` with the collapse `Col(u^{+4}, v)` between them. -/
structure Facts (start : P → Cardinal.{u}) (Display : P → Cardinal.{u} → Cardinal.{u} → Prop) :
    Prop where
  start_of_dle : ∀ {q p : P}, q ≤* p → start q = start p
  /-- The Prikry property (E, Thm 6.5): every open set is decided by a direct extension. -/
  prikry : ∀ p : P, PrikryAt p
  /-- Direct closure (§7, E p. 24): the direct order of a cone starting at `a` is
  `(2^a)^{++}`-closed. -/
  directClosed : ∀ p : P, DirectClosedAt (plus 2 (2 ^ start p)) p
  /-- The factorisation at displayed consecutive points (§9) with Lemma lower (§7). -/
  factor : ∀ p u v, Display p u v → Factorization start p u v

/-- Lemma top (§8; plan item T8, WP-C): forcing below the fixed condition `p₀` keeps `θ`
regular, in BZ's form. -/
structure Top (p₀ : P) (θ : Cardinal.{u}) : Prop where
  keepsRegular : KeepsRegular (frameOf (Cone p₀)) θ

namespace Facts

variable {start : P → Cardinal.{u}} {Display : P → Cardinal.{u} → Cardinal.{u} → Prop}

/-- Fewer than `(2^a)^{++}` open sets are decided by one direct extension (§7, end of
"Direct closure"). -/
theorem decisive (h : Facts P start Display) (p : P) : DecisiveAt (plus 2 (2 ^ start p)) p :=
  decisiveAt_of_directClosedAt (h.directClosed p) fun q _ => h.prikry q

/-- **E, Cor. 6.7 over a small product factor** (§7, end of "Direct closure"): for a ground
forcing `S` and open sets `D i` of `P × S`, with `#(I × S) < (2^a)^{++}`, one direct extension
`q` of `p` decides every section `{r | (r, s) ∈ D i}`; so below `q` an `S`-name for a subset of
`I` is coded by a ground subset of `I × S`. -/
theorem smallFactor (h : Facts P start Display) (p : P) {S : Type u} [Preorder S] {I : Type u}
    (hIS : #(I × S) < plus 2 (2 ^ start p)) (D : I → Set (P × S))
    (hlow : ∀ i, IsLowerSet (D i)) :
    ∃ q, q ≤* p ∧ ∀ i s, Decides {r | (r, s) ∈ D i} q :=
  DecisiveAt.reduce_prod (h.decisive p) hIS D hlow

/-- **No new subsets** (E, Cor. 6.7): every BZ name for a subset of a set of size
`< (2^a)^{++}` agrees with a ground subset below a direct extension of `p`. -/
theorem read (h : Facts P start Display) (p : P) {X : Type u}
    (hX : #X < plus 2 (2 ^ start p)) (a : SubName (frameOf P) X) :
    ∃ q, q ≤* p ∧ ∃ s : Set X, Agrees (frameOf P) q a (ground (frameOf P) s) :=
  DecisiveAt.read (h.decisive p) hX a

/-- Every BZ truth value is decided by a direct extension. -/
theorem decide_truth (h : Facts P start Display) (p : P) (a : Truth (frameOf P)) :
    ∃ q, q ≤* p ∧ (a.holds q ∨ a.neg.holds q) :=
  PrikryAt.decide_truth (h.prikry p) a

end Facts

end E739.Radin
