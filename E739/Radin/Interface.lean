/-
WP-B interface (25 Dec 2026): what §§8–9 use of the interleaved Radin forcing of §7.

Paper: Javilop/erdos-739-chromatic-interpolation@fc32105, paper.tex v2, §7 ("Facts used from
E", "Direct closure", Lemma lower), §8 (Lemma top), §9 ("Factorization at consecutive points").
Plan: LEAN-PIECES-PLAN.md §4 (T7) and §5 (WP-B).

## Representation

The forcing `P` is a Mathlib preorder (smaller is stronger), as in SerafimBatzoglou/
supercompact-galvin (BZ) and in Javilop/lean-forcing-toolkit `ForcingToolkit.BV.Radin`; Boolean
values are BZ's through `frameOf P`. Everything here is stated in BZ and Mathlib vocabulary only,
so E739 does not yet need to require the toolkit (WP-A owns E739's lakefile).

The structures are `Prop`-valued obligations taken as hypotheses; nothing is assumed as an axiom.

## Who discharges what

* `Facts.prikry`: E, Thm 6.5 (Cummings). Generic core done in the toolkit
  (`ForcingToolkit.Radin.Cond.prikryAt_all_of_top`, 50f59e6) modulo the top-only case `htop`
  (WP-B, in progress); B2 transfers it to the interleaved forcing.
* `Facts.directClosed`: §7 "Direct closure". Generic core: toolkit `Cond.directClosedAt`.
* `Facts.smallFactor` (E, Cor. 6.7 over a small product factor): follows from `prikry` and
  `directClosed` by toolkit `Prikry.decisiveAt_of_directClosedAt` (BZ `refine_many`) and
  `Prikry.DecisiveAt.reduce_prod`; it is a field only until the toolkit is required here.
* `Facts.factor`: the split at a quadruple (toolkit `Cond.glue_low_up`, `Cond.split`) and
  Lemma lower (centredness by stems: toolkit `Cond.centeredBy_stems`); B2 adds the collapse
  coordinates and the class of the last one-variable function.
* `Top.keepsRegular`: Lemma top (§8), plan item T8 (WP-C).
* Not yet here: the generic club of ground Mahlo points (E, Lemma 6.4) and the density of
  conditions displaying consecutive points of it. They are statements about names and will be
  added in BZ's name vocabulary when T9 fixes how it reads the generic club.

## Reuse search record (rule 1), 25 Dec 2026

* BZ e1705c5: `WeakBounds/Truth.lean` (`Frame`, `Truth`, `Distributes`), `WeakBounds/Fusion.lean`
  (`ClosedBelow`, `refine_many`), `WeakBounds/Collapse.lean` (`Col t L`, the collapse used for
  `Col(u^{+4}, v)`), `WeakBounds/Preparation.lean` (`KeepsRegular`). BZ has no Prikry or Radin
  forcing, no direct order and no frame built from a Mathlib preorder.
* Toolkit (Javilop/lean-forcing-toolkit 50f59e6): `ForcingToolkit.Prikry.frameOf`,
  `ForcingToolkit.BV.CenteredBy` (WP-A). `frameOf` and `CenteredBy` below repeat those two
  definitions word for word, because E739 does not require the toolkit yet; they are to be
  replaced by imports when it does.
* PaperLib 73c76b4, XC 4839a99 (`Erdos623/Prikry/*`, internal Prikry forcing), Mathlib fc4f59e:
  no Radin forcing and no external Prikry property.
-/
module

public import WeakBounds.Preparation
public import WeakBounds.Collapse

@[expose] public section

namespace E739.Radin

open Cardinal WeakBounds WeakBounds.Forcing

universe u

variable {P : Type u} [Preorder P]

/-- A Mathlib preorder as a BZ frame (as toolkit `ForcingToolkit.Prikry.frameOf`). -/
def frameOf (P : Type u) [Preorder P] : Frame P where
  le := (· ≤ ·)
  refl := le_refl
  trans h₁ h₂ := le_trans h₁ h₂

/-- `R` is covered by at most `μ` centred sets (as toolkit `ForcingToolkit.BV.CenteredBy`). -/
def CenteredBy {X : Type u} (R : Frame X) (μ : Cardinal.{u}) : Prop :=
  ∃ (C : Type u) (F : C → Set X), #C ≤ μ ∧ (∀ p, ∃ c, p ∈ F c) ∧
    ∀ c, ∀ t : Finset X, t.Nonempty → (↑t : Set X) ⊆ F c → ∃ z, ∀ q ∈ t, R.le z q

/-- The cardinal `a^{+n}`. -/
noncomputable def plus (n : ℕ) (a : Cardinal.{u}) : Cardinal.{u} := Order.succ^[n] a

/-- The cone below `p`. -/
abbrev Cone (p : P) := {q : P // q ≤ p}

/-- `q` decides the open set `D`: it lies in `D` or no extension does. -/
def Decides (D : Set P) (q : P) : Prop := q ∈ D ∨ ∀ r ≤ q, r ∉ D

/-- Chains of length `< κ` in the direct order below `p` have lower bounds there
(BZ's `ClosedBelow κ` for the direct cone of `p`). -/
def DirectClosed (dle : P → P → Prop) (κ : Cardinal.{u}) (p : P) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], #I < κ → ∀ f : I → P,
    (∀ i, dle (f i) p) → (∀ i j, i ≤ j → dle (f j) (f i)) → ∃ q, dle q p ∧ ∀ i, dle q (f i)

/-- The splitting of a cone at consecutive points `u < v` (§9, "Factorization at consecutive
points"): the cone below `p` is `F_u × D_{u,v} × T_v`, where `F_u` is the lower factor through
`u`, of size `≤ u⁺` and `u`-centred (Lemma lower, and the finite product description when `u`
is the minimum or a successor point); `D_{u,v}` is a cone of `Col(u^{+4}, v)`; and `T_v` is
(isomorphic to) the cone of a condition whose first point is `v`. -/
def Factorization (start : P → Cardinal.{u}) (p : P) (u v : Cardinal.{u}) : Prop :=
  ∃ (F D T : Type u) (_ : Preorder F) (_ : Preorder D) (_ : Preorder T),
    Nonempty (Cone p ≃o F × D × T) ∧
    #F ≤ Order.succ u ∧ CenteredBy (frameOf F) u ∧
    (∃ c : Col (plus 4 u) v, Nonempty (D ≃o Cone c)) ∧
    (∃ t : P, start t = v ∧ Nonempty (T ≃o Cone t))

/-- **What §9 uses of the interleaved Radin forcing of §7**, below the fixed two-entry
condition. `dle` is the direct order; `start p` is the first point of `p` (the cardinal `a` of
"a cone starting at `a`"); `Display p u v` says that `u < v` are consecutive points displayed
by `p` with the collapse `Col(u^{+4}, v)` between them. -/
structure Facts (dle : P → P → Prop) (start : P → Cardinal.{u})
    (Display : P → Cardinal.{u} → Cardinal.{u} → Prop) : Prop where
  dle_refl : ∀ p, dle p p
  dle_trans : ∀ {r q p}, dle r q → dle q p → dle r p
  le_of_dle : ∀ {q p}, dle q p → q ≤ p
  start_of_dle : ∀ {q p}, dle q p → start q = start p
  /-- The Prikry property (E, Thm 6.5): every open set is decided by a direct extension. -/
  prikry : ∀ (p : P) (D : Set P), IsLowerSet D → ∃ q, dle q p ∧ Decides D q
  /-- Direct closure (§7, E p. 24): the direct order of a cone starting at `a` is
  `(2^a)^{++}`-closed. -/
  directClosed : ∀ p : P, DirectClosed dle (plus 2 (2 ^ start p)) p
  /-- E, Cor. 6.7 over a small product factor (§7, end of "Direct closure"): for a ground
  forcing `S` and fewer than `(2^a)^{++}` open sets of `P × S` (with `#(I × S)` small), one
  direct extension `q` of `p` makes membership independent of the `P`-coordinate below `q`. -/
  smallFactor : ∀ (p : P) (S : Type u) [Preorder S] (I : Type u),
    #(I × S) < plus 2 (2 ^ start p) → ∀ D : I → Set (P × S), (∀ i, IsLowerSet (D i)) →
      ∃ q, dle q p ∧ ∀ i s, ∀ r ≤ q, ((r, s) ∈ D i ↔ (q, s) ∈ D i)
  /-- The factorisation at displayed consecutive points (§9) with Lemma lower (§7). -/
  factor : ∀ p u v, Display p u v → Factorization start p u v

/-- Lemma top (§8; plan item T8, WP-C): forcing below the fixed condition `p₀` keeps `θ`
regular, in BZ's form. -/
structure Top (p₀ : P) (θ : Cardinal.{u}) : Prop where
  keepsRegular : KeepsRegular (frameOf (Cone p₀)) θ

/-- An open set of `P` is decided in the sense of BZ's truth values. -/
theorem Facts.decide_truth {dle : P → P → Prop} {start : P → Cardinal.{u}}
    {Display : P → Cardinal.{u} → Cardinal.{u} → Prop} (h : Facts dle start Display) (p : P)
    (a : Truth (frameOf P)) : ∃ q, dle q p ∧ (a.holds q ∨ a.neg.holds q) := by
  obtain ⟨q, hq, hdec⟩ := h.prikry p {q | a.holds q} fun _ _ hba ha => a.down hba ha
  refine ⟨q, hq, ?_⟩
  rcases hdec with h | h
  · exact Or.inl h
  · exact Or.inr fun r hr => h r hr

end E739.Radin
