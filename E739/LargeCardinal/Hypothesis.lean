/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# The large-cardinal hypothesis (WP-A, T1)

Paper v2 (Javilop/erdos-739-chromatic-interpolation@fc32105), §6, Proposition `prep`:
"Starting with GCH and a huge cardinal". `Hyp` states this in Lean's ambient universe, with
hugeness in the measure form of Javilop/lean-forcing-toolkit (`ForcingToolkit.BV.Huge`,
Kanamori, *The Higher Infinite*, Thm 24.8). WP-D's `E739.Contract Hyp`
(E739/Interfaces.lean) takes it as its argument.

* `Hyp`; `Hyp.of_twoHuge`: GCH and BZ's two-huge hypothesis (`Galvin.Huge.TwoHuge`,
  SerafimBatzoglou/supercompact-galvin@e1705c5) give `Hyp`.
* `Hyp.top`: the huge `θ` and its target `Ω` are inaccessible, and `θ` is almost huge with
  target `Ω` (toolkit `Huge.tower`), the input of paper §5 and §6.
* `HypReflect`: `Hyp` plus the reflection of towers of paper §6 (`Huge.ReflectsTowers`),
  a stronger hypothesis to use while T2 (c) is open; `HypReflect.hyp`.

## Search record (25 Dec 2026, before writing)
* PaperLib v4.36.0 (google-deepmind/formal-papers@73c76b4)
  `Cardinal.GeneralizedContinuumHypothesis`: used. Mathlib fc4f59e has no GCH predicate.
* Huge and almost-huge cardinals: none in Mathlib, PaperLib, BZ or `gh search code`
  (see the toolkit modules `Huge` and `Tower`).
-/
module

public import ForcingToolkit.BV.LargeCardinal.Tower
public import PaperLib.SetTheory.Cardinal.GeneralizedContinuum

@[expose] public section

open Cardinal ForcingToolkit.BV

universe u

namespace E739.LargeCardinal

/-- The hypothesis of the paper: GCH and a huge cardinal (in universe `u`). -/
def Hyp : Prop :=
  Cardinal.GeneralizedContinuumHypothesis.{u} ∧ ∃ θ Ω : Cardinal.{u}, Nonempty (Huge θ Ω)

/-- GCH and BZ's two-huge hypothesis give the hypothesis of the paper. -/
theorem Hyp.of_twoHuge {α β γ : Cardinal.{u}} (hgch : Cardinal.GeneralizedContinuumHypothesis.{u})
    (H : Galvin.Huge.TwoHuge α β γ) : Hyp.{u} :=
  ⟨hgch, α, β, ⟨H.toHuge⟩⟩

/-- Under the hypothesis, the huge `θ` and its target `Ω` are inaccessible and `θ` is almost
huge with target `Ω`. -/
theorem Hyp.top (h : Hyp.{u}) :
    ∃ θ Ω : Cardinal.{u}, θ < Ω ∧ θ.IsInaccessible ∧ Ω.IsInaccessible ∧ AlmostHuge θ Ω := by
  obtain ⟨_, θ, Ω, ⟨H⟩⟩ := h
  exact ⟨θ, Ω, H.lt, H.kappa_inacc, H.lambda_inacc, H.almostHuge⟩

/-- The hypothesis together with the reflection of almost hugeness used in paper §6
(Eskew p. 17): a huge cardinal whose derived normal measure contains a set all of whose
pairs `a < b` have `a` almost huge with target `b`. In ZFC this follows from a huge cardinal
(WP-A item T2 (c), not yet formalized); until then it can serve as the contract's
hypothesis, recorded as such. -/
def HypReflect : Prop :=
  Cardinal.GeneralizedContinuumHypothesis.{u} ∧
    ∃ (θ Ω : Cardinal.{u}) (H : Huge θ Ω), H.ReflectsTowers

theorem HypReflect.hyp (h : HypReflect.{u}) : Hyp.{u} :=
  ⟨h.1, by obtain ⟨θ, Ω, H, -⟩ := h.2; exact ⟨θ, Ω, ⟨H⟩⟩⟩

end E739.LargeCardinal
