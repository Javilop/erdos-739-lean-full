/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Lemma `gap`: from a tower lift to `C(κ)` (WP-A, T5 with T2 (d), (e))

Paper v2 (Javilop/erdos-739-chromatic-interpolation@fc32105), §5, Lemma `gap`, steps
"The quotient" and "Deriving the ideal". WP-A's interface for the rest of the proof:

* `GapLift R κ`: over a BZ frame `R` (the forcing `P * S` of Lemma `gap`, taking `V` to
  `V[G][F]`), an almost-huge tower over `κ`, a term order `C` for the quotient `D`, covered
  by `κ` centered families (the colours of Lemma `center` with the raw records), and a lift
  of the tower embedding over `R × C` (`ForcingToolkit.BV.TowerLift`; Eskew 2.9 is to
  produce it).
* `GapLift.centered`: then `C(κ)` holds in the `R`-extension, as a forced centered ideal on
  `Points κ` (Layer 1's index type), via `TowerLift.forcedCentered_crit`.

Still owed (WP-A T2 (d), (e), with WP-C's frames for `R(m,κ)`, `A`, `R(δ,λ)` and Lemma
`term`): a `GapLift` for the paper's `R`.

## Search record (25 Dec 2026, before writing)
* Everything used is in Javilop/lean-forcing-toolkit `ForcingToolkit.BV.LargeCardinal`
  (`TowerLift`, `IdealFromLift`, `ForcedIdeal`); no other library has lifts of towers.
-/
module

public import ForcingToolkit.BV.LargeCardinal.TowerLift

@[expose] public section

open Cardinal Set Filter Propagation WeakBounds.Forcing ForcingToolkit.BV

universe u

namespace E739.LargeCardinal

/-- WP-A's interface for Lemma `gap`: a tower over `κ`, a `κ`-centered term order `C` and a
lift of the tower embedding over `R × C`. -/
structure GapLift {P : Type u} (R : Frame P) (κ : Cardinal.{u}) : Prop where
  lift : ∃ (l : Cardinal.{u}) (𝒯 : Tower κ l) (C : Type u) (_ : Preorder C) (_ : Nonempty C)
    (_ : TowerLift R (pairOrder R C) 𝒯 Prod.fst) (F : Points κ → Set C),
    (∀ c, ∃ ξ, c ∈ F ξ) ∧
    ∀ ξ (s : Finset C), s.Nonempty → (↑s : Set C) ⊆ F ξ → ∃ d, ∀ c ∈ s, d ≤ c

/-- Lemma `gap`, last step: a `GapLift` forces `C(κ)`. -/
theorem GapLift.centered {P : Type u} {R : Frame P} {κ : Cardinal.{u}} (h : GapLift R κ) :
    ∃ mem : SubName R (Points κ) → Truth R, ForcedCenteredIdeal R κ (Points κ) mem := by
  obtain ⟨l, 𝒯, C, _, _, G, F, hcov, hcen⟩ := h.lift
  exact ⟨_, G.forcedCentered_crit F hcov hcen⟩

end E739.LargeCardinal
