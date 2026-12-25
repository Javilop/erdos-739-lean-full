/- CI smoke test (WP-A). One module file importing the three pinned bases at once:
SerafimBatzoglou/supercompact-galvin (`Galvin`, `WeakBounds`), PaperLib and
xccElephant/zfc-forcing-lean. It checks that the `module` system and namespaces mix. -/
module

public import Galvin.TwoHuge
public import WeakBounds.Lift
public import WeakBounds.Antichains
public import PaperLib.SetTheory.Cardinal.GeneralizedContinuum
public import Erdos623.Syntax

@[expose] public section

namespace E739.CI

/-- A name from each base, so that a renamed declaration fails the build. -/
abbrev bases : List Lean.Name :=
  [``Galvin.Huge.TwoHuge, ``WeakBounds.Forcing.LiftFilter, ``WeakBounds.Forcing.maximal_anti,
   ``Cardinal.GeneralizedContinuumHypothesis, ``Erdos623.L_ZFC]

example := @Galvin.Huge.TwoHuge.gamma_inacc.{0}
example := @WeakBounds.Forcing.lifted_measures.{0}
example := Cardinal.GeneralizedContinuumHypothesis.{0}

end E739.CI
