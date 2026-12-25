/-
WP-D, T10 (25 Dec 2026): graphs, colorings and chromatic numbers inside a model of ZFC,
Galvin's statement `GI` read inside the model, and the internal mirror of Layer 1's
`FinalModel`.

Paper: Javilop/erdos-739-chromatic-interpolation@fc32105, §1 (statement GI), §9 (final
model). Layer 1: same repository, formal/Final.lean (`GI`, `FinalModel`, `GlobalFinalModel`)
and formal/Palette.lean (`chromaticCardinal`, which follows Formal Conjectures).

Chromatic numbers are not absolute between models, so every notion below is interpreted
inside the model `M`: vertex sets, edge relations, colorings and cardinals are elements of
`M`, and functions are coded by sets of YM's ordered pairs in `M`.

## Reuse search record (rule 1), 25 Dec 2026
* YesMetaZFC@fdf328e: no graph, coloring or chromatic-number notion. grep over all
  4,647 files for `chromatic|Coloring|coloring|SimpleGraph` finds only syntax-graph
  helpers (`*Graph.lean` code the graphs of functions, not combinatorial graphs).
* BZ e1705c5: `WeakBounds/Graph.lean` and `GraphCover`, `GraphTail` concern forcing
  names (Boolean-valued), not internal graphs.
* Mathlib fc4f59e: `SimpleGraph.Coloring`, `chromaticNumber` (Lean-level only).
  Layer 1 builds `chromaticCardinal` on top of these.
* GitHub code search (`--language lean`): "chromatic" with "Structure.Domain"
  gives no hit.
-/
import E739.Interfaces
import YesMetaZFC.SetTheory.GeneralizedContinuum

namespace E739.Graph

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe v

section Internal

variable {M : Structure.{v}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- `E` is a simple graph on `V`: a set of coded pairs of vertices, symmetric and
irreflexive. -/
def IsGraph_d (V E : M.Domain) : Prop :=
  M.IsSetRelationOn I E V ∧
    (∀ x y, M.PairMember I x y E → M.PairMember I y x E) ∧
    ∀ x, ¬ M.PairMember I x x E

/-- `c` is a proper coloring of the graph `(V, E)` with colors in `C`. -/
def IsColoring_d (V E C c : M.Domain) : Prop :=
  M.IsSetFunctionFromTo I c V C ∧
    ∀ x y a b, M.PairMember I x y E → M.PairMember I x a c → M.PairMember I y b c → a ≠ b

/-- `(V, E)` has chromatic number `m`: `m` is a cardinal, some proper coloring uses
colors in `m`, and no cardinal below `m` suffices. This is Formal Conjectures'
`chromaticCardinal` read inside `M` (the least cardinal admitting a coloring). -/
def IsChromatic_d (V E m : M.Domain) : Prop :=
  M.IsCardinal I m ∧ (∃ c, IsColoring_d I V E m c) ∧
    ∀ l, M.mem l m → M.IsCardinal I l → ∀ c, ¬ IsColoring_d I V E l c

/-- `(V', E')` is a subgraph of `(V, E)`: vertices and edges may be deleted. -/
def IsSubgraph_d (V' E' V E : M.Domain) : Prop :=
  IsGraph_d I V' E' ∧ M.MemberSubset V' V ∧ M.MemberSubset E' E

/-- Galvin's statement `GI` inside `M` (paper §1): for every graph of chromatic number `m`
and every infinite cardinal `n < m` there is a subgraph of chromatic number exactly `n`.
Layer 1's `Galvin.GI` (formal/Final.lean) is the same statement for Lean's `Type u`. -/
def GI_d : Prop :=
  ∀ ω V E m n, M.IsOmega ω → IsGraph_d I V E → IsChromatic_d I V E m →
    M.IsInfiniteCardinal I ω n → M.mem n m →
    ∃ V' E', IsSubgraph_d I V' E' V E ∧ IsChromatic_d I V' E' n

/-- `M` has no strongly inaccessible cardinal. -/
def NoInaccessible_d : Prop :=
  ∀ ω θ, M.IsOmega ω → ¬ Inaccessible_d I ω θ

/-- The internal mirror of Layer 1's `Galvin.GlobalFinalModel` (formal/Final.lean): GCH,
no inaccessible cardinal, and `C(κ)` at every successor of an infinite cardinal. Field by field:
`gch` ↔ `GlobalFinalModel.gch` (here YM's `GCH_d`), `noInaccessible` ↔
`GlobalFinalModel.noInaccessible`, `centered` ↔ `GlobalFinalModel.centered` (here
`CenteredIdeal_d`, the paper's `C(κ)`). The paper proves these in `V_ρ` of the final extension (§9). -/
structure FinalModel_d : Prop where
  gch : GCH_d I
  noInaccessible : NoInaccessible_d I
  centered : ∀ ω μ κ, M.IsOmega ω → M.IsInfiniteCardinal I ω μ →
    M.IsCardinalSuccessor I κ μ → CenteredIdeal_d I κ

end Internal

end E739.Graph
