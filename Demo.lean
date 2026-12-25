module
import PlanarWords.Tabulated
import PlanarWords.Examples
public meta import PlanarWords.Tabulated
public meta import PlanarWords.Examples

/-! Small executable checks. The unbounded correctness theorems do not
depend on these evaluations. -/
open PW PW.Distance
namespace Demo
abbrev pairGraph : SimpleGraph (Fin 2) := Examples.ofPairs [(0,1)]
abbrev triangleGraph : SimpleGraph (Fin 3) := Examples.ofPairs [(0,1),(1,2),(2,0)]

/-- info: true -/
#guard_msgs in
#eval decideGraph (⊥ : SimpleGraph (Fin 0))

/-- info: true -/
#guard_msgs in
#eval decideGraph (⊥ : SimpleGraph (Fin 1))

/-- info: true -/
#guard_msgs in
#eval decideGraph pairGraph

/-- info: 2 -/
#guard_msgs in
#eval (choices triangleGraph).card

/-- info: true -/
#guard_msgs in
#eval localSearch triangleGraph (Listing.fin 3)

example : ∃ w : List (Fin 6), Examples.prism.WordRepresents w := by
  rw [← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents,word_iff_good]
  exact ⟨_,Examples.prism_colouring⟩

example : ¬∃ w : List (Fin 7), Examples.mycielskiK3.WordRepresents w :=
  Examples.obstruction
end Demo
