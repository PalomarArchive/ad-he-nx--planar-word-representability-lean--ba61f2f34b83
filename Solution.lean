module

public import PlanarWords

/-!
# Word-representable planar graphs

The proof of PW.sphere_iff is in PlanarWords.MapReverse. The remaining
statements use the block criterion, the face-weight theorem and the explicit
wheel construction. The ranked arcs below unfold to the adjacency relation
of PW.direct. Injectivity gives precisely one direction on each edge.
-/

@[expose] public section
noncomputable section

namespace PW
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : Surface V}

namespace Paper

/-- Orient each edge towards its higher rank. A traversal has cost zero
precisely when it follows the orientation. -/
def forward (G : SimpleGraph V) (r : V → ℕ) (x y : V) :=
  Edge G univ x y ∧ desc r x y = 0

/-- The order gives an acyclic orientation. Each directed path on at least four
vertices with an arc from first to last must contain every forward arc. -/
def SemiTransitive (G : SimpleGraph V) (r : V → ℕ) :=
  (∀ v, ¬ Relation.TransGen (forward G r) v v) ∧
  ∀ (n : ℕ) (hn : 4 ≤ n) (a : Fin n → V), Function.Injective a →
    (∀ (i : ℕ) (hi : i + 1 < n),
      forward G r (a ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩) (a ⟨i + 1, hi⟩)) →
    forward G r (a ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 3) hn⟩)
      (a ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 3) hn) (Nat.succ_pos 0)⟩) →
    ∀ i j : Fin n, i < j → forward G r (a i) (a j)

end Paper

namespace Paper

/-- Theorem 1. A block decomposition exists. For every such decomposition,
a word exists exactly when some prescription passes. The passing signs are
exactly those realized by semi-transitive orientations, independently of the splits. -/
theorem block_partitions (hp : SpherePlanar G) :
    (∃ d : Pieces G univ, Blocks G d) ∧
    (∀ d : Pieces G univ, Blocks G d →
      d.splits ≤ 2 * Fintype.card V - 3 ∧
      ((∃ w : List V, G.WordRepresents w) ↔ ∃ s, passes d s) ∧
      (∀ s, passes d s ↔ ∃ r : V → ℕ, Function.Injective r ∧ SemiTransitive G r ∧
        ∀ ⦃x y z⦄, Tri G univ x y z → s x y z = encode (turn (desc r)) x y z)) ∧
    (∀ d d' : Pieces G univ, Blocks G d → Blocks G d' → ∀ s, passes d s ↔ passes d' s) := by
  obtain ⟨existsTree, characterize, independentSigns⟩ := block_criterion hp
  refine ⟨existsTree, ?_, independentSigns⟩
  intro d hd
  obtain ⟨size, words, signs⟩ := characterize d hd
  refine ⟨size, words, fun s => (signs s).trans ?_⟩
  constructor
  · rintro ⟨r, hr, orient, agree⟩
    exact ⟨r, hr, orient.2, agree⟩
  · rintro ⟨r, hr, semi, agree⟩
    refine ⟨r, hr, ⟨?_, semi⟩, agree⟩
    have acyclic : (direct G univ (desc r)).IsAcyclic := semi.1
    refine ⟨acyclic.isOriented, ?_⟩
    ext x y
    change (x ≠ y ∧ (forward G r x y ∨ forward G r y x)) ↔ G.Adj x y
    constructor
    · rintro ⟨_, ⟨e, _⟩ | ⟨e, _⟩⟩
      · exact e.adj
      · exact e.adj.symm
    · intro h
      have e : Edge G univ x y := ⟨mem_univ _, mem_univ _, h⟩
      have o : Orient G univ (desc r) := descOrient hr
      refine ⟨h.ne, ?_⟩
      rcases o.bit e with hxy | hxy
      · exact .inl ⟨e, hxy⟩
      · have := o.rev e
        exact .inr ⟨e.flip, by omega⟩

/-- Corollary 7. Real face weights characterize word-representability for
any labelled spherical embedding of the graph. -/
theorem face_weights (e : SphereEmbedding P G univ) :
    (∃ w : List V, G.WordRepresents w) ↔ ∃ b, LeftWeights P G univ b := by
  exact corollary_seven e.plane

/-- Theorem 8. For each t ≥ 3 there is a 2-connected planar graph on 3t + 1
vertices where all tests with fewer than t parts pass for a prescription, yet
the singleton copartition fails by one. The graph admits no representing word. -/
theorem partition_obstructions (t : ℕ) (ht : 3 ≤ t) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (H : SimpleGraph X) (Q : Surface X),
      SpherePlanar H ∧ TwoConnected H univ ∧ Witness Q H t := by
  exact ⟨Wheel.Pt (t - 3), inferInstance, inferInstance, Wheel.graph (t - 3),
    Wheel.surface (t - 3), sharpness t ht⟩

end Paper
end PW

#print axioms PW.sphere_iff
#print axioms PW.Paper.block_partitions
#print axioms PW.Paper.face_weights
#print axioms PW.Paper.partition_obstructions
