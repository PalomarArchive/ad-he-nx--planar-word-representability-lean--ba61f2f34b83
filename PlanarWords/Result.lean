module
public import PlanarWords.Work
public import PlanarWords.MapReverse
public import PlanarWords.Witness

/-!
# Entry points for the paper

The input to the mathematical criterion is a finite simple graph admitting
spherical cyclic orders at the vertices. Existence of all intermediate
objects is proved. The input to the decision algorithm is just a labelled
finite graph with decidable adjacency.
-/
@[expose] public section
noncomputable section
namespace PW.Paper
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem realization (d : Pieces G univ) (s : Signs V) :
    passes d s ↔ ∃ r : V → ℕ, Function.Injective r ∧
      (direct G univ (desc r)).IsSemiTransitiveOrientationOf G ∧
      ∀ ⦃x y z⦄, Tri G univ x y z → s x y z = encode (turn (desc r)) x y z := by
  refine ⟨fun hp => (prescription d hp.1).mp hp,?_⟩
  rintro ⟨r,hi,ho,hr⟩
  have he : Extends G univ (turn (desc r)) :=
    ⟨_,good_of_agreement ho (descOrient hi) (fun _ _ e hz => ⟨e,hz⟩),fun {_ _ _} _ => rfl⟩
  have hc : Cyclic G univ s := by
    intro x y z p
    rw [hr p,hr p.rev,hr p.rot]
    exact cyclic_of_orders he.localOrders p
  exact (prescription d hc).mpr ⟨r,hi,ho,hr⟩

/-- Theorem 1 without a supplied decomposition. Every permitted choice
of embedding and splitting has exactly the same passing signs. -/
theorem criterion (hp : SpherePlanar G) :
    Nonempty (Pieces G univ) ∧
    ((∃ w : List V, G.WordRepresents w) ↔ ∃ s, ∀ d : Pieces G univ, passes d s) ∧
    (∀ (d d' : Pieces G univ) s, passes d s ↔ passes d' s) := by
  obtain ⟨_,⟨e⟩⟩ := hp.embedding
  exact ⟨e.plane.decompose,planar e,independent⟩

theorem word_iff_partitions (hp : SpherePlanar G) :
    (∃ w : List V, G.WordRepresents w) ↔ ∃ (d : Pieces G univ) (s : Signs V), passes d s := by
  obtain ⟨⟨d⟩,_,_⟩ := criterion hp
  exact ⟨fun h => ⟨d,(theorem_one d).mp h⟩,fun ⟨e,h⟩ => (theorem_one e).mpr h⟩

/-- The input to recognize consists of the graph itself. The complexity
bound uses the tabulated operation count defined in Distance.Work. -/
theorem recognition {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hp : SpherePlanar H) :
    (Distance.recognize H = true ↔ ∃ w : List (Fin n), H.WordRepresents w) ∧
    (Distance.choices H).card = 2 ^ Propagation.count H ∧
    Distance.Work.cost H (Distance.Listing.fin n) ≤
      2 ^ Propagation.count H * Distance.Work.polynomial n := by
  refine ⟨Distance.recognize_correct H hp.planar,Distance.trials H,?_⟩
  simpa only [Fintype.card_fin] using Distance.Work.cost_le H (Distance.Listing.fin n)

/-- Corollary 7 on the surface canonically constructed from the input rotation. -/
theorem real_weights {r : CyclicMap G} (hr : r.Spherical) :
    (∃ w : List V, G.WordRepresents w) ↔ ∃ b, LeftWeights r.surface G univ b :=
  corollary_seven (r.sphere hr).plane

/-- Theorem 8, including the unlabelled face-orbit form of planarity. -/
theorem sharpness (t : ℕ) (ht : 3 ≤ t) :
    SpherePlanar (Wheel.graph (t-3)) ∧ TwoConnected (Wheel.graph (t-3)) univ ∧
      Witness (Wheel.surface (t-3)) (Wheel.graph (t-3)) t := by
  have h := theorem_eight t ht
  obtain ⟨e⟩ := h.1
  refine ⟨e.spherePlanar,⟨?_,fun _ _ _ _ => Wheel.connected _ _ _,?_⟩,h⟩
  · rw [Wheel.card_vertices]; omega
  · intro x _ y hy z hz
    exact Wheel.deletion x y z (mem_erase.mp hy).1 (mem_erase.mp hz).1
end PW.Paper
