module
public import PlanarWords.WheelSphere
public import PlanarWords.Paper

/-! Theorem 8, including the sphere rotation, two-connectivity and
an exact deficit of one in the copartition inequality. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
namespace Wheel

theorem singleton_co (n : ℕ) (i : ℕ) (hi : i ∈ holes n) :
    (D n).bound (labels n) values (holes n \ {i}) =
      (D n).K (labels n) values - 2 := by
  have hn : ({i} : Faces) ≠ holes n := by
    intro he; have := holes_card n; rw [← he,card_singleton] at this; omega
  have hm := partition_lower (singleton_subset_iff.mpr hi) (singleton_nonempty i).ne_empty hn
  simp at hm
  have hf : holes n \ {i} ≠ ∅ := by
    intro he
    exact hn (Subset.antisymm (singleton_subset_iff.mpr hi) (sdiff_eq_empty_iff_subset.mp he))
  have hp : holes n \ {i} ≠ (D n).T (labels n) := by
    rw [terminals]; intro he
    have hh : i ∈ holes n \ {i} := he.symm ▸ hi
    simp at hh
  have hh := (D n).le_raw hf hp values (Subset.refl (labels n))
  have := (D n).g_le_m ((holes n \ {i}) ∪ labels n)
  unfold Net.K Net.raw at *
  omega

theorem deficit (n : ℕ) :
    let T := holes n
    let K := (D n).K (labels n) values
    let f := (D n).bound (labels n) values
    (∑ i ∈ T, f (T \ {i})) = ((T.card : ℤ) - 1) * K - 1 := by
  dsimp only
  rw [sum_congr rfl (singleton_co n),sum_const,nsmul_eq_mul,total]
  ring

end Wheel
namespace Paper
open Wheel

def Witness {V : Type} [Fintype V] [DecidableEq V] (P : Surface V) (G : SimpleGraph V)
    (t : ℕ) :=
  Nonempty (SphereEmbedding P G univ) ∧
  (∀ x y : V, ∃ l, Walk G univ x y l) ∧
  (∀ v x y : V, x ≠ v → y ≠ v → ∃ l, Walk G (univ.erase v) x y l) ∧
  Fintype.card V = 3*t+1 ∧ (reps G univ).card = 7*t-1 ∧
  NoFour G univ ∧ ¬(∃ w : List V, G.WordRepresents w) ∧
  ∃ (h : Terminal P G univ) (s : Signs V) (a : Vector),
    let N := h.plane.net
    let W := P.W G univ
    let T := N.T W
    let k := N.K W a
    let f := N.bound W a
    T.card = t ∧ Cyclic G univ s ∧ Diamond G univ s ∧ K G univ s ∧
    (∀ i ∈ P.faces, ∀ x y z, Tri G univ x y z →
      List.Perm (P.rim G univ {i}) (triangle x y z) → a i = if s x y z = 1 then 2 else 1) ∧
    (∀ l, Parts T l → 2 ≤ l.length → l.length < t →
      k ≤ (l.map f).sum ∧ ((l.length : ℤ) - 1) * k ≤ (l.map fun X => f (T \ X)).sum) ∧
    (∑ i ∈ T, f (T \ {i})) = ((t : ℤ) - 1) * k - 1 ∧
    ¬ Checks T k f (T.toList.map fun i => {i})

theorem wheel_witness (n : ℕ) : Witness (surface n) (graph n) (n+3) := by
  have hc := cyclic_of_orders (orders n)
  refine ⟨embedding n,connected n,deletion,by simpa using card_vertices n,
    by have := edge_count n; omega,no_four n,?_,terminal n,encode (signs n),values,?_⟩
  · rw [← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents]; exact nonword n
  dsimp only
  rw [white]
  change ((D n).T (labels n)).card = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    (∀ l, Parts ((D n).T (labels n)) l → _ → _ → _ ∧
      _ ≤ (l.map fun X => (D n).bound (labels n) values ((D n).T (labels n) \ X)).sum) ∧
    (∑ i ∈ (D n).T (labels n), (D n).bound (labels n) values ((D n).T (labels n) \ {i})) = _ ∧
    ¬ Checks ((D n).T (labels n)) _ _ (((D n).T (labels n)).toList.map fun i => {i})
  rw [terminals]
  refine ⟨holes_card n,hc,encode_diamond (diamond n),k_of_orders (orders n),?_,?_,?_,?_⟩
  · intro i hi x y z t hp
    rw [data n i hi x y z t hp,← facial_value hc t,decode_encode]
  · intro l hl h₂ ht
    exact (checks_formula _ _ _ l).mp (passes_smaller l hl h₂ (by rwa [holes_card]))
  · simpa only [holes_card] using deficit n
  · have hh := (terminal n).prescribed (diamond n) (orders n) (data n)
    rw [white] at hh
    exact fails hh

theorem theorem_eight (t : ℕ) (ht : 3 ≤ t) :
    Witness (surface (t-3)) (graph (t-3)) t := by
  have hh := wheel_witness (t-3)
  rwa [Nat.sub_add_cancel ht] at hh

end Paper
end PW
