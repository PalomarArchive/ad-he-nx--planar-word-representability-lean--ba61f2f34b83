module
public import PlanarWords.MapSphere
/-!
# The Euler bound for arbitrary cyclic orders

The edges left by a spanning forest connect the dual, so the number
of faces never exceeds the spherical count.
-/
@[expose] public section
noncomputable section
namespace PW.CyclicMap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (r : CyclicMap G)

theorem euler_bound :
    Fintype.card V + r.orbits.card ≤ (reps G univ).card + (components G).card + (active G).card := by
  let E := reps G univ
  let L : V × V → ℕ := fun e => r.surface.left e.1 e.2
  let R : V × V → ℕ := fun e => r.surface.left e.2 e.1
  have inc {x y : V} (h : Edge G univ x y) : r.surface.left x y ∈ r.faces :=
    r.named (mem_darts.mpr h)
  obtain ⟨A,hA,hsize,hfree⟩ := spanning
    (fun e he => (mem_reps.mp he).1.src) (fun e he => (mem_reps.mp he).1.dst)
    (subset_univ _) (root_reach G)
  have hconn : Reaches r.faces {0} (E \ A) L R := by
    intro z hz h0 i hi
    have kill : ∀ e ∈ E, diff r.surface z e.1 e.2 = 0 :=
      forest_zero hA hfree (fun e => diff r.surface z e.1 e.2)
        (fun e he => sub_eq_zero.mpr (hz e he)) (r.rotation.orthogonal z)
    have heq : ∀ x y, Edge G univ x y → z (r.surface.left x y) = z (r.surface.left y x) :=
      on_edges (R := fun x y => z (r.surface.left x y) = z (r.surface.left y x))
        (fun _ _ h => h.symm) (fun e he => sub_eq_zero.mp (kill e he))
    exact (r.face_zero heq i hi).trans (h0 0 (by simp))
  obtain ⟨B,hB,hb,_⟩ := spanning
    (fun e he => inc (mem_reps.mp (mem_sdiff.mp he).1).1)
    (fun e he => inc (mem_reps.mp (mem_sdiff.mp he).1).1.flip)
    (singleton_subset_iff.mpr r.main) hconn
  have hh := card_le_card hB
  have ha := card_le_card hA
  rw [card_sdiff_of_subset hA] at hh
  rw [card_singleton] at hb
  rw [roots_size,card_univ] at hsize
  have := r.faces_size
  omega
end PW.CyclicMap
