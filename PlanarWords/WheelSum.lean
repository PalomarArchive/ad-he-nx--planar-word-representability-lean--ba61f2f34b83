module
public import PlanarWords.Wheel
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset Vertex
variable {n : ℕ}


def picked (n : ℕ) : Finset (Pt n × Pt n) :=
    univ.image (fun i => (H,A i)) ∪
    univ.image (fun i => (H,B i)) ∪
    univ.image (fun i => (A i,B i)) ∪
    univ.image (fun i => (A i,B (pv i))) ∪
    univ.image (fun i => (V i,A i)) ∪
    univ.image (fun i => (V i,B (pv i))) ∪
    (univ.erase (last n)).image (fun i => (V i,V (nx i)))

theorem linear_step (i j : I n) :
    i ≠ last n ∧ nx i = j ↔ i.val+1 = j.val := by
  constructor
  · rintro ⟨h,rfl⟩; exact (nx_val h).symm
  · intro h
    have hh : i ≠ last n := by intro e; rw [e] at h; simp [last] at h; omega
    exact ⟨hh, Fin.ext ((nx_val hh).trans h)⟩

theorem picked_iff (x y : Pt n) :
    ((x,y) ∈ picked n ∨ (y,x) ∈ picked n) ↔ link x y := by
  have pe (i j : I n) : pv i = j ↔ i = nx j := by rw [eq_comm (a:=i),nx_eq,eq_comm]
  cases x <;> cases y <;> simp [picked,link,linear_step,pe] <;> exact eq_comm

theorem unique_pick (x y : Pt n) (h : (x,y) ∈ picked n) : (y,x) ∉ picked n := by
  cases x <;> cases y <;> simp [picked,linear_step] at *; omega

theorem sum_picked (c : Pt n → Pt n → ℤ) (hc : ∀ a b, c a b = c b a) :
    ∑ e ∈ reps (graph n) univ, c e.1 e.2 = ∑ e ∈ picked n, c e.1 e.2 := by
  have hh := pairDarts (graph n) univ (fun e => if e ∈ picked n then c e.1 e.2 else 0)
  have he : ((darts (graph n) univ).filter fun e => e ∈ picked n) = picked n := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_darts,edge,← picked_iff]
    tauto
  rw [← sum_filter,he] at hh
  rw [hh]
  apply sum_congr rfl
  rintro ⟨x,y⟩ h
  rcases (picked_iff x y).mpr ((edge x y).mp (mem_reps.mp h).1) with h|h
  · simp [h,unique_pick x y h]
  · simp [h,unique_pick y x h,hc x y]

set_option maxHeartbeats 800000 in
theorem picked_formula (c : Pt n → Pt n → ℤ) :
    (∑ e ∈ picked n, c e.1 e.2) =
    ∑ i, (c H (A i) + c H (B i) + c (A i) (B i) + c (A i) (B (pv i)) +
      c (V i) (A i) + c (V i) (B (pv i)) +
      if i ≠ last n then c (V i) (V (nx i)) else 0) := by
  have he : (univ.erase (last n)) = univ.filter (fun i => i ≠ last n) := by ext; simp
  unfold picked
  rw [sum_union,sum_union,sum_union,sum_union,sum_union,sum_union]
  · rw [sum_image,sum_image,sum_image,sum_image,sum_image,sum_image,sum_image]
    · simp only [he,sum_filter,sum_add_distrib]
    all_goals intro i _ j _ h; simp at h; grind
  all_goals simp [Finset.disjoint_left]

theorem formula (c : Pt n → Pt n → ℤ) (hc : ∀ a b, c a b = c b a) :
    (∑ e ∈ reps (graph n) univ, c e.1 e.2) =
    ∑ i, (c H (A i) + c H (B i) + c (A i) (B i) + c (A i) (B (pv i)) +
      c (V i) (A i) + c (V i) (B (pv i)) +
      if i ≠ last n then c (V i) (V (nx i)) else 0) :=
  (sum_picked c hc).trans (picked_formula c)

theorem edge_count (n : ℕ) : (reps (graph n) univ).card + 1 = 7*(n+3) := by
  have h := formula (n:=n) (fun _ _ => 1) (fun _ _ => rfl)
  have he : ∑ i : I n, (if i ≠ last n then (1:ℤ) else 0) = (n:ℤ)+2 := by
    rw [← sum_filter,show (univ.filter fun i => i ≠ last n) = univ.erase (last n) by ext; simp]
    simp [card_erase_of_mem,I]
  rw [sum_add_distrib,he] at h
  simp [I] at h; omega

end PW.Wheel
