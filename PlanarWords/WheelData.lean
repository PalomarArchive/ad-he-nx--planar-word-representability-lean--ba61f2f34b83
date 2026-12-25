module
public import PlanarWords.WheelFaces

/-! The two possible totals for triangular faces. -/
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset Vertex
variable {n : ℕ}

def index : Pt n → ℕ
  | H => 0
  | V i => i.val + 1
  | A i => n + 4 + i.val
  | B i => 2 * (n + 4) + i.val

theorem injective (n : ℕ) : Function.Injective (@index n) := by
  intro x y h
  cases x <;> cases y <;> simp only [index] at h <;>
    simp [Fin.ext_iff] <;> omega

theorem increasing {x y : Pt n} (h : col x ≠ col y) : index x < index y ↔ col x < col y := by
  cases x <;> cases y <;> simp [col] at h <;> simp [col,index] <;> omega

def signs (n : ℕ) := turn (desc (@col n))
theorem diamond (n : ℕ) : Diamond (graph n) univ (signs n) := by
  intro x y a b p q _
  simp [signs,turn,desc,same_color p q]
theorem orders (n : ℕ) : LocalOrders (graph n) univ (signs n) := by
  intro C hC _ _
  refine ⟨index,injective n,?_⟩
  intro x y z h
  have t := h.up hC
  simp only [signs,turn,desc,increasing (colorful t),increasing (colorful t.rot),
    increasing (colorful t.rot.rot)]

def values : Vector := fun i => if i % 4 = 1 then 1 else 2
@[simp] theorem value_P (i : I n) : values (P i) = 2 := by unfold values P; split <;> omega
@[simp] theorem value_M (i : I n) : values (M i) = 1 := by unfold values M; split <;> omega
@[simp] theorem value_Q (i : I n) : values (Q i) = 2 := by unfold values Q; split <;> omega

theorem data (n : ℕ) : TriangleData (surface n) (graph n) univ (signs n) values := by
  intro j hj x y z _ h
  have hj' : j ∈ (surface n).W (graph n) univ := mem_W.mpr ⟨hj,h.length_eq⟩
  rw [white] at hj'
  rw [signs,← wt_triangle,← wt_perm h]
  rcases cases_labels hj' with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [value_P,wt_perm (rim_P i),wt_triangle]; rfl
  · rw [value_M,wt_perm (rim_M i),wt_triangle]; rfl
  · rw [value_Q,wt_perm (rim_Q i),wt_triangle]; rfl

abbrev D (n : ℕ) := (plane n).net
theorem terminals (n : ℕ) : (D n).T (labels n) = holes n := by
  change (surface n).faces \ labels n = holes n
  simpa only [white] using black n

theorem edges (n : ℕ) : (D n).m = 7 * ((n:ℤ)+3) - 1 := by
  change ((reps (graph n) univ).card : ℤ) = _
  have := edge_count n
  omega

theorem total (n : ℕ) : (D n).K (labels n) values = 2 * ((holes n).card : ℤ) - 1 := by
  rw [Net.K,edges,mass,labels_sum,holes_card]
  simp [I]; omega

variable {a : Vector}
theorem possibilities (h : (D n).Prescribed (labels n) a) :
    (D n).K (labels n) a = 2 * ((holes n).card : ℤ) - 1 ∨
    (D n).K (labels n) a = 3 * ((holes n).card : ℤ) - 1 := by
  have op : ∀ x y, Edge (graph n) univ x y →
      side x y ∈ labels n → side y x ∈ labels n → a (side x y) + a (side y x) = 3 := by
    refine on_edges (R := fun x y => side x y ∈ labels n → side y x ∈ labels n →
      a (side x y) + a (side y x) = 3) ?_ ?_
    · intro x y hh l r; rw [add_comm]; exact hh r l
    · exact h.opposite
  have ha (i : I n) : a (P i) + a (M i) = 3 :=
    op H (A i) (by simp [link]) (by simp [side,labels]) (by simp [side,labels])
  have hb (i : I n) : a (M (nx i)) + a (P i) = 3 :=
    op H (B i) (by simp [link]) (by simp [side,labels]) (by simp [side,labels])
  have hq (i : I n) : a (Q i) + a (M i) = 3 := by
    have hh := op (A i) (B (pv i)) (by simp [link])
      (by simp [side,(pv_ne i).symm,labels]) (by simp [side,(pv_ne i).symm,labels])
    simpa [side,(pv_ne i).symm] using hh
  have hp (i : I n) : a (P i) = a (P (0 : I n)) := by
    refine cycle_induction (R := fun j => a (P j) = a (P (0 : I n))) rfl ?_ i
    intro j _ hj
    have := ha (nx j); have := hb j; omega
  have hi (i : I n) : a (P i) + a (M i) + a (Q i) = 3 + a (P (0 : I n)) := by
    have := ha i; have := hp i; have := hq i; omega
  rw [Net.K,edges,mass,labels_sum,holes_card]
  rcases h.range (P (0 : I n)) (by simp [labels]) with hx|hx <;>
    simp [hi,hx,I] <;> omega
end PW.Wheel

