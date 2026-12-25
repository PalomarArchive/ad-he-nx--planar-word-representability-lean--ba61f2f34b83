module
public import PlanarWords.Loads
public import PlanarWords.Proposition

/-!
# Section 4. Shared real capacities

A variable p(e) gives the capacity from L(e) to R(e), so the opposite
capacity is 1 − p(e). For each pair we use two independent arc variables
f and g. A positive signed flow reduces the outdegree at its source if
we flip its used capacity. This identifies flows with two-unit transfers.
-/
@[expose] public section
noncomputable section
namespace PW.Net
open Finset
variable {β : Type} (D : Net β) {W : Faces} {a : Vector} {s t : ℕ} {p q : β → ℝ}

def Capacity (p : β → ℝ) := ∀ e ∈ D.E, 0 ≤ p e ∧ p e ≤ 1

def out (p : β → ℝ) : RealVector :=
  fun i => ∑ e ∈ D.E,
    ((mark i {D.L e} : ℝ) * p e + (mark i {D.R e} : ℝ) * (1 - p e))

def Flow (p : β → ℝ) (s t : ℕ) :=
  ∃ f g : β → ℝ, (∀ e ∈ D.E, 0 ≤ f e ∧ f e ≤ p e ∧ 0 ≤ g e ∧ g e ≤ 1 - p e) ∧
    ∀ i ∈ D.F, (∑ e ∈ D.E, (D.slope i e : ℝ) * (f e - g e)) = (move (some (s,t)) i : ℝ)

def RootLP (W : Faces) (a : Vector) (r : ℕ) :=
  ∃ p, D.Capacity p ∧ (∀ i ∈ W, D.out p i = a i) ∧
    ∀ v ∈ D.T W, v ≠ r → D.Flow p r v ∧ D.Flow p v r

theorem out_sum (p : β → ℝ) (S : Faces) :
    total (D.out p) S =
      ∑ e ∈ D.E, ((mark (D.L e) S : ℝ) * p e + (mark (D.R e) S : ℝ) * (1 - p e)) := by
  unfold total out
  rw [sum_comm]
  apply sum_congr rfl; intro e _
  rw [sum_add_distrib,← sum_mul,← sum_mul,← Int.cast_sum,← Int.cast_sum,mark_sum,mark_sum]

theorem out_total (p : β → ℝ) : total (D.out p) D.F = D.m := by
  rw [D.out_sum]
  have h (e : β) (he : e ∈ D.E) :
      (mark (D.L e) D.F : ℝ) * p e + (mark (D.R e) D.F : ℝ) * (1 - p e) = 1 := by
    simp [mark,D.left e he,D.right e he]
  rw [sum_congr rfl h]; simp [m]

theorem out_bound (h : D.Capacity p) (S : Faces) : total (D.out p) S ≤ (D.g S : ℝ) := by
  rw [D.out_sum,g,hits,Int.cast_sum]
  apply sum_le_sum; intro e he
  have hh := h e he
  by_cases hl : D.L e ∈ S <;> by_cases hr : D.R e ∈ S <;>
    simp [mark,touched,hl,hr] <;> linarith

theorem diff_out (p q : β → ℝ) (i : ℕ) : D.out p i - D.out q i =
    ∑ e ∈ D.E, (D.slope i e : ℝ) * (p e - q e) := by
  rw [out,out,← sum_sub_distrib]
  apply sum_congr rfl; intro e _
  rw [slope,Int.cast_sub]; ring

theorem transfer_iff_flow (hp : D.Capacity p) :
    D.Flow p s t ↔ ∃ q, D.Capacity q ∧
      ∀ i ∈ D.F, D.out p i - D.out q i = (move (some (s,t)) i : ℝ) := by
  constructor
  · rintro ⟨f,g,hb,he⟩
    refine ⟨fun e => p e - (f e - g e),?_,?_⟩
    · intro e h; have := hb e h; dsimp; constructor <;> linarith
    · intro i hi; simpa only [diff_out,sub_sub_cancel] using
        (show (∑ e ∈ D.E, (D.slope i e : ℝ) * (f e - g e)) = _ from he i hi)
  · rintro ⟨q,hq,hh⟩
    refine ⟨fun e => max 0 (p e - q e),fun e => max 0 (q e - p e),?_,?_⟩
    · intro e he
      have := hp e he; have := hq e he
      dsimp
      simp only [le_max_iff,max_le_iff]
      constructor
      · exact Or.inl le_rfl
      refine ⟨⟨by linarith, by linarith⟩,Or.inl le_rfl,by constructor <;> linarith⟩
    · intro i hi
      rw [← hh i hi,D.diff_out]
      apply sum_congr rfl; intro e _
      congr 1; simp only [max_def]; split_ifs <;> linarith

def fromTail (u : β → ℕ) : β → ℝ := fun e => if u e = D.L e then 1 else 0
theorem binary_capacity (u : β → ℕ) : D.Capacity (D.fromTail u) := by
  intro e _; unfold fromTail; split <;> simp

theorem fromTail_out {u : β → ℕ} (h : D.tails u) (i : ℕ) :
    D.out (D.fromTail u) i = (loadAt D.E u i : ℝ) := by
  rw [out,loadAt,Int.cast_sum]
  apply sum_congr rfl; intro e he
  by_cases hs : u e = D.L e
  · simp [fromTail,hs]
  · have hh := (h e he).resolve_left hs
    simp only [fromTail,ite_eq_right hs]; simp [hh]
end PW.Net
