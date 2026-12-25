module
public import PlanarWords.Box

/-! Arithmetic operation count for the row-correction procedure.

Rows and vectors are tabulated. Each dot product uses two operations per
column. Allow six more operations per visited row for the two comparisons,
their thresholds and control. A projected vector step uses at most four
operations per column (including negation) plus constant control cost.
-/
@[expose] public section
namespace PW.BoxSystem
open Finset
variable {ρ κ : Type} (B : BoxSystem ρ κ)

def visited (x : Point κ) : List ρ → ℕ
  | [] => 0
  | i::l =>
    let v := B.dot (B.A i) x
    if B.rhs i + B.cols.card < v then 1
    else if v < B.rhs i - B.cols.card then 1
    else visited x l + 1

theorem visited_le (x : Point κ) (l : List ρ) : B.visited x l ≤ l.length := by
  induction l with
  | nil => simp [visited]
  | cons i l ih =>
    rw [visited,List.length_cons]
    split_ifs <;> omega

def work : ℕ → Point κ → ℕ
  | 0, _ => 0
  | k+1, x =>
    B.visited x B.rows * (2 * B.cols.card + 6) + 1 +
    match B.scan x B.rows with
    | none => 0
    | some d => 4 * B.cols.card + 1 + work k (B.step x d)

def tick (r d : ℕ) := r * (2*d+6) + 4*d + 2
def expense (r d c : ℕ) := (d * (c*c) + 1) * tick r d

theorem work_le (k : ℕ) (x : Point κ) :
    B.work k x ≤ k * tick B.rows.length B.cols.card := by
  induction k generalizing x with
  | zero => simp [work]
  | succ k ih =>
    rw [work,Nat.succ_mul k]
    have hv := Nat.mul_le_mul_right (2*B.cols.card+6) (B.visited_le x B.rows)
    split
    · unfold tick; omega
    · rename_i d _
      have h := ih (B.step x d)
      change B.visited x B.rows * (2 * B.cols.card + 6) + 1 +
        (4 * B.cols.card + 1 + B.work k (B.step x d)) ≤ _
      unfold tick at *; omega

def cost := B.work B.rounds (fun _ => 0)
theorem cost_le : B.cost ≤ expense B.rows.length B.cols.card B.width := B.work_le _ _

theorem monotone_expense {r d c R D C : ℕ} (hr : r ≤ R) (hd : d ≤ D) (hc : c ≤ C) :
    expense r d c ≤ expense R D C := by
  unfold expense tick
  exact Nat.mul_le_mul
    (Nat.add_le_add (Nat.mul_le_mul hd (Nat.mul_le_mul hc hc)) le_rfl)
    (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul hr (Nat.add_le_add (Nat.mul_le_mul_left 2 hd) le_rfl))
      (Nat.mul_le_mul_left 4 hd)) le_rfl)

theorem dot_bound {x : Point κ} (hx : B.inBox x) (i : ρ) (hi : i ∈ B.rows) :
    - ((B.cols.card : ℤ) * B.width) ≤ B.dot (B.A i) x ∧
      B.dot (B.A i) x ≤ (B.cols.card : ℤ) * B.width := by
  have hh (j : κ) (hj : j ∈ B.cols) :
      - (B.width : ℤ) ≤ B.A i j * x j ∧ B.A i j * x j ≤ B.width := by
    have := B.unit i hi j hj
    have := hx j hj
    rcases (show B.A i j = -1 ∨ B.A i j = 0 ∨ B.A i j = 1 by omega) with h|h|h <;>
      rw [h] <;> simp <;> omega
  have lo := sum_le_sum (s := B.cols) (fun j hj => (hh j hj).1)
  have up := sum_le_sum (s := B.cols) (fun j hj => (hh j hj).2)
  rw [sum_const,nsmul_eq_mul,mul_neg] at lo
  rw [sum_const,nsmul_eq_mul] at up
  exact ⟨lo,up⟩
end PW.BoxSystem

