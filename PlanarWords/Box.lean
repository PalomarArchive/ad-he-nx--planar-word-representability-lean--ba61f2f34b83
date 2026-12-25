module
public import PlanarWords.Real

/-!
# Bounded integer feasibility by row corrections

This uses a promise specific to the eventual application. A yes instance
has an exact integer point. Any point in the box meeting every row within
the stated tolerance certifies yes. A single violated row yields a step of
strictly decreasing squared distance to *every* exact point.

The procedures in this module use a list of rows, a finite sum, integer
arithmetic and comparison. There is no LP or max-flow oracle.
-/
@[expose] public section
namespace PW
open Finset

structure BoxSystem (ρ κ : Type) where
  rows : List ρ
  cols : Finset κ
  width : ℕ
  A : ρ → κ → ℤ
  rhs : ρ → ℤ
  unit : ∀ i ∈ rows, ∀ j ∈ cols, -1 ≤ A i j ∧ A i j ≤ 1

namespace BoxSystem
variable {ρ κ : Type} (B : BoxSystem ρ κ)
abbrev Point (κ : Type) := κ → ℤ

def dot (a x : Point κ) : ℤ := ∑ j ∈ B.cols, a j * x j
def inBox (x : Point κ) := ∀ j ∈ B.cols, 0 ≤ x j ∧ x j ≤ B.width
def exactPoint (x : Point κ) := B.inBox x ∧ ∀ i ∈ B.rows, B.dot (B.A i) x = B.rhs i
def near (x : Point κ) := B.inBox x ∧ ∀ i ∈ B.rows,
    B.rhs i - B.cols.card ≤ B.dot (B.A i) x ∧ B.dot (B.A i) x ≤ B.rhs i + B.cols.card

def scan (x : Point κ) : List ρ → Option (Point κ)
  | [] => none
  | i::l =>
    let v := B.dot (B.A i) x
    if B.rhs i + B.cols.card < v then some (B.A i)
    else if v < B.rhs i - B.cols.card then some (fun j => - B.A i j)
    else scan x l

def clip (z : ℤ) : ℤ := min B.width (max 0 z)
def step (x d : Point κ) : Point κ := fun j => B.clip (x j - d j)
def run : ℕ → Point κ → Bool
  | 0, _ => false
  | k+1, x =>
    match B.scan x B.rows with
    | none => true
    | some d => run k (B.step x d)

def rounds : ℕ := B.cols.card * (B.width * B.width) + 1
def accepts := B.run B.rounds (fun _ => 0)

def energy (x y : Point κ) : ℤ := ∑ j ∈ B.cols, (x j - y j)^2

variable {x y d : Point κ} {l : List ρ}
theorem safe (x d : Point κ) : B.inBox (B.step x d) := by
  intro j _
  simp only [step,clip]; omega

theorem clear (h : B.scan x l = none) : ∀ i ∈ l,
    B.rhs i - B.cols.card ≤ B.dot (B.A i) x ∧ B.dot (B.A i) x ≤ B.rhs i + B.cols.card := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [scan] at h
    split_ifs at h
    exact List.forall_mem_cons.mpr ⟨by omega,ih h⟩

theorem violated (h : B.scan x l = some d) (hl : ∀ i ∈ l, i ∈ B.rows) (hy : B.exactPoint y) :
    (B.cols.card : ℤ) < B.dot d x - B.dot d y ∧
      ∀ j ∈ B.cols, -1 ≤ d j ∧ d j ≤ 1 := by
  induction l with
  | nil => simp [scan] at h
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    have hh := hy.2 i hi
    simp only [scan] at h
    split_ifs at h
    · cases h; exact ⟨by omega,B.unit i hi⟩
    · cases h
      constructor
      · have neg (w : Point κ) : B.dot (fun j => - B.A i j) w = -B.dot (B.A i) w := by
          simp [dot,neg_mul]
        rw [neg,neg]; omega
      · intro j hj
        have := B.unit i hi j hj; dsimp; omega
    · exact ih h hl

theorem clip_sq (z u : ℤ) (hu : 0 ≤ u ∧ u ≤ B.width) : (B.clip z-u)^2 ≤ (z-u)^2 := by
  unfold clip
  rcases le_total z 0 with hz|hz
  · rw [max_eq_left hz,min_eq_right (by omega)]
    nlinarith
  rw [max_eq_right hz]
  rcases le_total z (B.width : ℤ) with hw|hw
  · rw [min_eq_right hw]
  · rw [min_eq_left hw]
    have := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ z+B.width-2*u by omega)
    linarith

theorem progress (h : B.scan x B.rows = some d) (hy : B.exactPoint y) :
    B.energy (B.step x d) y < B.energy x y := by
  obtain ⟨hv,hd⟩ := B.violated h (fun _ hi => hi) hy
  have hh (j : κ) (hj : j ∈ B.cols) :
      (B.step x d j - y j)^2 ≤
        (x j - y j)^2 - 2 * (d j * x j - d j * y j) + 1 := by
    refine (B.clip_sq _ _ (hy.1 j hj)).trans ?_
    have hb := hd j hj
    have := mul_nonneg (show 0 ≤ 1-d j by omega) (show 0 ≤ 1+d j by omega)
    linarith
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  unfold energy
  unfold dot at hv
  omega

theorem sound {k : ℕ} (h : B.run k x = true) (hx : B.inBox x) : ∃ w, B.near w := by
  induction k generalizing x with
  | zero => simp [run] at h
  | succ k ih =>
    rw [run] at h
    split at h
    · exact ⟨x,hx,B.clear (by assumption)⟩
    · exact ih h (B.safe _ _)

theorem complete {k : ℕ} (hy : B.exactPoint y) (hk : B.energy x y < k) :
    B.run k x = true := by
  induction k generalizing x with
  | zero =>
    have : 0 ≤ B.energy x y := sum_nonneg (fun _ _ => sq_nonneg _)
    omega
  | succ k ih =>
    rw [run]
    split
    · rfl
    · rename_i d hd
      have := B.progress hd hy
      exact ih (by omega)

theorem start (hy : B.exactPoint y) : B.accepts = true := by
  apply B.complete hy
  have h : B.energy (fun _ => 0) y ≤ ∑ _j ∈ B.cols, (B.width : ℤ) * B.width := by
    apply sum_le_sum
    intro j hj
    have hh := hy.1 j hj
    rw [zero_sub,neg_sq,sq]
    exact mul_self_le_mul_self hh.1 hh.2
  rw [sum_const,nsmul_eq_mul] at h
  simp only [rounds,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  omega

/-- At most d·C²+1 scans, where d is the number of columns and C
is the integer box width. -/
theorem decides {P : Prop} (yes : P → ∃ y, B.exactPoint y)
    (cert : ∀ x, B.near x → P) : B.accepts = true ↔ P := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := B.sound h (by intro j _; simp)
    exact cert x hx
  · intro h
    obtain ⟨y,hy⟩ := yes h
    exact B.start hy
end BoxSystem
end PW

