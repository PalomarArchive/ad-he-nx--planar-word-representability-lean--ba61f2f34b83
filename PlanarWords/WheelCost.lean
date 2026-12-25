module
public import PlanarWords.WheelBoundary

/-! Bounding the contribution of the disk edges. A selected Q can
pay for its M only if both adjoining terminals are selected. Otherwise
the M cancels a possible unit at the exposed end. -/
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset Vertex
variable {n : ℕ}

def entry (Y : Finset (I n)) (m : I n → ℤ) (i : I n) :=
  if i ∈ Y ∧ pv i ∉ Y then m i else 0
def exitCost (Y : Finset (I n)) (m : I n → ℤ) (i : I n) :=
  if i ∉ Y ∧ pv i ∈ Y then m i else 0

def disk (Y : Finset (I n)) (p m q : I n → ℤ) (i : I n) :=
  p i * m i + m (nx i) * p i + p i * bit Y i + q i * m i +
  q i * bit Y i + bit Y (pv i) * q i - (2 * p i + m i + 2 * q i)

theorem disk_le (Y : Finset (I n)) (p m q : I n → ℤ)
    (hp : ∀ i, p i = 0 ∨ p i = 1) (hm : ∀ i, m i = 0 ∨ m i = 1)
    (hq : ∀ i, q i = 0 ∨ q i = 1) :
    ∑ i, disk Y p m q i ≤ ((inside Y).card : ℤ) := by
  have hh (i : I n) : disk Y p m q i ≤
      bit (inside Y) i + exitCost Y m (nx i) - exitCost Y m i := by
    have h₁ : p i * m i + m (nx i) * p i + p i * bit Y i - 2 * p i ≤
        bit (inside Y) i + entry Y m i + exitCost Y m (nx i) := by
      have := hm i; have := hm (nx i)
      simp only [bit,inside,mem_filter,entry,exitCost,pv_nx]
      rcases hp i with h|h <;> simp only [h,zero_mul,mul_zero,one_mul,mul_one] <;> grind
    have h₂ : q i * m i + q i * bit Y i + bit Y (pv i) * q i - 2 * q i - m i ≤
        -entry Y m i - exitCost Y m i := by
      have := hm i
      simp only [bit,entry,exitCost]
      rcases hq i with h|h <;> simp only [h,zero_mul,mul_zero,one_mul,mul_one] <;> grind
    unfold disk
    omega
  have h := sum_le_sum (s := univ) (fun i _ => hh i)
  rwa [sum_sub_distrib,sum_add_distrib,bit_sum,sum_nx (exitCost Y m),add_sub_cancel_right] at h

theorem cost_le (Y : Finset (I n)) (hy : Y.Nonempty) (hproper : Y ≠ univ) (p m q : I n → ℤ)
    (hp : ∀ i, p i = 0 ∨ p i = 1) (hm : ∀ i, m i = 0 ∨ m i = 1)
    (hq : ∀ i, q i = 0 ∨ q i = 1) :
    ∑ i, (disk Y p m q i + star Y i) ≤
      2 * (Y.card : ℤ) - 2 - (if 2 ≤ Y.card then 1 else 0) := by
  rw [sum_add_distrib]
  have := disk_le Y p m q hp hm hq
  have := interior_le Y hy hproper
  have := star_le Y hy
  have := card_pos.mpr hy
  split <;> omega
end PW.Wheel

