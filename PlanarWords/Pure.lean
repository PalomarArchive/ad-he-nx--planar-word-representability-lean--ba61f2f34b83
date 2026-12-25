module
public import PlanarWords.Faces
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Triangle-only cuts, with each incidence counted separately.
A crossing edge contributes at least one unit on either side of the
tripled inequality. Internal contributions cancel by (D). -/
@[expose] public section
namespace PW
open Finset
variable {β : Type} {W S : Faces} {a x : Vector}

namespace Net
variable (D : Net β)
def degree (i : ℕ) := loadAt D.E D.L i + loadAt D.E D.R i
def boundary (S : Faces) (e : β) :=
  touched (D.L e) (D.R e) S + touched (D.L e) (D.R e) (D.F \ S) - 1

theorem size_sum (S : Faces) : D.size S = ∑ e ∈ D.E, D.boundary S e := by
  simp [size,g,hits,m,boundary,sum_add_distrib,sum_sub_distrib]

structure Prescribed (W : Faces) (a : Vector) : Prop where
  subset : W ⊆ D.F
  deg : ∀ i ∈ W, D.degree i = 3
  range : ∀ i ∈ W, a i = 1 ∨ a i = 2
  opposite : ∀ e ∈ D.E, D.L e ∈ W → D.R e ∈ W → a (D.L e) + a (D.R e) = 3

def charge (a : Vector) (S : Faces) (e : β) :=
  (if D.L e ∈ S then a (D.L e) else 0) + (if D.R e ∈ S then a (D.R e) else 0)

private theorem sideSum (E : Finset β) (L : β → ℕ) (S : Faces) (a : Vector) :
    (∑ e ∈ E, if L e ∈ S then a (L e) else 0) = ∑ i ∈ S, loadAt E L i * a i := by
  simp only [loadAt,sum_mul]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro e _
  simp [mark,ite_mul,sum_ite_eq']

theorem charge_sum (h : D.Prescribed W a) (hs : S ⊆ W) :
    ∑ e ∈ D.E, D.charge a S e = 3 * mass a S := by
  unfold charge
  rw [sum_add_distrib,sideSum,sideSum,← sum_add_distrib,mass,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← add_mul,← degree,h.deg i (hs hi)]

private theorem edgeBounds (h : D.Prescribed W a) (hs : S ⊆ W) (e : β) (he : e ∈ D.E) :
    D.boundary S e ≤ 3 * touched (D.L e) (D.R e) S - D.charge a S e ∧
    D.boundary S e ≤ D.charge a S e + 3 * touched (D.L e) (D.R e) (D.F \ S) - 3 := by
  have l := D.left e he
  have r := D.right e he
  by_cases hl : D.L e ∈ S
  · have := h.range _ (hs hl)
    by_cases hr : D.R e ∈ S
    · have hh := h.opposite e he (hs hl) (hs hr)
      simp [boundary,touched,charge,l,r,hl,hr]; omega
    · simp [boundary,touched,charge,l,r,hl,hr]; omega
  · by_cases hr : D.R e ∈ S
    · have := h.range _ (hs hr)
      simp [boundary,touched,charge,l,r,hl,hr]; omega
    · simp [boundary,touched,charge,l,r,hl,hr]

theorem pure (h : D.Prescribed W a) (hs : S ⊆ W) :
    D.size S ≤ 3 * (D.g S - mass a S) ∧
    D.size S ≤ 3 * (D.g (D.F \ S) - (D.m - mass a S)) := by
  have hl := sum_le_sum (s := D.E) (fun e he => (D.edgeBounds h hs e he).1)
  have hr := sum_le_sum (s := D.E) (fun e he => (D.edgeBounds h hs e he).2)
  rw [sum_sub_distrib,← mul_sum, D.charge_sum h hs] at hl
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,D.charge_sum h hs,sum_const,nsmul_eq_mul] at hr
  rw [D.size_sum]
  unfold g hits m
  omega

theorem zeroTotal (h : D.Prescribed W a) (he : D.T W = ∅) : D.K W a = 0 := by
  have hh : W = D.F := by
    have := h.subset
    unfold T at he
    exact subset_antisymm this (sdiff_eq_empty_iff_subset.mp he)
  subst W
  have hg : D.g D.F = D.m := by
    have hu : ∀ e ∈ D.E, touched (D.L e) (D.R e) D.F = 1 :=
      fun e he => by simp [touched,D.left e he]
    unfold g hits; rw [sum_congr rfl hu]; simp [m]
  have hz : D.g (D.F \ D.F) = 0 := by simp [g,hits,touched]
  have b := D.pure h (Subset.refl _)
  unfold size at b
  rw [hg,hz] at b
  unfold K; omega

/-- A nonnegative count that is either at least two or controls
the cut length by three times the count. -/
def Enough (d c : ℤ) := 0 ≤ c ∧ (2 ≤ c ∨ d ≤ 3*c)

theorem nonnegSize (S : Faces) : 0 ≤ D.size S := by
  rw [D.size_sum]
  apply sum_nonneg
  intro e he
  have := D.left e he
  simp only [boundary,touched,mem_sdiff]
  split_ifs <;> grind

theorem allCuts (h : D.Prescribed W a) (ht : mass x D.F = D.m)
    (ha : ∀ i ∈ W, x i = a i)
    (hm : ∀ S ⊆ D.F, D.Mixed W S → mass x S ≤ D.g S - 2)
    (hs : S ⊆ D.F) : Enough (D.size S) (D.g S - mass x S) := by
  have hn := D.nonnegSize S
  by_cases hm' : D.Mixed W S
  · have := hm S hs hm'
    exact ⟨by omega,.inl (by omega)⟩
  have hp : S ⊆ W ∨ D.F \ S ⊆ W := by
    unfold Mixed T at hm'
    by_cases h' : S ∩ (D.F \ W) = ∅
    · left
      intro i hi
      by_contra hb
      have hh : i ∈ S ∩ (D.F \ W) := mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hs hi,hb⟩⟩
      simp [h'] at hh
    · have eq : S ∩ (D.F \ W) = D.F \ W := by tauto
      right
      intro i hi
      have := Finset.ext_iff.mp eq i
      fsets
  rcases hp with hl|hr
  · have hh := (D.pure h hl).1
    rw [mass_eq (show ∀ i ∈ S, x i = a i from fun i hi => ha i (hl hi))]
    exact ⟨by omega,.inr hh⟩
  · have hh := (D.pure h hr).2
    have he : D.F \ (D.F \ S) = S := by fsets
    have hd : D.size (D.F \ S) = D.size S := by
      unfold size; rw [he]; omega
    rw [hd,he] at hh
    have hc : mass x (D.F \ S) + mass x S = mass x D.F := sum_sdiff hs
    rw [ht, mass_eq (show ∀ i ∈ D.F \ S, x i = a i from fun i hi => ha i (hr hi))] at hc
    exact ⟨by omega,.inr (by omega)⟩

theorem tails_of_test (h : D.Prescribed W a) (ht : D.Test W a) :
    ∃ t, D.tails t ∧ (∀ i ∈ W, loadAt D.E t i = a i) ∧
      ∀ S ⊆ D.F, Enough (D.size S) (D.g S - mass (loadAt D.E t) S) := by
  obtain ⟨x,hx,ha,hm⟩ := D.vector_of_test h.subset (D.zeroTotal h) ht
  have hall := fun S hs => D.allCuts h hx ha hm (S := S) hs
  obtain ⟨t,he,ht⟩ := hakimi D.left D.right hx (fun S hs => sub_nonneg.mp (hall S hs).1)
  refine ⟨t,he,?_,?_⟩
  · intro i hi
    have hh := ht {i} (singleton_subset_iff.mpr (h.subset hi))
    simp [mass,ha i hi] at hh
    exact hh.symm
  · intro S hs
    rw [← ht S hs]; exact hall _ hs
end Net
end PW

