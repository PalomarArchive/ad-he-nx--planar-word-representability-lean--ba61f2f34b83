module
public import PlanarWords.Pure
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A real solution forces both families of integer partition
inequalities. No rounding of approximate numerical solutions is used. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
abbrev RealVector := ℕ → ℝ
def total (x : RealVector) (S : Faces) := ∑ i ∈ S, x i
variable {E W X Y : Faces} {K c : ℤ} {a : Vector} {x : RealVector} {f : Faces → ℤ}

theorem total_union (x : RealVector) (h : Disjoint X Y) :
    total x (X ∪ Y) = total x X + total x Y := sum_union h

theorem total_fixed (h : ∀ i ∈ W, x i = (a i : ℝ)) : total x W = (mass a W : ℝ) := by
  unfold total mass
  rw [Int.cast_sum]
  exact sum_congr rfl h

theorem cost_real (h : Cost f E c) (hb : ∀ X ⊆ E, total x X ≤ (f X : ℝ)) :
    total x E ≤ (c : ℝ) := by
  induction h with
  | nil => simp [total]
  | @cons B S c hn hd _ ih =>
    rw [total_union x hd,Int.cast_add]
    exact add_le_add (hb _ subset_union_left) (ih fun X hx => hb X (hx.trans subset_union_right))

theorem test_real (ht : total x E = K) (hb : ∀ X ⊆ E, total x X ≤ (f X : ℝ)) :
    PartitionTest E K f := by
  constructor
  · intro c hc
    have hh := cost_real hc hb
    rw [ht] at hh
    exact_mod_cast hh
  · intro c hc
    have hh := cost_real (x := fun i => -x i) hc (by
      intro X hx
      have hh := hb (E \ X) sdiff_subset
      have he : total x (E \ X) + total x X = total x E := sum_sdiff hx
      rw [ht] at he
      rw [dual,Int.cast_sub]
      change (∑ i ∈ X, -x i) ≤ _
      rw [sum_neg_distrib]
      change -total x X ≤ _
      linarith)
    unfold total at hh ht
    rw [sum_neg_distrib,ht] at hh
    exact_mod_cast hh

theorem integer_of_real (h0 : f ∅ = 0) (h1 : f E = K) (hs : CrossSub E f)
    (ht : total x E = K) (hb : ∀ X ⊆ E, total x X ≤ (f X : ℝ)) :
    ∃ y, Feasible E K f y := by
  obtain ⟨hp,hq⟩ := test_real ht hb
  exact integral ⟨h0,h1,hp,hq,hs⟩

namespace Net
variable {β : Type} (D : Net β)
theorem test_of_real (hw : W ⊆ D.F) (ht : total x D.F = D.m)
    (ha : ∀ i ∈ W, x i = a i)
    (hm : ∀ S ⊆ D.F, D.Mixed W S → total x S ≤ (D.g S : ℝ) - 2) : D.Test W a := by
  have hd : Disjoint (D.T W) W := by unfold T; fsets
  have he : D.T W ∪ W = D.F := by unfold T; fsets
  have ht' : total x (D.T W) = (D.K W a : ℝ) := by
    have hh := total_union x hd
    rw [he,ht,total_fixed ha] at hh
    rw [K,Int.cast_sub]; linarith
  apply test_real ht'
  intro X hx
  by_cases hn : X = ∅
  · simp [hn,total,bound]
  by_cases hp : X = D.T W
  · rw [hp,ht']; simp [bound,← hp,hn]
  obtain ⟨L,hl,el⟩ := D.attain hn hp a
  have hh := hm (X ∪ L) (by rw [← he]; fsets) (by
    unfold Mixed
    rw [show (X ∪ L) ∩ D.T W = X by fsets]
    exact ⟨hn,hp⟩)
  rw [total_union x (by fsets : Disjoint X L),
    total_fixed (show ∀ i ∈ L, x i = a i from fun i hi => ha i (hl hi))] at hh
  rw [el,raw,Int.cast_sub,Int.cast_sub]
  norm_num; linarith

theorem lift_real (h : D.Prescribed W a) (ht : total x D.F = D.m)
    (ha : ∀ i ∈ W, x i = a i)
    (hm : ∀ S ⊆ D.F, D.Mixed W S → total x S ≤ (D.g S : ℝ) - 2) :
    ∃ t, D.tails t ∧ (∀ i ∈ W, loadAt D.E t i = a i) ∧
      ∀ S ⊆ D.F, Enough (D.size S) (D.g S - mass (loadAt D.E t) S) :=
  D.tails_of_test h (D.test_of_real h.subset ht ha hm)

end Net
end PW

