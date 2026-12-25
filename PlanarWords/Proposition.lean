module
public import PlanarWords.Demands
/-! Equations (2) and (3), with the endpoint cases of the partition
test removed. No empty or one-block partition needs to be tested. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {T : Faces} {K : ℤ} {f : Faces → ℤ}

/-- Equation (2), including both inequalities. -/
def Inequalities (T : Faces) (K : ℤ) (f : Faces → ℤ) :=
  ∀ l, Parts T l → 2 ≤ l.length →
    K ≤ (l.map f).sum ∧ ((l.length : ℤ) - 1) * K ≤ (l.map fun X => f (T \ X)).sum

theorem Inequalities.vacuous (ht : T.card < 2) : Inequalities T K f := by
  intro l hl h₂; have := hl.count; omega

theorem inequalities_iff (h₀ : f ∅ = 0) (h₁ : f T = K) :
    PartitionTest T K f ↔ Inequalities T K f := by
  rw [test_lists]
  constructor
  · intro h l hl _; exact (checks_formula _ _ _ _).mp (h l hl)
  intro h l hl
  rw [checks_formula]
  by_cases hn : 2 ≤ l.length
  · exact h l hl hn
  cases hl with
  | nil => simp [← h₁,h₀]
  | @cons S B l hb _ h' =>
    cases h' with
    | nil => simp at h₁; simp [h₁,h₀]
    | cons => simp at hn

namespace Net
variable {β : Type} (D : Net β) {W : Faces} {a : Vector}

/-- Equation (3) and its total and prescribed coordinates. -/
def DegreeConditions (W : Faces) (a x : Vector) :=
  mass x D.F = D.m ∧ (∀ i ∈ W, x i = a i) ∧
  ∀ S, Shore D.F S →
    D.m - D.g (D.F \ S) + need D.F W S ≤ mass x S ∧ mass x S ≤ D.g S - need D.F W S

def RealConditions (W : Faces) (a : Vector) (x : RealVector) :=
  total x D.F = D.m ∧ (∀ i ∈ W, x i = a i) ∧
  ∀ S, Shore D.F S →
    (D.m : ℝ) - D.g (D.F \ S) + need D.F W S ≤ total x S ∧
      total x S ≤ (D.g S : ℝ) - need D.F W S

def partTest (W : Faces) (a : Vector) :=
  Inequalities (D.T W) (D.K W a) (D.bound W a)

theorem partTest_iff (h : D.Prescribed W a) : D.partTest W a ↔ D.Test W a := by
  apply (inequalities_iff (by simp [bound]) _).symm
  by_cases he : D.T W = ∅
  · simp [he,bound,D.zeroTotal h he]
  · simp [he,bound]

theorem Mixed.shore {D : Net β} {S : Faces} (hm : D.Mixed W S) (hs : S ⊆ D.F) :
    Shore D.F S := by
  refine ⟨hs,?_,?_⟩
  · intro he; simp [he,Mixed] at hm
  · intro he
    apply hm.2
    rw [he]; unfold T; fsets

theorem real_of_degree {x : Vector} (h : D.DegreeConditions W a x) :
    D.RealConditions W a (fun i => (x i : ℝ)) := by
  refine ⟨?_,fun i hi => by dsimp; rw [h.2.1 i hi],?_⟩
  · rw [total_fixed (a := x) (fun _ _ => rfl),h.1]
  · intro S hs
    rw [total_fixed (a := x) (fun _ _ => rfl)]
    exact_mod_cast h.2.2 _ hs
end Net

namespace Terminal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {a : Vector} (h : Terminal P G U)

theorem degree_of_test (ha : h.plane.net.Prescribed (P.W G U) a)
    (ht : h.plane.net.Test (P.W G U) a) :
    ∃ x, h.plane.net.DegreeConditions (P.W G U) a x := by
  obtain ⟨t,hh,hx,hc⟩ := h.plane.net.tails_of_test ha ht
  have hm := h.plane.net.load_total hh
  refine ⟨_,hm,hx,?_⟩
  intro S hs
  have hi := (h.enough_net hs _).mp (hc S hs.1)
  have ho := (h.enough_net hs.compl _).mp (hc _ hs.compl.1)
  change need h.plane.net.F (P.W G U) (h.plane.net.F \ S) ≤ _ at ho
  rw [need_compl hs.1] at ho
  have he : mass (loadAt h.plane.net.E t) (h.plane.net.F \ S) +
      mass (loadAt h.plane.net.E t) S = mass (loadAt h.plane.net.E t) h.plane.net.F :=
    sum_sdiff hs.1
  change need h.plane.net.F (P.W G U) S ≤
    h.plane.net.g (h.plane.net.F \ S) - mass (loadAt h.plane.net.E t) (h.plane.net.F \ S) at ho
  change need h.plane.net.F (P.W G U) S ≤ _ at hi
  omega

theorem test_of_conditions {x : RealVector}
    (hx : h.plane.net.RealConditions (P.W G U) a x) :
    h.plane.net.Test (P.W G U) a := by
  apply h.plane.net.test_of_real (fun _ hi => (mem_W.mp hi).1) hx.1 hx.2.1
  intro S hs hm
  have hh := (hx.2.2 S (hm.shore hs)).2
  have he : need h.plane.net.F (P.W G U) S = 2 := h.mixed_need (hm.shore hs) hm
  rw [he] at hh
  norm_num at hh
  exact hh

theorem proposition_six (ha : h.plane.net.Prescribed (P.W G U) a) :
    (∃ x, h.plane.net.DegreeConditions (P.W G U) a x) ↔
      h.plane.net.partTest (P.W G U) a := by
  rw [Net.partTest_iff _ ha]
  exact ⟨fun ⟨_,hx⟩ => h.test_of_conditions (h.plane.net.real_of_degree hx),h.degree_of_test ha⟩

theorem real_to_integral (ha : h.plane.net.Prescribed (P.W G U) a)
    {x : RealVector} (hx : h.plane.net.RealConditions (P.W G U) a x) :
    ∃ y, h.plane.net.DegreeConditions (P.W G U) a y :=
  h.degree_of_test ha (h.test_of_conditions hx)
end Terminal
end PW

