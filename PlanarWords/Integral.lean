module
public import PlanarWords.Partition
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section
namespace PW
open Finset
variable {α : Type*} [DecidableEq α] {E S A B : Finset α}
  {f : Finset α → ℤ} {c d K t : ℤ} {p : α}

def project (p : α) (t : ℤ) (f : Finset α → ℤ) (X : Finset α) :=
  min (f X) (f (insert p X) - t)

theorem projectCross (h : CrossSub (insert p S) f) (hp : p ∉ S) (t : ℤ) :
    CrossSub S (project p t f) := by
  intro A B ha hb hi hu
  obtain ⟨z,hz,hza,hzb⟩ : ∃ z, z ∈ S ∧ z ∉ A ∧ z ∉ B := by
    by_contra! h
    apply hu
    ext x; fsets
  have h₀ := h A B (by fsets) (by fsets) hi (by fsets)
  have h₁ := h (insert p A) B (by fsets) (by fsets) (by fsets) (by intro he; have := Finset.ext_iff.mp he z; fsets)
  have h₂ := h A (insert p B) (by fsets) (by fsets) (by fsets) (by intro he; have := Finset.ext_iff.mp he z; fsets)
  have h₃ := h (insert p A) (insert p B) (by fsets) (by fsets) (by fsets) (by intro he; have := Finset.ext_iff.mp he z; fsets)
  rw [show insert p A ∩ B = A ∩ B by fsets,
      show insert p A ∪ B = insert p (A ∪ B) by fsets] at h₁
  rw [show A ∩ insert p B = A ∩ B by fsets,
      show A ∪ insert p B = insert p (A ∪ B) by fsets] at h₂
  rw [show insert p A ∩ insert p B = insert p (A ∩ B) by fsets,
      show insert p A ∪ insert p B = insert p (A ∪ B) by fsets] at h₃
  unfold project
  omega

-- When two augmented blocks fill the ground set, use the three-block
-- copartition, since the crossing inequality is unavailable.
private theorem mergeAt (h : Bounds E K f) (ha : A ⊆ E) (hb : B ⊆ E)
    (hi : A ∩ B = {p}) (ht : t ≤ f {p}) (hl : Lower (E \ {p}) (t-K) (dual E K f)) :
    f (A ∪ B) + t ≤ f A + f B := by
  have hp : p ∈ A ∧ p ∈ B := mem_inter.mp (hi.symm ▸ mem_singleton_self p)
  by_cases hu : A ∪ B = E
  · rw [hu,h.full]
    by_cases hA : A = E
    · have he : B = {p} := by rw [← hi]; fsets
      rw [hA,he,h.full]; omega
    by_cases hB : B = E
    · have he : A = {p} := by rw [← hi]; fsets
      rw [hB,he,h.full]; omega
    have q := Cost.one (show (E \ A).Nonempty by fsets) (dual E K f)
    have q' := Cost.cons (B := E \ B) (by fsets) (by
      rw [disjoint_left]
      intro x hx hx'
      have := Finset.ext_iff.mp hu x
      fsets) q
    have hh : E \ B ∪ (E \ A) = E \ {p} := by
      ext x
      have := Finset.ext_iff.mp hi x
      fsets
    rw [hh] at q'
    have hc := hl _ q'
    unfold dual at hc
    rw [show E \ (E \ B) = B by fsets, show E \ (E \ A) = A by fsets] at hc
    omega
  · have hc := h.cross A B ha hb (by rw [hi]; simp) hu
    rw [hi] at hc
    omega

set_option maxHeartbeats 800000 in
private theorem liftCost (h : Bounds E K f) (hp : p ∈ E)
    (ht : t ≤ f {p}) (hl : Lower (E \ {p}) (t-K) (dual E K f))
    (hc : Cost (project p t f) S c) (hs : S ⊆ E \ {p}) :
    (∃ i, Cost f S i ∧ i ≤ c) ∨ (∃ i, Cost f (insert p S) i ∧ i ≤ c + t) := by
  induction hc with
  | nil => exact .inl ⟨0,.nil,le_rfl⟩
  | @cons A R d hn hd _ ih =>
    have hy : A ⊆ E \ {p} := subset_union_left.trans hs
    have hz : R ⊆ E \ {p} := subset_union_right.trans hs
    specialize ih hz
    unfold project
    rcases le_total (f A) (f (insert p A) - t) with ha|ha
    · rw [min_eq_left ha]
      rcases ih with ⟨i,hi,lt⟩ | ⟨i,hi,lt⟩
      · exact .inl ⟨_, .cons hn hd hi, by omega⟩
      · rw [show insert p (A ∪ R) = A ∪ insert p R by fsets]
        exact .inr ⟨_, .cons hn (by fsets) hi, by omega⟩
    · rw [min_eq_right ha]
      right
      rcases ih with ⟨i,hi,lt⟩ | ⟨i,hi,lt⟩
      · rw [show insert p (A ∪ R) = insert p A ∪ R by fsets]
        exact ⟨_, .cons (insert_nonempty _ _) (by fsets) hi, by omega⟩
      obtain ⟨B,b,hpB,hB,q,rfl⟩ := hi.extract (mem_insert_self p R)
      have hh := mergeAt h (A := insert p A) (B := B) (by fsets) (by fsets) (by fsets) ht hl
      have q' := Cost.cons (B := insert p A ∪ B) (by fsets) (by fsets) q
      rw [show insert p A ∪ B ∪ (insert p R \ B) = insert p (A ∪ R) by fsets] at q'
      exact ⟨_, q', by omega⟩

private theorem projectLower (h : Bounds (insert p S) K f) (hp : p ∉ S)
    (ht : t ≤ f {p}) (hl : Lower S (t-K) (dual (insert p S) K f)) (hp' : Lower S (K-t) f) :
    Lower S (K-t) (project p t f) := by
  intro c hc
  have he : insert p S \ {p} = S := by fsets
  rcases liftCost h (mem_insert_self p S) ht (by rwa [he]) hc (by rw [he]) with
    ⟨i,hi,lt⟩ | ⟨i,hi,lt⟩
  · exact (hp' i hi).trans lt
  · have := h.part _ hi; omega


theorem fullCost (h : f ∅ = 0) (S : Finset α) : Cost f S (f S) := by
  rcases eq_empty_or_nonempty S with rfl|hs
  · rw [h]; exact .nil
  exact Cost.one hs f

theorem projectBounds (h : Bounds (insert p S) K f) (hp : p ∉ S) :
    ∃ t, Bounds S (K-t) (project p t f) := by
  let g := dual (insert p S) K f
  have hc := fullCost h.empty S
  have hd := fullCost h.dualize.empty S
  have he : insert p S \ {p} = S := by fsets
  obtain ⟨m,hm,hmin⟩ := Int.exists_least_of_bdd (P := Cost f S)
    ⟨-g S, fun i hi => by
      have hh := compatible h (subset_insert p S) hi hd
      unfold g; omega⟩ ⟨_,hc⟩
  let t := K-m
  have lo : Lower S (K-t) f := fun i hi => by have := hmin i hi; unfold t; omega
  have co : Lower S (t-K) g := fun i hi => by
    have := compatible h (subset_insert p S) hm hi
    unfold t; omega
  have ht : t ≤ f {p} := by
    have hh := Cost.cons (B := {p}) (singleton_nonempty _) (by simp [hp]) hm
    rw [singleton_union] at hh
    have := h.part _ hh
    unfold t; omega
  have hu := lo _ hc
  refine ⟨t, ?_, ?_, projectLower h hp ht co lo, ?_, projectCross h.cross hp t⟩
  · simp only [project,h.empty,insert_empty_eq]
    omega
  · rw [project,h.full]; omega
  · have hu' : -t ≤ g {p} := by unfold g dual; rw [he]; omega
    have lo' : Lower S (-t - -K) (dual (insert p S) (-K) g) := by
      intro c hq
      have hh := lo _ (hq.congr fun X hx => by
        unfold dual g
        simp [dual, show insert p S \ (insert p S \ X) = X by fsets])
      omega
    have co' : Lower S (-K - -t) g := by rw [show -K - -t = t - K by omega]; exact co
    have pl := projectLower h.dualize hp hu' lo' co'
    intro c hq
    have hc' : Cost (project p (-t) g) S c := by
      apply hq.congr
      intro X hx
      unfold dual project g
      simp only [dual, show insert p S \ X = insert p (S \ X) by fsets,
        show insert p S \ insert p X = S \ X by fsets]
      omega
    have := pl c hc'
    omega

def Feasible (E : Finset α) (K : ℤ) (f : Finset α → ℤ) (x : α → ℤ) :=
  (∑ i ∈ E, x i) = K ∧ ∀ X ⊆ E, (∑ i ∈ X, x i) ≤ f X

/-- Integral crossing-submodular feasibility on the full family of proper
nonempty subsets. The endpoint values are normalized to 0 and K. -/
theorem integral (h : Bounds E K f) : ∃ x, Feasible E K f x := by
  induction E using Finset.induction_on generalizing f K with
  | empty =>
    have he := h.empty
    have hf := h.full
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp; omega
    · intro X hx; simp at hx; simp [hx,he]
  | @insert p S hp ih =>
    obtain ⟨t,ht⟩ := projectBounds h hp
    obtain ⟨x,hx,hb⟩ := ih ht
    let y := Function.update x p t
    have hy : ∀ X ⊆ S, ∑ i ∈ X, y i = ∑ i ∈ X, x i := by
      intro X hX
      apply sum_congr rfl
      intro i hi
      exact Function.update_of_ne (by fsets) _ _
    have hyt : y p = t := by simp [y]
    refine ⟨y,?_,?_⟩
    · rw [sum_insert hp,hyt,hy S (by rfl),hx]; omega
    intro X hX
    by_cases h : p ∈ X
    · have h' : X.erase p ⊆ S := by fsets
      have hu := (le_min_iff.mp (hb _ h')).2
      rw [insert_erase h] at hu
      rw [← insert_erase h, sum_insert (notMem_erase _ _),hyt,hy _ h', insert_erase h]
      omega
    · have h' : X ⊆ S := by fsets
      rw [hy _ h']
      exact (le_min_iff.mp (hb _ h')).1

theorem cost_sum (x : α → ℤ) (hc : Cost f E c) (hb : ∀ X ⊆ E, (∑ i ∈ X, x i) ≤ f X) :
    (∑ i ∈ E, x i) ≤ c := by
  induction hc with
  | nil => simp
  | @cons B S c hn hd _ ih =>
    rw [sum_union hd]
    exact add_le_add (hb B subset_union_left) (ih fun X hx => hb X (hx.trans subset_union_right))

def PartitionTest (E : Finset α) (K : ℤ) (f : Finset α → ℤ) :=
  Lower E K f ∧ Lower E (-K) (dual E K f)

theorem necessary {x : α → ℤ} (h : Feasible E K f x) : PartitionTest E K f := by
  constructor
  · intro c hc
    exact h.1 ▸ cost_sum x hc h.2
  · intro c hc
    have hh := cost_sum (fun i => -x i) hc (by
      intro X hx
      have := h.2 (E \ X) sdiff_subset
      have hc' := sum_sdiff (f := x) hx
      rw [h.1] at hc'
      rw [sum_neg_distrib,dual]; omega)
    rw [sum_neg_distrib,h.1] at hh; exact hh

end PW

