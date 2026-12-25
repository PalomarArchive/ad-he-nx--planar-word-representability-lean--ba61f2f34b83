module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith

/-!
# Integral feasibility for crossing submodular functions

Use induction by eliminating one coordinate. The permissible interval for
that coordinate is obtained from two partition minima on the remaining
ground set. Its nonemptiness is proved by uncrossing two partitions.
-/
@[expose] public section
namespace PW
open Finset
macro "fsets" : tactic => `(tactic| (try simp only [Finset.nonempty_def, Finset.disjoint_left, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at *) <;> grind)
variable {α : Type*} [DecidableEq α] {E S A B : Finset α}
  {f g : Finset α → ℤ} {c d K : ℤ}

-- A partition is built by adjoining disjoint nonempty parts. The index c
-- records the sum of f over the parts. Permutations make no difference.
inductive Cost (f : Finset α → ℤ) : Finset α → ℤ → Prop
  | nil : Cost f ∅ 0
  | cons {B S : Finset α} {c : ℤ} (hne : B.Nonempty) (hd : Disjoint B S)
      (rest : Cost f S c) : Cost f (B ∪ S) (f B + c)

def dual (E : Finset α) (K : ℤ) (f : Finset α → ℤ) (A : Finset α) := f (E \ A) - K

def CrossSub (E : Finset α) (f : Finset α → ℤ) : Prop :=
  ∀ A B, A ⊆ E → B ⊆ E → (A ∩ B).Nonempty → A ∪ B ≠ E →
    f (A ∩ B) + f (A ∪ B) ≤ f A + f B

def Lower (E : Finset α) (K : ℤ) (f : Finset α → ℤ) := ∀ c, Cost f E c → K ≤ c

structure Bounds (E : Finset α) (K : ℤ) (f : Finset α → ℤ) : Prop where
  empty : f ∅ = 0
  full : f E = K
  part : Lower E K f
  copart : Lower E (-K) (dual E K f)
  cross : CrossSub E f

theorem Cost.congr (h : Cost f S c) (he : ∀ X ⊆ S, f X = g X) : Cost g S c := by
  induction h with
  | nil => exact .nil
  | @cons B S c hn hd _ ih =>
    rw [he B (by fsets)]
    exact .cons hn hd (ih fun X hx => he X (by fsets))

theorem Cost.one (h : A.Nonempty) (f : Finset α → ℤ) : Cost f A (f A) := by
  simpa using Cost.cons (f := f) h (disjoint_empty_right (s := A)) .nil

theorem Cost.join (h : Cost f A c) (k : Cost f B d) (hd : Disjoint A B) :
    Cost f (A ∪ B) (c+d) := by
  induction h with
  | nil => simpa
  | @cons X S c hn hx _ ih =>
    rw [union_assoc, add_assoc]
    exact .cons hn (by fsets) (ih (by fsets))

theorem Cost.extract {p : α} (h : Cost f S c) (hp : p ∈ S) :
    ∃ B b, p ∈ B ∧ B ⊆ S ∧ Cost f (S \ B) b ∧ c = f B + b := by
  induction h with
  | nil => simp at hp
  | @cons X S c hn hd rest ih =>
    by_cases h : p ∈ X
    · exact ⟨X,c,h,by fsets,by rwa [show (X ∪ S) \ X = S by fsets],rfl⟩
    obtain ⟨B,b,hb,hs,hc,he⟩ := ih (by fsets)
    refine ⟨B, f X+b, hb, by fsets, ?_, by omega⟩
    rw [show (X ∪ S) \ B = X ∪ (S \ B) by fsets]
    exact .cons hn (by fsets) hc

-- Either A cuts a block of the partition or it is a union of blocks.
theorem Cost.split (h : Cost f S c) (A : Finset α) :
    (∃ B b, (B ∩ A).Nonempty ∧ ¬ B ⊆ A ∧ B ⊆ S ∧ Cost f (S \ B) b ∧ c = f B + b) ∨
    (∃ a b, Cost f (S ∩ A) a ∧ Cost f (S \ A) b ∧ c = a + b) := by
  induction h with
  | nil => right; exact ⟨0,0,by simp; exact .nil,by simp; exact .nil,by omega⟩
  | @cons X S c hn hd rest ih =>
    by_cases h : (X ∩ A).Nonempty ∧ ¬ X ⊆ A
    · left; exact ⟨X,c,h.1,h.2,by fsets,by rwa [show (X ∪ S) \ X = S by fsets],rfl⟩
    rcases ih with ⟨B,b,hb,hc,hs,hh,he⟩ | ⟨a,b,ha,hb,he⟩
    · left
      refine ⟨B, f X + b, hb, hc, by fsets, ?_, by omega⟩
      rw [show (X ∪ S) \ B = X ∪ (S \ B) by fsets]
      exact .cons hn (by fsets) hh
    · right
      by_cases hx : X ⊆ A
      · rw [show (X ∪ S) ∩ A = X ∪ (S ∩ A) by fsets, show (X ∪ S) \ A = S \ A by fsets]
        exact ⟨f X + a, b, .cons hn (by fsets) ha, hb, by omega⟩
      · have : Disjoint X A := by fsets
        rw [show (X ∪ S) ∩ A = S ∩ A by fsets, show (X ∪ S) \ A = X ∪ (S \ A) by fsets]
        exact ⟨a, f X + b, ha, .cons hn (by fsets) hb, by omega⟩

theorem Bounds.dualize (h : Bounds E K f) : Bounds E (-K) (dual E K f) := by
  refine ⟨by simp [dual,h.full], by simp [dual,h.empty], h.copart, ?_, ?_⟩
  · intro c hc
    rw [neg_neg]
    exact h.part _ (hc.congr fun X hx => by
      simp [dual, show E \ (E \ X) = X by fsets])
  · intro A B ha hb hi hu
    have hc := h.cross (E \ A) (E \ B) (by fsets) (by fsets) (by fsets) (by fsets)
    rw [show (E \ A) ∩ (E \ B) = E \ (A ∪ B) by fsets,
        show (E \ A) ∪ (E \ B) = E \ (A ∩ B) by fsets] at hc
    unfold dual
    omega


private theorem crossStep (h : Bounds E K f) (hs : S ⊆ E)
    (ih : ∀ R ⊂ S, ∀ {i j}, Cost f R i → Cost (dual E K f) R j → 0 ≤ i + j)
    (ha : A ⊆ S) (hb : B ⊆ S) (hi : (B ∩ A).Nonempty)
    (hab : ¬ A ⊆ B) (hba : ¬ B ⊆ A)
    (pa : Cost f (S \ A) c) (pb : Cost (dual E K f) (S \ B) d) :
    0 ≤ f A + c + (dual E K f B + d) := by
  have hh := h.cross A (E \ B) (by fsets) (by fsets) (by fsets) (by fsets)
  rw [show A ∩ (E \ B) = A \ B by fsets, show A ∪ (E \ B) = E \ (B \ A) by fsets] at hh
  have qa := Cost.cons (B := A \ B) (by fsets) (by fsets) pa
  have qb := Cost.cons (B := B \ A) (by fsets) (by fsets) pb
  rw [show A \ B ∪ (S \ A) = S \ (B ∩ A) by fsets] at qa
  rw [show B \ A ∪ (S \ B) = S \ (B ∩ A) by fsets] at qb
  have ht := ih _ (by fsets) qa qb
  unfold dual at ht ⊢
  omega

set_option maxHeartbeats 800000 in
theorem compatible (h : Bounds E K f) (hs : S ⊆ E)
    (pc : Cost f S c) (pd : Cost (dual E K f) S d) : 0 ≤ c + d := by
  induction S using Finset.strongInductionOn generalizing c d with
  | _ S ih =>
    by_cases he : S = ∅
    · have zero : ∀ {q : Finset α → ℤ} {s i}, Cost q s i → s = ∅ → i = 0 := by
        intro q s i hp
        cases hp with
        | nil => simp
        | cons hne => intro hh; simp [hne.ne_empty] at hh
      rw [zero pc he, zero pd he]; omega
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have ind : ∀ R ⊂ S, ∀ {i j}, Cost f R i → Cost (dual E K f) R j → 0 ≤ i + j :=
      fun R hr _ _ => ih R hr (hr.1.trans hs)
    obtain ⟨A,a,hpA,ha,pa,rfl⟩ := pc.extract hp
    rcases pd.split A with ⟨B,b,hi,hba,hb,pb,rfl⟩ | ⟨i,j,qi,qj,rfl⟩
    · by_cases hab : A ⊆ B
      · rcases pa.split B with ⟨C,z,hc,hcb,hcs,hz,rfl⟩ | ⟨i,j,qi,qj,rfl⟩
        · have hz' := Cost.cons (B := A) (by fsets) (by fsets) hz
          rw [show A ∪ ((S \ A) \ C) = S \ C by fsets] at hz'
          have ht := crossStep h hs ind (A := C) (B := B) (by fsets) hb
            (by fsets) hcb (by fsets) hz' pb
          omega
        · rw [show (S \ A) \ B = S \ B by fsets] at qj
          have ht := ind _ (by fsets) qj pb
          have qt := Cost.cons (B := A) (by fsets) (by fsets) qi
          rw [show A ∪ (S \ A ∩ B) = B by fsets] at qt
          by_cases hB : B = E
          · subst B
            have hc := h.part _ qt
            simp [dual, h.empty]; omega
          have hh := Cost.cons (B := E \ B) (by fsets) (by fsets) qt
            -- The complement is nonempty when B is proper.
          rw [show E \ B ∪ B = E by fsets] at hh
          have hc := h.part _ hh
          unfold dual
          omega
      · exact crossStep h hs ind ha hb hi hab hba pa pb
    · rw [show S ∩ A = A by fsets] at qi
      have ht := ind _ (by fsets) pa qj
      by_cases hA : A = E
      · subst A
        have hc := h.copart _ qi
        rw [h.full]; omega
      have hh := Cost.cons (B := E \ A) (by fsets) (by fsets) qi
      rw [show E \ A ∪ A = E by fsets] at hh
      have hc := h.copart _ hh
      unfold dual at hc
      rw [show E \ (E \ A) = A by fsets] at hc
      omega

