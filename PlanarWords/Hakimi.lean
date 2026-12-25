module
public import PlanarWords.Integral

/-! A dual multigraph has natural-number face labels and an arbitrary
edge index. Counting is always by edge index, so parallel edges survive. -/
@[expose] public section
namespace PW
open Finset
abbrev Faces := Finset ℕ
abbrev Vector := ℕ → ℤ
def mass (x : Vector) (S : Faces) := ∑ i ∈ S, x i
def mark (i : ℕ) (S : Faces) : ℤ := if i ∈ S then 1 else 0
def touched (a b : ℕ) (S : Faces) : ℤ := if a ∈ S ∨ b ∈ S then 1 else 0

variable {β : Type} {E : Finset β} {L R : β → ℕ} {F S A B : Faces}
  {x : Vector} {t : β → ℕ}

def hits (E : Finset β) (L R : β → ℕ) (S : Faces) : ℤ :=
  ∑ e ∈ E, touched (L e) (R e) S

def loadAt (E : Finset β) (t : β → ℕ) : Vector :=
  fun i => ∑ e ∈ E, mark i {t e}

theorem mark_sum (S : Faces) (i : ℕ) : (∑ j ∈ S, mark j {i}) = mark i S := by
  by_cases hi : i ∈ S
  · rw [sum_eq_single i]
    · simp [mark,hi]
    · intro j _ hj; simp [mark,hj]
    · simp [hi]
  · rw [sum_eq_zero]
    · simp [mark,hi]
    intro j hj
    have : j ≠ i := by grind
    simp [mark,this]

theorem mass_load (E : Finset β) (t : β → ℕ) (S : Faces) :
    mass (loadAt E t) S = ∑ e ∈ E, mark (t e) S := by
  unfold mass loadAt
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  exact mark_sum S (t e)

theorem hits_submod (E : Finset β) (L R : β → ℕ) (A B : Faces) :
    hits E L R (A ∩ B) + hits E L R (A ∪ B) ≤ hits E L R A + hits E L R B := by
  unfold hits
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    simp only [touched,mem_inter,mem_union]
    split_ifs <;> grind

private theorem dec_mass (x : Vector) (i : ℕ) (S : Faces) :
    mass (fun j => x j - mark j {i}) S = mass x S - mark i S := by
  unfold mass; rw [sum_sub_distrib,mark_sum]

/-- Orient one more edge. If neither endpoint could pay for it, the two
violated constraints would contradict submodularity on the remaining edges. -/
private theorem can_pay (a b : ℕ) (_ha : a ∈ F) (_hb : b ∈ F)
    (h : ∀ S ⊆ F, mass x S ≤ touched a b S + hits E L R S) :
    ∃ i, (i = a ∨ i = b) ∧ ∀ S ⊆ F, mass x S - mark i S ≤ hits E L R S := by
  by_cases hh : ∀ S ⊆ F, mass x S - mark a S ≤ hits E L R S
  · exact ⟨a,.inl rfl,hh⟩
  push Not at hh
  obtain ⟨A,hA,hx⟩ := hh
  refine ⟨b,.inr rfl,?_⟩
  by_contra! h'
  obtain ⟨B,hB,hy⟩ := h'
  have hu := h (A ∪ B) (by fsets)
  have hi := h (A ∩ B) (by fsets)
  have ha' := h A hA
  have hb' := h B hB
  have h₀ : a ∉ A ∧ b ∈ A := by
    unfold touched at ha'
    unfold mark at hx
    split_ifs at * <;> grind
  have h₁ : b ∉ B ∧ a ∈ B := by
    unfold touched at hb'
    unfold mark at hy
    split_ifs at * <;> grind
  have sub := hits_submod E L R A B
  have hm : mass x (A ∪ B) + mass x (A ∩ B) = mass x A + mass x B := sum_union_inter
  simp [touched,mark,h₀.1,h₀.2,h₁.1,h₁.2] at hu hi hx hy
  omega

/-- Hakimi's prescribed outdegree lemma, including multigraphs. -/
theorem hakimi (hL : ∀ e ∈ E, L e ∈ F) (hR : ∀ e ∈ E, R e ∈ F)
    (total : mass x F = E.card) (h : ∀ S ⊆ F, mass x S ≤ hits E L R S) :
    ∃ t : β → ℕ, (∀ e ∈ E, t e = L e ∨ t e = R e) ∧
      ∀ S ⊆ F, mass x S = mass (loadAt E t) S := by
  classical
  induction E using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨L,by simp,?_⟩
    intro S hs
    have h₀ := h S hs
    have h₁ := h (F \ S) sdiff_subset
    have h₂ : mass x (F \ S) + mass x S = mass x F := sum_sdiff hs
    simp only [hits,sum_empty,card_empty,Nat.cast_zero] at h₀ h₁ total
    rw [mass_load,sum_empty]; omega
  | @insert e E he ih =>
    obtain ⟨i,hi,hb⟩ := can_pay (L e) (R e) (E := E) (L := L) (R := R)
      (hL e (by simp)) (hR e (by simp)) (x := x)
      (fun S hs => by simpa only [hits,sum_insert he] using h S hs)
    have hif : i ∈ F := hi.elim (fun h => h.symm ▸ hL e (by simp)) (fun h => h.symm ▸ hR e (by simp))
    let y : Vector := fun j => x j - mark j {i}
    have hy : mass y F = E.card := by
      unfold y; rw [dec_mass,total,card_insert_of_notMem he]
      simp [mark,hif]
    obtain ⟨t,ht,hm⟩ := ih (fun a ha => hL a (mem_insert_of_mem ha))
      (fun a ha => hR a (mem_insert_of_mem ha)) hy
      (fun S hs => by unfold y; rw [dec_mass]; exact hb S hs)
    refine ⟨Function.update t e i, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · simpa
      · rw [Function.update_of_ne (show a ≠ e by grind)]
        exact ht a ha
    intro S hs
    have hh := hm S hs
    unfold y at hh
    rw [dec_mass,mass_load] at hh
    rw [mass_load,sum_insert he,Function.update_self]
    have eq : ∑ a ∈ E, mark (Function.update t e i a) S = ∑ a ∈ E, mark (t a) S := by
      apply sum_congr rfl
      intro a ha
      rw [Function.update_of_ne (show a ≠ e by grind)]
    rw [eq]; omega

structure Net (β : Type) where
  F : Faces
  E : Finset β
  L : β → ℕ
  R : β → ℕ
  left : ∀ e ∈ E, L e ∈ F
  right : ∀ e ∈ E, R e ∈ F

namespace Net
variable (D : Net β)
def g := hits D.E D.L D.R
def m : ℤ := D.E.card
def size (S : Faces) := D.g S + D.g (D.F \ S) - D.m
def tails (t : β → ℕ) := ∀ e ∈ D.E, t e = D.L e ∨ t e = D.R e

theorem load_total (ht : D.tails t) : mass (loadAt D.E t) D.F = D.m := by
  rw [mass_load]
  have h : ∀ e ∈ D.E, mark (t e) D.F = 1 := by
    intro e he
    rcases ht e he with h|h
    · simp [mark,h,D.left e he]
    · simp [mark,h,D.right e he]
  rw [sum_congr rfl h]; simp [m]
end Net
end PW

