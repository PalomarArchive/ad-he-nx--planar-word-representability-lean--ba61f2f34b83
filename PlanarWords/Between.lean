module
public import PlanarWords.Certificates
public import PlanarWords.Reversal

/-! Edges between parts of a partition, counted with multiplicity. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {l : List Faces} {S : Faces}
theorem amount_eq {f g : Faces → ℤ} (h : ∀ X ∈ l, f X = g X) :
    amount f l = amount g l := congrArg List.sum (List.map_congr_left h)

theorem amount_add (l : List Faces) (f g : Faces → ℤ) :
    amount (fun X => f X + g X) l = amount f l + amount g l := by
  induction l with
  | nil => simp [amount]
  | cons X l ih =>
    change f X + g X + amount _ l = f X + amount f l + (g X + amount g l)
    rw [ih]; omega

theorem amount_sub (l : List Faces) (f g : Faces → ℤ) :
    amount (fun X => f X - g X) l = amount f l - amount g l := by
  induction l with
  | nil => simp [amount]
  | cons X l ih =>
    change f X - g X + amount _ l = f X + amount f l - (g X + amount g l)
    rw [ih]; omega

theorem amount_const (l : List Faces) (c : ℤ) :
    amount (fun _ => c) l = (l.length : ℤ)*c := by
  induction l with
  | nil => simp [amount]
  | cons X l ih =>
    change c + amount (fun _ => c) l = _
    rw [ih,List.length_cons,Nat.cast_succ,add_mul,one_mul]; omega

theorem amount_sum {β : Type} (l : List Faces) (E : Finset β) (f : Faces → β → ℤ) :
    amount (fun X => ∑ e ∈ E, f X e) l = ∑ e ∈ E, amount (fun X => f X e) l := by
  induction l with
  | nil => simp [amount]
  | cons X l ih =>
    rw [show amount _ (X :: l) = (∑ e ∈ E, f X e) + amount (fun X => ∑ e ∈ E, f X e) l from rfl,
      ih,← sum_add_distrib]
    rfl

theorem Parts.amount_mass (h : Parts S l) (v : Vector) : amount (mass v) l = mass v S := by
  induction h with
  | nil => simp [amount,mass]
  | @cons S B l _ hd _ ih =>
    change mass v B + amount (mass v) l = _
    rw [ih,mass_union v hd]

theorem Parts.same_block (h : Parts S l) (x y : ℕ) :
    amount (fun X => mark x X * mark y X) l =
      if ∃ X ∈ l, x ∈ X ∧ y ∈ X then 1 else 0 := by
  induction h with
  | nil => simp [amount]
  | @cons S B l _ hd h ih =>
    change mark x B * mark y B + amount _ l = _
    rw [ih]; simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    by_cases he : x ∈ B ∧ y ∈ B
    · have hh : ¬∃ X ∈ l, x ∈ X ∧ y ∈ X := by
        rintro ⟨X,hx,h₁,_⟩
        exact disjoint_left.mp hd he.1 ((h.block hx).2.1 h₁)
      simp [mark,hh,he.1,he.2]
    · have hz : mark x B * mark y B = 0 := by unfold mark; split_ifs <;> grind
      rw [hz,zero_add]; simp [he]

namespace Net
variable {β : Type} (D : Net β)
def between (l : List Faces) : ℤ :=
  ∑ e ∈ D.E, if ∃ X ∈ l, D.L e ∈ X ∧ D.R e ∈ X then 0 else 1

theorem internal_sum (X : Faces) :
    D.m - D.g (D.F \ X) = ∑ e ∈ D.E, mark (D.L e) X * mark (D.R e) X := by
  have hm : D.m = ∑ _e ∈ D.E, (1 : ℤ) := by simp [m]
  rw [hm,g,hits,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  simp only [mark,touched,mem_sdiff,D.left e he,D.right e he,true_and]
  split_ifs <;> grind

theorem between_sums (hl : Parts D.F l) :
    amount D.g l = D.m + D.between l ∧
    amount (fun X => D.g (D.F \ X)) l = ((l.length:ℤ)-1)*D.m + D.between l ∧
    amount D.size l = 2*D.between l := by
  have hi : amount (fun X => D.m - D.g (D.F \ X)) l + D.between l = D.m := by
    simp only [internal_sum,amount_sum,between,hl.same_block]
    rw [← sum_add_distrib]
    have hm : D.m = ∑ _e ∈ D.E, (1 : ℤ) := by simp [m]
    rw [hm]
    exact sum_congr rfl (fun e _ => by split_ifs <;> omega)
  have he := hl.amount_mass D.degree
  have hh : amount (mass D.degree) l =
      amount (fun X => D.m + D.g X - D.g (D.F \ X)) l :=
    amount_eq (fun X _ => D.degree_hits X)
  rw [amount_sub,amount_add,amount_const] at hh
  rw [amount_sub,amount_const] at hi
  rw [D.degree_mass] at he
  unfold size; rw [amount_sub,amount_add,amount_const,sub_mul,one_mul]; omega
end Net
end PW
