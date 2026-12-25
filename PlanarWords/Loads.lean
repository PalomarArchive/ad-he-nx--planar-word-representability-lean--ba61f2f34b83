module
public import PlanarWords.Transfers
public import PlanarWords.Box

/-! A column records how much weight of one edge is assigned to its
left endpoint. The remaining weight goes to its right endpoint. -/
@[expose] public section
namespace PW.Net
open Finset
variable {β : Type} (D : Net β) {W : Faces} {C : ℤ}

abbrev Column (β : Type) := Scenario × β
abbrev Row := Scenario × ℕ
abbrev Assignment (β : Type) := Column β → ℤ

def columns (W : Faces) := D.casesFor W ×ˢ D.E
def equations (W : Faces) := D.casesFor W ×ˢ D.F
def slope (i : ℕ) (e : β) := mark i {D.L e} - mark i {D.R e}
def load (C : ℤ) (z : Assignment β) (q : Scenario) : Vector :=
  fun i => ∑ e ∈ D.E, (mark i {D.L e} * z (q,e) + mark i {D.R e} * (C - z (q,e)))

theorem slope_unit (i : ℕ) (e : β) : -1 ≤ D.slope i e ∧ D.slope i e ≤ 1 := by
  unfold slope mark; split_ifs <;> omega

theorem load_formula (C : ℤ) (z : Assignment β) (q : Scenario) (i : ℕ) :
    D.load C z q i = C * loadAt D.E D.R i + ∑ e ∈ D.E, D.slope i e * z (q,e) := by
  rw [load,loadAt,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _; unfold slope; ring

theorem load_sum (C : ℤ) (z : Assignment β) (q : Scenario) (S : Faces) :
    mass (D.load C z q) S =
      ∑ e ∈ D.E, (mark (D.L e) S * z (q,e) + mark (D.R e) S * (C - z (q,e))) := by
  unfold mass load
  rw [sum_comm]
  apply sum_congr rfl; intro e _
  rw [sum_add_distrib,← sum_mul,← sum_mul,mark_sum,mark_sum]

theorem load_eq_m (C : ℤ) (z : Assignment β) (q : Scenario) :
    mass (D.load C z q) D.F = C * D.m := by
  rw [D.load_sum]
  have hh (e : β) (he : e ∈ D.E) :
      mark (D.L e) D.F * z (q,e) + mark (D.R e) D.F * (C - z (q,e)) = C := by
    simp [mark,D.left e he,D.right e he]
  rw [sum_congr rfl hh]; simp [m,mul_comm]

theorem load_bound {z : Assignment β} {q : Scenario}
    (hz : ∀ e ∈ D.E, 0 ≤ z (q,e) ∧ z (q,e) ≤ C) (S : Faces) :
    mass (D.load C z q) S ≤ C * D.g S := by
  rw [D.load_sum,g,hits,mul_sum]
  apply sum_le_sum; intro e he
  have := hz e he
  unfold mark touched; split_ifs <;> simp <;> grind

def scaled (C : ℤ) (t : Scenario → β → ℕ) : Assignment β :=
  fun b => if t b.1 b.2 = D.L b.2 then C else 0

theorem scaled_load (C : ℤ) (t : Scenario → β → ℕ) (q : Scenario) (ht : D.tails (t q)) (i : ℕ) :
    D.load C (D.scaled C t) q i = C * loadAt D.E (t q) i := by
  rw [load,loadAt,mul_sum]
  apply sum_congr rfl; intro e he
  by_cases hh : t q e = D.L e
  · simp [scaled,hh,mul_comm]
  have hh' := (ht e he).resolve_left hh
  simp only [scaled,ite_eq_right hh]
  rw [hh']; ring

def weights (q : Scenario) (i : ℕ) : Assignment β :=
  fun j => if q = j.1 then D.slope i j.2 else 0

theorem dot_weights {q : Scenario} (hq : q ∈ D.casesFor W)
    (i : ℕ) (z : Assignment β) (C : ℤ) :
    ∑ j ∈ D.columns W, D.weights q i j * z j =
      D.load C z q i - C * loadAt D.E D.R i := by
  rw [columns,sum_product,load_formula,add_sub_cancel_left]
  rw [sum_eq_single_of_mem q hq]
  · simp [weights]
  · intro p _ hp; simp [weights,Ne.symm hp]

def coeff (W : Faces) (r : Row) : Assignment β :=
  match r.1 with
  | none => if r.2 ∈ W then D.weights none r.2 else fun _ => 0
  | some p => fun j => D.weights (some p) r.2 j - D.weights none r.2 j

def target (W : Faces) (a : Vector) (C : ℤ) (r : Row) : ℤ :=
  match r.1 with
  | none => if r.2 ∈ W then C * (a r.2 - loadAt D.E D.R r.2) else 0
  | some p => C * move (some p) r.2

theorem coeff_unit (W : Faces) (r : Row) (j : Column β) :
    -1 ≤ D.coeff W r j ∧ D.coeff W r j ≤ 1 := by
  obtain ⟨q,i⟩ := r
  have := D.slope_unit i j.2
  cases q with
  | none => by_cases hi : i ∈ W <;> simp [coeff,hi,weights]; split <;> omega
  | some p => simp only [coeff,weights]; split_ifs <;> omega
end PW.Net

