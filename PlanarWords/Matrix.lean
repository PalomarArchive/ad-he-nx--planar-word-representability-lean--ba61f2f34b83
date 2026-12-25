module
public import PlanarWords.Loads
/-! Compiling all the transfers into one integer box system. -/
@[expose] public section
noncomputable section
namespace PW.Net
open Finset
variable {β : Type} (D : Net β) {W : Faces} {a : Vector}

def tolerance (W : Faces) := D.F.card * (D.columns W).card
def scale (W : Faces) := D.tolerance W + D.F.card * (3 * D.tolerance W) + 1

def system (W : Faces) (a : Vector) : BoxSystem Row (Column β) where
  rows := (D.equations W).toList
  cols := D.columns W
  width := D.scale W
  A := D.coeff W
  rhs := D.target W a (D.scale W)
  unit := fun i _ j _ => D.coeff_unit W i j

@[simp] theorem row_iff {q : Scenario} {i : ℕ} :
    (q,i) ∈ (D.system W a).rows ↔ q ∈ D.casesFor W ∧ i ∈ D.F := by
  simp [system,equations]

def residual (W : Faces) (a : Vector) (z : Assignment β) (q : Scenario) (i : ℕ) :=
  (D.system W a).dot (D.coeff W (q,i)) z - D.target W a (D.scale W) (q,i)

theorem base_residual {i : ℕ} (z : Assignment β) (hi : i ∈ W) :
    D.residual W a z none i = D.load (D.scale W) z none i - D.scale W * a i := by
  simp only [residual,system,BoxSystem.dot,coeff,target,ite_eq_left hi]
  rw [D.dot_weights (D.base_mem W) _ _ (D.scale W),mul_sub]
  omega

theorem pair_residual (z : Assignment β) {p : ℕ × ℕ} (h : some p ∈ D.casesFor W) (i : ℕ) :
    D.residual W a z (some p) i =
      D.load (D.scale W) z (some p) i - D.load (D.scale W) z none i -
      D.scale W * move (some p) i := by
  simp only [residual,system,BoxSystem.dot,coeff,target,sub_mul,sum_sub_distrib]
  rw [D.dot_weights h _ _ (D.scale W),D.dot_weights (D.base_mem W) _ _ (D.scale W)]
  omega

theorem exact_feasible (h : D.Prescribed W a) (ht : D.Test W a) :
    ∃ z, (D.system W a).exactPoint z := by
  obtain ⟨x,t,hx,ht⟩ := D.simultaneous h ht
  let z := D.scaled (D.scale W) t
  have hh (q : Scenario) (hq : q ∈ D.casesFor W) (i : ℕ) (hi : i ∈ D.F) :
      D.load (D.scale W) z q i = D.scale W * (x i + move q i) := by
    unfold z
    rw [D.scaled_load _ _ _ (ht q hq).1,(ht q hq).2 i hi]
  refine ⟨z,?_,?_⟩
  · intro j _
    change 0 ≤ z j ∧ z j ≤ D.scale W
    unfold z scaled
    split <;> omega
  · rintro ⟨q,i⟩ hr
    obtain ⟨hq,hi⟩ := D.row_iff.mp hr
    apply sub_eq_zero.mp
    change D.residual W a z q i = 0
    cases q with
    | none =>
      by_cases hw : i ∈ W
      · rw [D.base_residual z hw,hh _ hq _ hi,hx i hw]; simp [move]
      · simp [residual,system,BoxSystem.dot,coeff,target,hw]
    | some p =>
      rw [D.pair_residual z hq,hh _ hq _ hi,hh _ (D.base_mem W) _ hi]
      simp only [move,add_zero]
      ring

theorem near_residual {z : Assignment β} (h : (D.system W a).near z)
    {q : Scenario} (hq : q ∈ D.casesFor W) {i : ℕ} (hi : i ∈ D.F) :
    - ((D.columns W).card : ℤ) ≤ D.residual W a z q i ∧
      D.residual W a z q i ≤ (D.columns W).card := by
  have hh := h.2 _ (D.row_iff.mpr ⟨hq,hi⟩)
  simp only [residual,system] at *
  omega

theorem near_sum {z : Assignment β} (h : (D.system W a).near z)
    {q : Scenario} (hq : q ∈ D.casesFor W) {S : Faces} (hs : S ⊆ D.F) :
    - (D.tolerance W : ℤ) ≤ mass (D.residual W a z q) S ∧
      mass (D.residual W a z q) S ≤ D.tolerance W := by
  have lo := sum_le_sum (s := S) (fun i hi => (D.near_residual h hq (hs hi)).1)
  have up := sum_le_sum (s := S) (fun i hi => (D.near_residual h hq (hs hi)).2)
  have hc : S.card * (D.columns W).card ≤ D.tolerance W :=
    Nat.mul_le_mul_right _ (card_le_card hs)
  rw [sum_const,nsmul_eq_mul,mul_neg,← Nat.cast_mul,← mass] at lo
  rw [sum_const,nsmul_eq_mul,← Nat.cast_mul,← mass] at up
  omega

theorem near_test (hw : W ⊆ D.F) {z : Assignment β} (h : (D.system W a).near z) :
    D.Test W a := by
  refine D.test_of_approx (x := D.load (D.scale W) z none) hw
    (C := D.scale W) (R := D.tolerance W) (by omega) (by omega) ?_
    (D.load_eq_m _ _ _) ?_ ?_
  · simp [scale]
  · intro L hl
    have hh := D.near_sum h (D.base_mem W) (hl.trans hw)
    have he : mass (D.residual W a z none) L =
        mass (D.load (D.scale W) z none) L - D.scale W * mass a L := by
      unfold mass; rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl (fun _ hi => D.base_residual z (hl hi))
    rw [he] at hh
    omega
  · intro S hs hm
    obtain ⟨s,h₁,t,h₂,he⟩ := D.witness hm
    have hq := (D.transfer_mem s t).mpr ⟨h₁,h₂⟩
    have lo := (D.near_sum h hq hs).1
    have up := D.load_bound (z := z) (q := some (s,t)) (C := D.scale W)
      (fun e he' => h.1 (some (s,t),e) (mem_product.mpr ⟨hq,he'⟩)) S
    have hh : mass (D.residual W a z (some (s,t))) S =
        mass (D.load (D.scale W) z (some (s,t))) S - mass (D.load (D.scale W) z none) S -
        D.scale W * mass (move (some (s,t))) S := by
      unfold mass; rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => D.pair_residual z hq i)
    rw [hh,he] at lo
    rw [mul_sub]
    omega

theorem accepts_iff (h : D.Prescribed W a) : (D.system W a).accepts = true ↔ D.Test W a :=
  (D.system W a).decides (D.exact_feasible h) (fun _ => D.near_test h.subset)
end PW.Net

