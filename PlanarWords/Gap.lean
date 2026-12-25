module
public import PlanarWords.Pure

/-!
# A quantitative separation bound

The partition inequalities are integral. If they fail, a sufficiently
accurate approximate solution of the scaled constraints is impossible.
All residuals and all scale factors here are integers.
-/
@[expose] public section
namespace PW
open Finset
variable {X Y S T : Faces} {C R K c : ℤ} {x : Vector} {f : Faces → ℤ}

private theorem cost_approx (hr : 0 ≤ R) (h : Cost f S c)
    (hb : ∀ X ⊆ S, mass x X ≤ C * f X + R) :
    mass x S ≤ C * c + S.card * R := by
  induction h with
  | nil => simp [mass]
  | @cons B S c hn hd _ ih =>
    have h₁ := hb B subset_union_left
    have h₂ := ih (fun X hh => hb X (hh.trans subset_union_right))
    have h₃ : R ≤ (B.card : ℤ) * R := by
      have hh := card_pos.mpr hn
      simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ B.card by omega) hr
    rw [mass_union x hd,card_union_of_disjoint hd,Nat.cast_add,add_mul,mul_add C]
    omega

private theorem scale_lower (hp : 0 ≤ C) (h : C*K ≤ C*c + R)
    (hgap : R < C) : K ≤ c := by
  by_contra! h'
  have := mul_le_mul_of_nonneg_left (show c + 1 ≤ K by omega) hp
  rw [mul_add,mul_one] at this
  omega

theorem test_approx (hp : 0 ≤ C) (hr : 0 ≤ R)
    (hgap : R + T.card * (3 * R) < C)
    (ht : C*K-R ≤ mass x T ∧ mass x T ≤ C*K+R)
    (hb : ∀ X ⊆ T, mass x X ≤ C * f X + 2 * R) : PartitionTest T K f := by
  constructor
  · intro c hc
    have hh := cost_approx (R := 3 * R) (by omega) hc
      (x := x) (C := C) (fun X hx => by have := hb X hx; omega)
    exact scale_lower hp (by omega) hgap
  · intro c hc
    have hb' (X : Faces) (hx : X ⊆ T) :
        mass (fun i => -x i) X ≤ C * dual T K f X + 3 * R := by
      have hh := hb (T \ X) sdiff_subset
      have he : mass x (T \ X) + mass x X = mass x T := sum_sdiff hx
      rw [dual,mul_sub]
      change (∑ i ∈ X, -x i) ≤ _
      rw [sum_neg_distrib,← mass]; omega
    have hh := cost_approx (by omega) hc hb'
    change (∑ i ∈ T, -x i) ≤ _ at hh
    rw [sum_neg_distrib,← mass] at hh
    apply scale_lower hp _ hgap
    rw [mul_neg]; omega

namespace Net
variable {β : Type} (D : Net β) {W : Faces} {a : Vector}

/-- Accumulated errors in triangular degrees and in each mixed cut
are allowed to be at most R. -/
theorem test_of_approx (hw : W ⊆ D.F) (hp : 0 ≤ C) (hr : 0 ≤ R)
    (hgap : R + D.F.card * (3 * R) < C) (ht : mass x D.F = C * D.m)
    (ha : ∀ L ⊆ W, C * mass a L - R ≤ mass x L ∧ mass x L ≤ C * mass a L + R)
    (hm : ∀ S ⊆ D.F, D.Mixed W S → mass x S ≤ C * (D.g S - 2) + R) : D.Test W a := by
  have hd : Disjoint (D.T W) W := by unfold T; fsets
  have he : D.T W ∪ W = D.F := by unfold T; fsets
  have ht' : C * D.K W a - R ≤ mass x (D.T W) ∧ mass x (D.T W) ≤ C * D.K W a + R := by
    have hh := mass_union x hd
    rw [he,ht] at hh
    have := ha _ (Subset.refl _)
    rw [K,mul_sub]; omega
  have hc : ((D.T W).card : ℤ) ≤ D.F.card := by
    have := card_le_card (show D.T W ⊆ D.F from sdiff_subset); omega
  refine test_approx hp hr (by
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 3 * R by omega); omega) ht' ?_
  intro X hx
  by_cases hn : X = ∅
  · subst X; simp [mass,bound,hr]
  by_cases hf : X = D.T W
  · rw [hf]
    rw [hf] at hn
    simp only [bound,hn,↓reduceIte]
    omega
  obtain ⟨L,hl,el⟩ := D.attain hn hf a
  have hh := hm (X ∪ L) (by rw [← he]; fsets) (by
    unfold Mixed
    rw [show (X ∪ L) ∩ D.T W = X by fsets]
    exact ⟨hn,hf⟩)
  rw [mass_union x (by fsets : Disjoint X L),mul_sub] at hh
  have := ha L hl
  rw [el,raw,mul_sub,mul_sub]
  omega
end Net
end PW

