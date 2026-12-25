module
public import PlanarWords.WheelFailure

/-! Reversal interchanges the partition and copartition tests. -/
@[expose] public section
noncomputable section
namespace PW
open Finset

theorem Parts.amount_add {T S : Faces} {l : List Faces} (h : Parts S l) (hs : S ⊆ T)
    {f g : Faces → ℤ} {v : Vector} (he : ∀ X ⊆ T, f X = mass v X + g X) :
    amount f l = mass v S + amount g l := by
  induction h with
  | nil => simp [amount,mass]
  | @cons S B l hn hd _ ih =>
    change f B + amount f l = mass v (B ∪ S) + (g B + amount g l)
    rw [mass_union v hd,he _ (subset_union_left.trans hs),ih (subset_union_right.trans hs)]
    omega

namespace Net
variable {β : Type} (D : Net β) {W X L : Faces} {a : Vector}

def reversed (a : Vector) : Vector := fun i => D.degree i - a i

theorem rev_rev (a : Vector) : D.reversed (D.reversed a) = a := by
  funext i; simp [reversed]

theorem degree_hits (S : Faces) :
    mass D.degree S = D.m + D.g S - D.g (D.F \ S) := by
  have he : mass D.degree S = mass (loadAt D.E D.L) S + mass (loadAt D.E D.R) S :=
    sum_add_distrib
  have hh : D.m = ∑ _e ∈ D.E, (1 : ℤ) := by simp [m]
  rw [he,mass_load,mass_load,hh,g,hits,hits,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  by_cases h : D.L e ∈ S <;> by_cases k : D.R e ∈ S <;>
    simp [mark,touched,mem_sdiff,D.left e he,D.right e he,h,k]

theorem reversed_mass (a : Vector) (S : Faces) :
    mass (D.reversed a) S = mass D.degree S - mass a S := sum_sub_distrib _ _

theorem reversed_total (hw : W ⊆ D.F) (a : Vector) :
    D.K W (D.reversed a) = mass D.degree (D.T W) - D.K W a := by
  have hh : mass D.degree (D.T W) + mass D.degree W = mass D.degree D.F := sum_sdiff hw
  rw [D.degree_mass] at hh
  rw [K,K,reversed_mass]; omega

theorem rev_raw (hw : W ⊆ D.F) (hx : X ⊆ D.T W) (hl : L ⊆ W) (a : Vector) :
    D.raw (D.reversed a) X L =
      mass D.degree X - D.K W a + D.raw a (D.T W \ X) (W \ L) := by
  have he : D.F \ (X ∪ L) = (D.T W \ X) ∪ (W \ L) := by unfold T at *; fsets
  have hm : mass a (W \ L) + mass a L = mass a W := sum_sdiff hl
  have hh := D.degree_hits (X ∪ L)
  rw [he,mass_union D.degree (show Disjoint X L by unfold T at *; fsets)] at hh
  rw [raw,raw,K,reversed_mass]; omega

theorem reversed_bound (hw : W ⊆ D.F) (hem : D.T W ≠ ∅) (hx : X ⊆ D.T W) (a : Vector) :
    D.bound W (D.reversed a) X =
      mass D.degree X + dual (D.T W) (D.K W a) (D.bound W a) X := by
  by_cases hn : X = ∅
  · subst X; simp [bound,dual,mass,hem]
  by_cases hp : X = D.T W
  · subst X; simp [bound,dual,hem,D.reversed_total hw,sub_eq_add_neg]
  have hn' : D.T W \ X ≠ ∅ := by
    intro he; exact hp (Subset.antisymm hx (sdiff_eq_empty_iff_subset.mp he))
  have hp' : D.T W \ X ≠ D.T W := by fsets
  obtain ⟨L,hL,eL⟩ := D.attain hn hp (D.reversed a)
  obtain ⟨M,hM,eM⟩ := D.attain hn' hp' a
  have hh := D.le_raw hn hp (D.reversed a) (show W \ M ⊆ W from sdiff_subset)
  have hk := D.le_raw hn' hp' a (show W \ L ⊆ W from sdiff_subset)
  rw [D.rev_raw hw hx sdiff_subset,show W \ (W \ M) = M by fsets] at hh
  rw [D.rev_raw hw hx hL] at eL
  unfold dual; omega
end Net
end PW

namespace PW.Net
open Finset
variable {β : Type} (D : Net β) {W : Faces}

theorem reversed_checks (hw : W ⊆ D.F) (ht : D.T W ≠ ∅) (a : Vector)
    {l : List Faces} (hl : Parts (D.T W) l) :
    Checks (D.T W) (D.K W (D.reversed a)) (D.bound W (D.reversed a)) l ↔
      Checks (D.T W) (D.K W a) (D.bound W a) l := by
  have hh (v : Vector) := hl.amount_add (Subset.refl (D.T W))
    (fun _ hx => D.reversed_bound hw ht hx v)
  have he := hh (D.reversed a)
  rw [rev_rev] at he
  have := hh a
  have := D.reversed_total hw a
  unfold Checks; omega
end PW.Net
