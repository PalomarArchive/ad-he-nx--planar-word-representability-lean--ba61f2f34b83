module
public import PlanarWords.Wheel
/-! Two exposed ends on a proper subset of a cycle. -/
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset Vertex
variable {n : ℕ}

def inside (Y : Finset (I n)) := Y.filter (fun i => pv i ∈ Y ∧ nx i ∈ Y)

theorem interior_le (Y : Finset (I n)) (hy : Y.Nonempty) (hp : Y ≠ univ) :
    (inside Y).card ≤ Y.card - 2 := by
  obtain ⟨j,_,hj⟩ := exists_of_ssubset (show Y ⊂ univ from
    ⟨subset_univ _,fun h => hp (Subset.antisymm (subset_univ _) h)⟩)
  let r : I n → ℕ := fun i => if j.val < i.val then i.val else i.val + (n+3)
  have hr : Function.Injective r := by
    intro a b h
    apply Fin.ext
    unfold r at h
    split_ifs at h <;> omega
  have step (i : I n) (hne : i ≠ j) : r i < r (nx i) := by
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [r,nx]
    split_ifs <;> omega
  obtain ⟨a,ha,h₁⟩ := exists_min_image Y r hy
  obtain ⟨b,hb,h₂⟩ := exists_max_image Y r hy
  have hm : pv a ∉ Y := by
    intro h
    have hh := step (pv a) (by intro e; exact hj (e ▸ h))
    rw [nx_pv] at hh
    exact (h₁ _ h).not_gt hh
  have hn : nx b ∉ Y := fun h =>
    (h₂ _ h).not_gt (step b (by intro e; exact hj (e ▸ hb)))
  have hs : inside Y ⊆ (Y.erase a).erase b := by
    intro i hi
    simp only [inside,mem_filter,mem_erase] at *
    grind
  have hc := card_le_card hs
  by_cases hab : b = a
  · have hsmall : Y ⊆ {a} := by
      intro i hi; rw [mem_singleton]; apply hr; rw [hab] at h₂
      exact le_antisymm (h₂ _ hi) (h₁ _ hi)
    have hlen := card_le_card (show inside Y ⊆ Y.erase a from hs.trans (erase_subset _ _))
    rw [card_erase_of_mem ha] at hlen
    have := card_le_card hsmall
    rw [card_singleton] at this
    omega
  · rw [card_erase_of_mem (mem_erase.mpr ⟨hab,hb⟩),card_erase_of_mem ha] at hc
    omega

def selected (n : ℕ) (X : Faces) := (univ : Finset (I n)).filter (fun i => T i ∈ X)
@[simp] theorem selected_mem (X : Faces) (i : I n) : i ∈ selected n X ↔ T i ∈ X := by
  simp [selected]

theorem selected_image {X : Faces} (h : X ⊆ holes n) : (selected n X).image T = X := by
  ext j
  constructor
  · rintro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (selected_mem _ _).mp hi
  · intro hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp (h hj)
    exact mem_image.mpr ⟨i,(selected_mem _ _).mpr hj,rfl⟩

theorem selected_card {X : Faces} (h : X ⊆ holes n) : (selected n X).card = X.card := by
  have hi : Function.Injective (@T n) := by
    intro i j hh; apply Fin.ext; unfold T at hh; omega
  exact (card_image_of_injective _ hi).symm.trans (congrArg card (selected_image h))

def bit (Y : Finset (I n)) (i : I n) : ℤ := if i ∈ Y then 1 else 0
theorem bit_sum (Y : Finset (I n)) : (∑ i, bit Y i) = Y.card := by
  simp [bit]

def star (Y : Finset (I n)) (i : I n) : ℤ :=
  if i ≠ last n then bit Y i * bit Y (last n) else 0
theorem star_le (Y : Finset (I n)) (hy : Y.Nonempty) :
    ∑ i, star Y i ≤ (Y.card : ℤ) - 1 := by
  by_cases h : last n ∈ Y
  · have hh (i : I n) : star Y i = bit Y i - (if i = last n then 1 else 0) := by
      by_cases he : i = last n <;> simp [star,bit,h,he]
    simp only [hh,sum_sub_distrib,bit_sum]
    simp
  · have hh := card_pos.mpr hy
    simp [star,bit,h]; omega
end PW.Wheel

