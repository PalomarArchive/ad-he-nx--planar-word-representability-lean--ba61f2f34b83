module
public import PlanarWords.Witness
public import PlanarWords.Reversal
/-! Both singleton formulas of equation (5) for the family of Theorem 8.
The exceptional terminal has degree t+2 and all others have degree four. -/
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset
variable {n : ℕ}

theorem labels_le (n : ℕ) : labels n ⊆ (D n).F := subset_union_left
theorem last_mem (n : ℕ) : T (last n) ∈ holes n := mem_image_of_mem T (mem_univ _)
theorem holes_nonempty (n : ℕ) : holes n ≠ ∅ :=
  nonempty_iff_ne_empty.mp ⟨_,last_mem n⟩

theorem degree_sum (n : ℕ) :
    mass (D n).degree (holes n) = 5 * ((n:ℤ)+3) - 2 := by
  have hh := (terminal n).prescribed (diamond n) (orders n) (data n)
  rw [white] at hh
  have hd : mass (D n).degree (labels n) = 3 * ((labels n).card : ℤ) := by
    rw [mass,sum_congr rfl hh.deg]; simp [mul_comm]
  have hs : mass (D n).degree ((D n).T (labels n)) + mass (D n).degree (labels n) =
      mass (D n).degree (D n).F := sum_sdiff (labels_le n)
  rw [terminals,hd,labels_card,Net.degree_mass,edges] at hs
  omega

def target (n i : ℕ) : ℤ := 2 + if i = T (last n) then (n : ℤ) + 1 else 0
theorem target_total (n : ℕ) :
    (∑ i ∈ holes n, target n i) = 3 * ((n:ℤ)+3) - 2 := by
  unfold target
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,holes_card,sum_ite_eq',ite_eq_left (last_mem n)]
  omega

theorem lower_single (i : ℕ) (hi : i ∈ holes n) :
    target n i ≤ (D n).bound (labels n) values {i} := by
  let X := holes n \ {i}
  have hc : X.card = n+2 := by
    rw [show X = _ from rfl,card_sdiff_of_subset (singleton_subset_iff.mpr hi),holes_card,
      card_singleton]; omega
  have hn : X ≠ ∅ := by intro h; rw [h,card_empty] at hc; omega
  have hp : X ≠ holes n := by
    intro he; have hh : i ∈ X := he.symm ▸ hi; simp [X] at hh
  have hh := partition_lower_both (n := n) (X := X) sdiff_subset hn hp
  have he : holes n \ X = {i} := by unfold X; fsets
  rw [he,total,holes_card,hc] at hh
  unfold target; split
  · rename_i h
    have hu : last n ∉ selected n X := by simp [X,h]
    have hz : (∑ i, star (selected n X) i) = 0 := by simp [star,bit,hu]
    omega
  · omega

theorem upper_single (i : ℕ) (_hi : i ∈ holes n) :
    (D n).bound (labels n) values {i} ≤ (D n).degree i - 2 := by
  have hn : ({i} : Faces) ≠ (D n).T (labels n) := by
    rw [terminals]; intro he
    have := holes_card n; rw [← he,card_singleton] at this; omega
  have hh := (D n).le_raw (singleton_nonempty i).ne_empty hn values (empty_subset _)
  simp [Net.raw,mass] at hh
  have := (D n).g_le_degree i; omega

theorem singleton_eq (i : ℕ) (hi : i ∈ holes n) :
    (D n).bound (labels n) values {i} = (D n).degree i - 2 ∧
    (D n).degree i = target n i + 2 := by
  have hh (j : ℕ) (hj : j ∈ holes n) : target n j ≤ (D n).degree j - 2 :=
    (lower_single j hj).trans (upper_single j hj)
  have he : (∑ j ∈ holes n, target n j) = ∑ j ∈ holes n, ((D n).degree j - 2) := by
    rw [target_total,sum_sub_distrib,← mass,degree_sum,sum_const,nsmul_eq_mul,holes_card]; omega
  have := (sum_eq_sum_iff_of_le hh).mp he i hi
  have := lower_single i hi; have := upper_single i hi
  constructor <;> omega
end PW.Wheel

namespace PW.Wheel
open Finset
variable {n : ℕ}

def opposite (n : ℕ) := (D n).reversed values

theorem rev_data (n : ℕ) :
    TriangleData (surface n) (graph n) univ (fun x y z => 3 - signs n x y z) (opposite n) := by
  intro i hi x y z t hp
  have hh := (terminal n).prescribed (diamond n) (orders n) (data n)
  have he : (D n).degree i = 3 := hh.deg i (mem_W.mpr ⟨hi,hp.length_eq⟩)
  rw [opposite,Net.reversed,he,data n i hi x y z t hp]

theorem rev_total (n : ℕ) :
    (D n).K (labels n) (opposite n) = 3 * ((n:ℤ)+3) - 1 := by
  rw [opposite,Net.reversed_total _ (labels_le _),terminals,degree_sum,total,holes_card]
  omega

theorem reversal (X : Faces) (h : X ⊆ holes n) :
    (D n).bound (labels n) (opposite n) X =
      mass (D n).degree X - (D n).K (labels n) values +
        (D n).bound (labels n) values (holes n \ X) := by
  have hh := (D n).reversed_bound (labels_le n)
    (by rw [terminals]; exact holes_nonempty n) (X := X) (by rwa [terminals]) values
  rw [dual,terminals] at hh
  unfold opposite; omega

theorem equation_five (a : Vector) (ha : a = values ∨ a = opposite n)
    (i : ℕ) (hi : i ∈ holes n) :
    (D n).bound (labels n) a {i} = (D n).degree i - 2 ∧
    (D n).bound (labels n) a (holes n \ {i}) = (D n).K (labels n) a - 2 := by
  rcases ha with rfl|rfl
  · exact ⟨(singleton_eq i hi).1,singleton_co n i hi⟩
  have hs : ({i} : Faces) ⊆ holes n := singleton_subset_iff.mpr hi
  have hm : mass (D n).degree (holes n \ {i}) + mass (D n).degree {i} =
      mass (D n).degree (holes n) := sum_sdiff hs
  rw [degree_sum] at hm
  simp only [mass,sum_singleton] at hm
  have he : holes n \ (holes n \ {i}) = {i} := by fsets
  rw [reversal _ hs,reversal _ sdiff_subset,he,singleton_co n i hi,
    (singleton_eq _ hi).1,rev_total,total,holes_card]
  simp only [mass,sum_singleton]; constructor <;> omega

theorem reverse_deficit (n : ℕ) :
    (∑ i ∈ holes n, (D n).bound (labels n) (opposite n) {i}) =
      (D n).K (labels n) (opposite n) - 1 := by
  rw [sum_congr rfl (fun i hi => (equation_five _ (.inr rfl) i hi).1),sum_sub_distrib,
    ← mass,degree_sum,sum_const,nsmul_eq_mul,rev_total,holes_card]
  omega

theorem reverse_smaller (l : List Faces) (h : Parts (holes n) l) (h₂ : 2 ≤ l.length)
    (ht : l.length < (holes n).card) :
    Checks (holes n) ((D n).K (labels n) (opposite n)) ((D n).bound (labels n) (opposite n)) l := by
  have hh := (D n).reversed_checks (labels_le n)
    (by rw [terminals]; exact holes_nonempty n) values (l := l) (by rwa [terminals])
  rw [terminals] at hh
  exact hh.mpr (passes_smaller l h h₂ ht)
end PW.Wheel
