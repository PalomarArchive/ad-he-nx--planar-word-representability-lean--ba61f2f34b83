module
public import PlanarWords.WheelBound
public import PlanarWords.Rounding
/-! The singleton partition bounds the total in both directions. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
namespace Net
variable {β : Type} (D : Net β)

theorem g_le_m (S : Faces) : D.g S ≤ D.m := by
  have hh : D.m = ∑ _e ∈ D.E, (1 : ℤ) := by simp [m]
  rw [hh]
  exact sum_le_sum (fun e _ => by unfold touched; split <;> omega)

theorem g_le_degree (i : ℕ) : D.g {i} ≤ D.degree i := by
  rw [g,hits,degree,loadAt,loadAt,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [touched,mark,mem_singleton]
  split_ifs <;> grind

theorem degree_mass : mass D.degree D.F = 2 * D.m := by
  have hh : mass D.degree D.F = mass (loadAt D.E D.L) D.F + mass (loadAt D.E D.R) D.F :=
    sum_add_distrib
  rw [hh,D.load_total (fun _ _ => Or.inl rfl : D.tails D.L),
    D.load_total (fun _ _ => Or.inr rfl : D.tails D.R),two_mul]

theorem singleton_totals {W : Faces} {a : Vector} (h : D.Prescribed W a)
    (ht : 2 ≤ (D.T W).card)
    (hc : Checks (D.T W) (D.K W a) (D.bound W a) ((D.T W).toList.map fun i => {i})) :
    2 * ((D.T W).card : ℤ) ≤ D.K W a ∧
    D.K W a ≤ 2 * D.m - 3 * W.card - 2 * (D.T W).card := by
  have hs (i : ℕ) : ({i} : Faces) ≠ D.T W := by
    intro he; rw [← he,card_singleton] at ht; omega
  have h₁ (i : ℕ) (_ : i ∈ D.T W) : D.bound W a {i} ≤ D.degree i - 2 := by
    have hh := D.le_raw (singleton_nonempty i).ne_empty (hs i) a (empty_subset W)
    simp [raw,mass] at hh
    have := D.g_le_degree i
    omega
  have h₂ (i : ℕ) (hi : i ∈ D.T W) :
      dual (D.T W) (D.K W a) (D.bound W a) {i} ≤ -2 := by
    have hn : D.T W \ {i} ≠ ∅ := by
      intro he
      have hh := card_le_card (sdiff_eq_empty_iff_subset.mp he)
      rw [card_singleton] at hh; omega
    have hp : D.T W \ {i} ≠ D.T W := by
      intro he
      have hh : i ∈ D.T W \ {i} := he.symm ▸ hi
      simp at hh
    have hh := D.le_raw hn hp a (Subset.refl W)
    have := D.g_le_m ((D.T W \ {i}) ∪ W)
    unfold dual K raw at *
    omega
  have hd : mass D.degree W = 3 * (W.card : ℤ) := by
    rw [mass,sum_congr rfl h.deg]; simp [mul_comm]
  have hu : W ∪ D.T W = D.F := by
    have := h.subset; unfold T; fsets
  have hm := D.degree_mass
  rw [← hu,mass_union D.degree (by unfold T; fsets),hd] at hm
  obtain ⟨hl,hr⟩ := hc
  rw [sum_singletons] at hl hr
  have hh := hl.trans (sum_le_sum h₁)
  have hc' := hr.trans (sum_le_sum h₂)
  rw [sum_sub_distrib,← mass] at hh
  simp only [sum_const,nsmul_eq_mul] at hh hc'
  constructor <;> omega
end Net

namespace Wheel
open Vertex
variable {n : ℕ}
theorem fails {a : Vector} (h : (D n).Prescribed (labels n) a) :
    ¬ Checks (holes n) ((D n).K (labels n) a) ((D n).bound (labels n) a)
      ((holes n).toList.map fun i => {i}) := by
  intro hc
  have hh := (D n).singleton_totals h (by rw [terminals,holes_card]; omega)
    (by rw [terminals]; exact hc)
  rw [terminals,labels_card,holes_card,edges] at hh
  have := possibilities h
  rw [holes_card] at this
  omega

theorem nonword (n : ℕ) : ¬(graph n).IsWordRepresentable := by
  intro hw
  obtain ⟨w,good⟩ := (word_iff_good _).mp hw
  have he : Extends (graph n) univ (turn w) := ⟨w,good,fun {_ _ _} _ => rfl⟩
  obtain ⟨a,ha,ht⟩ := (terminal n).of_extends he
  have h := (terminal n).prescribed he.diamond he.localOrders ha
  rw [white] at h ht
  change (D n).Test (labels n) a at ht
  rw [Net.Test,terminals] at ht
  exact fails h (test_lists.mp ht _ (Parts.singleton _))

end Wheel
end PW

