module
public import PlanarWords.Capacity

/-! The paper's rooted flow test is equivalent to (2). In the
feasible case the shared capacities can even be chosen integral. -/
@[expose] public section
noncomputable section
namespace PW.Net
open Finset
variable {β : Type} (D : Net β) {W : Faces} {a : Vector} {s t r : ℕ} {p : β → ℝ}

theorem flow_bound (hp : D.Capacity p) (h : D.Flow p s t)
    {S : Faces} (hs : S ⊆ D.F) (h₁ : s ∉ S) (h₂ : t ∈ S) :
    total (D.out p) S ≤ (D.g S : ℝ) - 2 := by
  obtain ⟨q,hq,he⟩ := (D.transfer_iff_flow hp).mp h
  have hh : total (D.out p) S - total (D.out q) S = (mass (move (some (s,t))) S : ℝ) := by
    rw [total,total,← sum_sub_distrib,mass,Int.cast_sum]
    exact sum_congr rfl fun i hi => he i (hs hi)
  rw [mass_move] at hh
  simp [mark,h₁,h₂] at hh
  have := D.out_bound hq S
  linarith

theorem of_rootLP (h : D.Prescribed W a) (_hr : r ∈ D.T W) (hl : D.RootLP W a r) :
    D.Test W a := by
  obtain ⟨p,hp,ha,hf⟩ := hl
  apply D.test_of_real h.subset (D.out_total p) ha
  intro S hs hm
  obtain ⟨s,hs',t,ht',he⟩ := D.witness hm
  rw [mass_move] at he
  have hs₁ : s ∈ S := by
    by_contra hb; simp only [mark,ite_eq_right hb] at he; split_ifs at he <;> omega
  have ht₁ : t ∉ S := by
    intro ht; simp [mark,ht,hs₁] at he
  by_cases hh : r ∈ S
  · have hn : t ≠ r := fun hv => ht₁ (hv.symm ▸ hh)
    exact D.flow_bound hp (hf _ ht' hn).2 hs ht₁ hh
  · have hn : s ≠ r := fun hv => hh (hv ▸ hs₁)
    exact D.flow_bound hp (hf _ hs' hn).1 hs hh hs₁

theorem binary_rootLP (h : D.Prescribed W a) (hr : r ∈ D.T W) (ht : D.Test W a) :
    ∃ u, D.tails u ∧ (∀ i ∈ W, D.out (D.fromTail u) i = a i) ∧
      ∀ v ∈ D.T W, v ≠ r → D.Flow (D.fromTail u) r v ∧ D.Flow (D.fromTail u) v r := by
  obtain ⟨x,u,ha,hu⟩ := D.simultaneous h ht
  have hb := hu none (D.base_mem W)
  refine ⟨u none,hb.1,?_,?_⟩
  · intro i hi
    rw [D.fromTail_out hb.1,hb.2 i (h.subset hi),ha i hi]; simp [move]
  · have hf (s t : ℕ) (hs : s ∈ D.T W) (ht : t ∈ D.T W) : D.Flow (D.fromTail (u none)) s t := by
      have hh := hu (some (t,s)) ((D.transfer_mem t s).mpr ⟨ht,hs⟩)
      apply (D.transfer_iff_flow (D.binary_capacity _)).mpr
      refine ⟨D.fromTail (u (some (t,s))),D.binary_capacity _,?_⟩
      intro i hi
      rw [D.fromTail_out hb.1,D.fromTail_out hh.1,hb.2 i hi,hh.2 i hi]
      simp only [move,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_zero]; ring
    exact fun v hv _ => ⟨hf _ _ hr hv,hf _ _ hv hr⟩

theorem rootLP_iff (h : D.Prescribed W a) (hr : r ∈ D.T W) :
    D.RootLP W a r ↔ D.partTest W a := by
  rw [D.partTest_iff h]
  refine ⟨D.of_rootLP h hr,fun ht => ?_⟩
  obtain ⟨u,_,ha,hf⟩ := D.binary_rootLP h hr ht
  exact ⟨_,D.binary_capacity u,ha,hf⟩

theorem flow_count (hr : r ∈ D.T W) :
    (((D.T W).erase r) ×ˢ (univ : Finset Bool)).card = 2 * ((D.T W).card - 1) := by
  rw [card_product,card_erase_of_mem hr,card_univ,Fintype.card_bool,mul_comm]
end PW.Net
