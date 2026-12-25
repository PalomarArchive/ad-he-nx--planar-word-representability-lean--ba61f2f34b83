module
public import PlanarWords.Partition

/-! A spanning forest rooted at a prescribed set. We record the usual
tree property that arbitrary integral differences can be integrated. -/
@[expose] public section
namespace PW
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β] {U H : Finset α}
  {E : Finset β} {L R : β → α}

def Reaches (U H : Finset α) (E : Finset β) (L R : β → α) :=
  ∀ c : α → ℤ, (∀ e ∈ E, c (L e) = c (R e)) → (∀ v ∈ H, c v = 0) →
    ∀ v ∈ U, c v = 0

def Free (E : Finset β) (L R : β → α) :=
  ∀ d : β → ℤ, ∃ t : α → ℤ, ∀ e ∈ E, t (L e) - t (R e) = d e

private theorem grow {H : Finset α} (hl : ∀ e ∈ E, L e ∈ U) (hr : ∀ e ∈ E, R e ∈ U)
    (hs : H ⊆ U) (h : Reaches U H E L R) :
    ∃ B ⊆ E, B.card + H.card = U.card ∧
      (∀ e ∈ B, L e ∉ H ∨ R e ∉ H) ∧
      ∀ (d : β → ℤ) (z : α → ℤ), ∃ t : α → ℤ, (∀ v ∈ H, t v = z v) ∧
        ∀ e ∈ B, t (L e) - t (R e) = d e := by
  by_cases he : H = U
  · exact ⟨∅,empty_subset _,by simp [he],by simp,fun _ z => ⟨z,by simp⟩⟩
  have hc : ∃ e ∈ E, (L e ∈ H ∧ R e ∉ H) ∨ (L e ∉ H ∧ R e ∈ H) := by
    by_contra! hh
    let c (v : α) : ℤ := if v ∈ H then 0 else 1
    have hc : ∀ e ∈ E, c (L e) = c (R e) := by
      intro e hmem
      have := hh e hmem
      unfold c; split_ifs <;> grind
    apply he
    apply subset_antisymm hs
    intro v hv
    have := h c hc (by intro i hi; simp [c,hi]) v hv
    simpa [c] using this
  obtain ⟨e,he',hc⟩ := hc
  obtain ⟨v,hv,hn,hh⟩ : ∃ v ∈ U, v ∉ H ∧ (L e ∈ H ∧ R e = v ∨ L e = v ∧ R e ∈ H) := by
    rcases hc with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨_,hr e he',b,.inl ⟨a,rfl⟩⟩
    · exact ⟨_,hl e he',a,.inr ⟨rfl,b⟩⟩
  have hs' : insert v H ⊆ U := by fsets
  have h' : Reaches U (insert v H) E L R :=
    fun c hc' hz => h c hc' (fun i hi => hz i (mem_insert_of_mem hi))
  obtain ⟨B,hb,hsize,hmiss,ht⟩ := grow hl hr hs' h'
  have heB : e ∉ B := by intro hmem; have := hmiss e hmem; fsets
  refine ⟨insert e B,by fsets,?_,?_,?_⟩
  · rw [card_insert_of_notMem heB]
    rw [card_insert_of_notMem hn] at hsize
    omega
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · tauto
    have := hmiss j hj
    fsets
  · intro d z
    let a := if L e ∈ H then z (L e) - d e else z (R e) + d e
    obtain ⟨t,hz,hd⟩ := ht d (Function.update z v a)
    have htv : t v = a := by simpa using hz v (mem_insert_self _ _)
    have heq : ∀ i ∈ H, t i = z i := fun i hi => by
      rw [hz i (mem_insert_of_mem hi),Function.update_of_ne (by grind)]
    refine ⟨t,heq,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rcases hh with ⟨hh,hv⟩|⟨hv,hh⟩
      · rw [heq _ hh,hv,htv]; simp [a,hh]
      · rw [hv,htv,heq _ hh]; simp [a,hv,hn]
    · exact hd j hj
termination_by U.card - H.card
decreasing_by
  have := card_le_card hs'
  rw [card_insert_of_notMem hn] at *
  omega

theorem spanning (hl : ∀ e ∈ E, L e ∈ U) (hr : ∀ e ∈ E, R e ∈ U)
    (hs : H ⊆ U) (h : Reaches U H E L R) :
    ∃ B ⊆ E, B.card + H.card = U.card ∧ Free B L R := by
  obtain ⟨B,hb,hc,_,ht⟩ := grow hl hr hs h
  refine ⟨B,hb,hc,?_⟩
  intro d
  obtain ⟨t,_,he⟩ := ht d (fun _ => 0)
  exact ⟨t,he⟩

theorem free_of_connected {r : α} (hl : ∀ e ∈ E, L e ∈ U) (hr : ∀ e ∈ E, R e ∈ U)
    (hs : r ∈ U) (h : Reaches U {r} E L R) (size : E.card + 1 ≤ U.card) :
    Free E L R := by
  obtain ⟨B,hb,hc,ht⟩ := spanning hl hr (singleton_subset_iff.mpr hs) h
  have he := eq_of_subset_of_card_le hb (by rw [card_singleton] at hc; omega)
  rwa [← he]

omit [DecidableEq α] in
/-- A divergence-free flow supported on a forest vanishes. -/
theorem forest_zero {B : Finset β} (_hs : B ⊆ E) (h : Free B L R) (f : β → ℤ)
    (hz : ∀ e ∈ E \ B, f e = 0)
    (orth : ∀ t : α → ℤ, ∑ e ∈ E, f e * (t (L e) - t (R e)) = 0) :
    ∀ e ∈ E, f e = 0 := by
  intro a ha
  obtain ⟨t,ht⟩ := h (fun e => if e = a then 1 else 0)
  by_cases hb : a ∈ B
  · have hh := orth t
    rw [sum_eq_single a] at hh
    · simpa [ht a hb] using hh
    · intro e he hne
      by_cases h : e ∈ B
      · simp [ht e h,hne]
      · simp [hz e (mem_sdiff.mpr ⟨he,h⟩)]
    · simp [ha]
  exact hz a (mem_sdiff.mpr ⟨ha,hb⟩)
end PW

