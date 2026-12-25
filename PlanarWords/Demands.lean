module
public import PlanarWords.Terminal
public import PlanarWords.Partitions

/-! The exact directional demands h(S) used in equations (3) and (4). -/
@[expose] public section
noncomputable section
namespace PW
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {S : Faces} {w : Weight V}

def Shore (F S : Faces) := S ⊆ F ∧ S ≠ ∅ ∧ S ≠ F
def light (F W S : Faces) := ∃ i ∈ W, S = {i} ∨ F \ S = {i}
def need (F W S : Faces) : ℤ := if light F W S then 1 else 2

theorem Shore.compl {F : Faces} (h : Shore F S) : Shore F (F \ S) := by
  obtain ⟨hs,hn,hp⟩ := h
  refine ⟨sdiff_subset,fun he => hp (Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp he)),?_⟩
  intro he
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
  have hh : i ∈ F \ S := by rw [he]; exact hs hi
  exact (mem_sdiff.mp hh).2 hi

theorem need_compl {F W : Faces} (hs : S ⊆ F) : need F W (F \ S) = need F W S := by
  have hh : F \ (F \ S) = S := by fsets
  simp only [need,light,hh,or_comm]
  split_ifs <;> grind

namespace Terminal
variable (h : Terminal P G U)
include h

omit [Fintype V] in
theorem light_iff (hs : Shore P.faces S) :
    light P.faces (P.W G U) S ↔ (P.rim G U S).length ≤ 3 := by
  constructor
  · rintro ⟨i,hi,he|he⟩
    · rw [he,(mem_W.mp hi).2]
    · have hh := (rim_compl h.plane S).length_eq
      rw [he,List.length_map,(mem_W.mp hi).2] at hh
      omega
  · intro hl
    have hn := h.plane.nonempty hs.1 hs.2.1 hs.2.2
    obtain ⟨x,y,z,t,hp⟩ := small_cut (h.plane.balance S) hn hl
    rcases h.facial x y z t with ⟨i,hi,he⟩|⟨i,hi,he⟩
    · exact ⟨i,mem_W.mpr ⟨hi,he.length_eq⟩,.inl (h.plane.same_shore hs.1
        (singleton_subset_iff.mpr hi) (hp.trans he.symm) hn)⟩
    · have hn' := h.plane.nonempty hs.compl.1 hs.compl.2.1 hs.compl.2.2
      exact ⟨i,mem_W.mpr ⟨hi,he.length_eq⟩,.inr (h.plane.same_shore hs.compl.1
        (singleton_subset_iff.mpr hi) ((reverse_rim h.plane hp).trans he.symm) hn')⟩

omit [Fintype V] in
theorem enough_iff (hs : Shore P.faces S) (c : ℤ) :
    Net.Enough (P.rim G U S).length c ↔ need P.faces (P.W G U) S ≤ c := by
  have hh := List.length_pos_iff.mpr (h.plane.nonempty hs.1 hs.2.1 hs.2.2)
  unfold Net.Enough need
  simp only [h.light_iff hs]
  split <;> omega

omit [Fintype V] in
/-- Lemma 4. The number of reverse darts on the boundary is the number
entering the shore. Applying it to the complement counts the other direction. -/
theorem lemma_four (o : Orient G U w) : Good G U w ↔
    ∀ S, Shore P.faces S →
      need P.faces (P.W G U) S ≤ wt w (P.rim G U S) ∧
      need P.faces (P.W G U) S ≤ wt w (P.rim G U (P.faces \ S)) := by
  rw [h.plane.good_iff o h.noFour]
  constructor
  · intro hc S hs
    exact ⟨(h.enough_iff hs _).mp (hc S hs.1),by
      rw [← need_compl hs.1]; exact (h.enough_iff hs.compl _).mp (hc _ sdiff_subset)⟩
  · intro hc S hs
    by_cases hn : S = ∅
    · subst S; simp [Surface.rim,Net.Enough]
    by_cases hp : S = P.faces
    · have he : P.rim G U S = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e hh
        obtain ⟨h',_,h₁⟩ := P.mem_rim.mp hh
        exact h₁ (by rw [hp]; exact h.plane.incident h'.flip)
      simp [he,Net.Enough]
    exact (h.enough_iff ⟨hs,hn,hp⟩ _).mpr (hc _ ⟨hs,hn,hp⟩).1

theorem mixed_need (hs : Shore P.faces S) (hm : h.plane.net.Mixed (P.W G U) S) :
    need P.faces (P.W G U) S = 2 := by
  have hh := h.mixed_length hs.1 hm
  simp only [need,h.light_iff hs]
  split <;> omega

theorem enough_net (hs : Shore P.faces S) (c : ℤ) :
    Net.Enough (h.plane.net.size S) c ↔ need P.faces (P.W G U) S ≤ c := by
  rw [← h.plane.rim_size]; exact h.enough_iff hs c

theorem lemma_five {a : Vector} (ha : h.plane.net.Prescribed (P.W G U) a)
    (hs : Shore P.faces S) (hw : S ⊆ P.W G U) :
    let N := h.plane.net
    let k := need P.faces (P.W G U) S
    N.m - N.g (P.faces \ S) + k ≤ mass a S ∧ mass a S ≤ N.g S - k := by
  dsimp only
  have hh := h.plane.net.pure ha hw
  change _ ∧ h.plane.net.size S ≤
    3 * (h.plane.net.g (P.faces \ S) - (h.plane.net.m - mass a S)) at hh
  have := h.plane.net.nonnegSize S
  have lo := (h.enough_net hs (h.plane.net.g (P.faces \ S) -
    (h.plane.net.m - mass a S))).mp ⟨by omega,.inr hh.2⟩
  have up := (h.enough_net hs (h.plane.net.g S - mass a S)).mp ⟨by omega,.inr hh.1⟩
  omega
end Terminal
end PW

