module
public import PlanarWords.Paper
public import PlanarWords.Restriction

/-!
# Near-triangulations

Contraction along a clique separator of at most three vertices creates
no additional nontriangular faces. Any merged boundary made entirely
from old triangles is either unchanged or supported on the separator.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U A B C : Finset V}
  {P : Surface V} {S : Faces} {i : ℕ} {σ : Signs V}

omit [Fintype V] in
theorem rim_of_three (hc : C.card ≤ 3)
    (hs : ∀ x y, (x,y) ∈ P.rim G U S → x ∈ C ∧ y ∈ C) :
    (P.rim G U S).length ≤ 3 := by
  let R := (P.rim G U S).toFinset
  have hd : Disjoint R (R.image Prod.swap) := by
    rw [disjoint_left]
    intro d h₁ h₂
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp h₂
    exact P.no_reverse (List.mem_toFinset.mp h) (List.mem_toFinset.mp h₁)
  have he : R ∪ R.image Prod.swap ⊆ C.offDiag := by
    have hh (e : V × V) (h : e ∈ R) : e ∈ C.offDiag := by
      have hh := List.mem_toFinset.mp h
      obtain ⟨h₁,h₂⟩ := hs e.1 e.2 hh
      exact mem_offDiag.mpr ⟨h₁,h₂,(P.mem_rim.mp hh).1.ne⟩
    intro e h
    rcases mem_union.mp h with h|h
    · exact hh e h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp (hh e he)
      exact mem_offDiag.mpr ⟨h₂,h₁,h₃.symm⟩
  have h := card_le_card he
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,
    offDiag_card] at h
  have hf : R.card = (P.rim G U S).length := List.toFinset_card_of_nodup (P.nodup _ _ _)
  have h'' : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
  rcases h'' with e|e|e|e <;> rw [e] at h <;> omega

def Near (P : Surface V) (G : SimpleGraph V) (U : Finset V) :=
  (P.faces \ P.W G U).card ≤ 1

def Respects (P : Surface V) (G : SimpleGraph V) (U A : Finset V) (q : ℕ → ℕ) :=
  ∀ z : Vector, (∀ x y, Edge G U x y → ¬ Edge G A x y →
    z (P.left x y) = z (P.left y x)) → ∀ i, z (q i) = z i

omit [Fintype V] [DecidableEq V] in
theorem Respects.unchanged {q : ℕ → ℕ} (h : Respects P G U A q) (ha : A ⊆ U)
    (hr : ∀ e ∈ P.rim G U {i}, Edge G A e.1 e.2) :
    (P.merged q).rim G A {q i} = P.rim G U {i} := by
  have hv : ∀ j, mark (q j) {i} = mark j {i} := by
    apply h (fun j => mark j {i})
    intro x y e hn
    have he : P.left x y = i ↔ P.left y x = i := by
      constructor
      · intro hh
        by_contra ht
        exact hn (hr (x,y) (by simp [e,hh,ht]))
      · intro hh
        by_contra ht
        exact hn (hr (y,x) (by simp [e.flip,hh,ht])).flip
    simp [mark,he]
  have hi : q i = i := by
    have := hv i; simp [mark] at this; grind
  have iff' (j : ℕ) : q j = q i ↔ j = i := by
    have := hv j; rw [hi]; unfold mark at this; simp only [mem_singleton] at this; grind
  unfold Surface.rim
  congr 1
  ext e
  simp only [mem_filter,mem_darts,mem_singleton,Surface.merged,iff']
  constructor
  · exact fun ⟨e,hl,h'⟩ => ⟨e.up ha,hl,h'⟩
  · exact fun ⟨e',hl,h'⟩ => ⟨hr _ (P.mem_rim.mpr ⟨e',by simpa using hl,by simpa using h'⟩),hl,h'⟩

omit [Fintype V] in
theorem Split.retain (s : Split G U A B) (p : Plane P G U) (hi : i ∈ P.W G U)
    {x y : V} (he : (x,y) ∈ P.rim G U {i}) (hx : x ∉ B ∨ y ∉ B) :
    ∀ e ∈ P.rim G U {i}, Edge G A e.1 e.2 := by
  obtain ⟨z,t,h⟩ := face_on_edge p hi he
  have ha : Edge G A x y := (s.edges t.1).resolve_right
      (fun b => hx.elim (fun h => h b.src) (fun h => h b.dst))
  have hz : z ∈ A := by
    rcases hx with hx|hy
    · exact ((s.edges t.2.2).resolve_right (fun b => hx b.dst)).src
    · exact ((s.edges t.2.1).resolve_right (fun b => hy b.src)).dst
  intro e he'
  have := h.subset he'
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at this
  rcases this with rfl|rfl|rfl
  · exact ha
  · exact ⟨ha.dst,hz,t.2.1.adj⟩
  · exact ⟨hz,ha.src,t.2.2.adj⟩

omit [Fintype V] in
theorem Near.restrict (h : Near P G U) (p : Plane P G U) (s : Split G U A B)
    (hs : (A ∩ B).card ≤ 3) : ∃ Q, Plane Q G A ∧ Near Q G A := by
  obtain ⟨q,hq,p'⟩ := p.contract s.left
  let Q := P.merged q
  refine ⟨Q,p',?_⟩
  by_cases hn : Q.faces.card ≤ 1
  · exact (card_le_card sdiff_subset).trans hn
  have hh : Q.faces \ Q.W G A ⊆ (P.faces \ P.W G U).image q := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    by_contra he
    have hn' : Q.rim G A {j} ≠ [] := by
      apply p'.nonempty (singleton_subset_iff.mpr hj) (singleton_nonempty _).ne_empty
      intro h; exact hn (by rw [← h,card_singleton])
    have short : (Q.rim G A {j}).length ≤ 3 := by
      apply rim_of_three hs
      intro x y hd
      obtain ⟨e,hl,hr⟩ := Q.mem_rim.mp hd
      have hjq : q (P.left x y) = j := mem_singleton.mp hl
      have hi : P.left x y ∈ P.W G U := by
        by_contra h'
        exact he (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨p.incident (e.up s.left),h'⟩,hjq⟩)
      have hd' : (x,y) ∈ P.rim G U {P.left x y} := by
        refine P.mem_rim.mpr ⟨e.up s.left,mem_singleton_self _,?_⟩
        intro h'
        apply hr
        exact mem_singleton.mpr (show q (P.left y x) = j by rw [mem_singleton.mp h',hjq])
      have both : x ∈ B ∧ y ∈ B := by
        by_contra! h'
        have hh := Respects.unchanged hq s.left
          (s.retain p hi hd' (by tauto))
        rw [hjq] at hh
        exact hj' (mem_W.mpr ⟨hj,by rw [show Q.rim G A {j} = _ from hh]; exact (mem_W.mp hi).2⟩)
      exact ⟨mem_inter.mpr ⟨e.src,both.1⟩,mem_inter.mpr ⟨e.dst,both.2⟩⟩
    obtain ⟨_,_,_,_,hh⟩ := small_cut (p'.balance {j}) hn' short
    exact hj' (mem_W.mpr ⟨hj,hh.length_eq⟩)
  exact (card_le_card hh).trans (card_image_le.trans h)
end PW

