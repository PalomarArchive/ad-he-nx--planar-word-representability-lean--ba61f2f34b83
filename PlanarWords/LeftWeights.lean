module
public import PlanarWords.Shores

/-! Corollary 7 using ordinary real sums over the faces to the left. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {l : Darts V} {P : Surface V} {S : Faces} {b : RealVector}

theorem unique_left (p : Plane P G U) (t : SimpleCycle G U l) :
    ∃! S : Faces, S ⊆ P.faces ∧ List.Perm (P.rim G U S) l := by
  obtain ⟨S,hs,h⟩ := p.simple_shore t
  refine ⟨S,⟨hs,h⟩,?_⟩
  rintro T ⟨ht,k⟩
  exact p.same_shore ht hs (k.trans h.symm) (by
    intro he; have hh := k.length_eq; have := t.2.2; simp [he] at hh; omega)

theorem left_winding (h : List.Perm (P.rim G U S) l) :
    Winds P G U l (fun i => mark i S) := by
  intro x y e
  rw [← flux_perm h,flux_rim S e]
  rfl

omit [DecidableEq V] in
theorem left_evaluate (hs : S ⊆ P.faces) (b : RealVector) :
    evaluate P.faces b (fun i => mark i S) = total b S := by
  simp only [evaluate,total,mark,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,
    zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]

def LeftWeights (P : Surface V) (G : SimpleGraph V) (U : Finset V) (b : RealVector) :=
  total b P.faces = 0 ∧
  (∀ l, SimpleCycle G U l → ∀ S ⊆ P.faces, List.Perm (P.rim G U S) l →
    CycleBound G l (total b S)) ∧
  (∀ x y z, Tri G U x y z → ∀ S ⊆ P.faces, List.Perm (P.rim G U S) (triangle x y z) →
    |total b S| = 1)

theorem left_iff (p : Plane P G U) : FaceWeights P G U b ↔ LeftWeights P G U b := by
  constructor
  · rintro ⟨hb,hc,ht⟩
    refine ⟨hb,?_,?_⟩
    · intro l t S hs h
      rw [← left_evaluate hs]; exact hc _ t _ (left_winding h)
    · intro x y z t S hs h
      rw [← left_evaluate hs]; exact ht _ _ _ t _ (left_winding h)
  · rintro ⟨hb,hc,ht⟩
    have hh {l : Darts V} {S : Faces} (hs : S ⊆ P.faces) (h : List.Perm (P.rim G U S) l)
        {z : Vector} (hz : Winds P G U l z) : evaluate P.faces b z = total b S := by
      rw [← left_evaluate hs]
      exact eval_unique p hb (fun x y e => (hz x y e).symm.trans (left_winding h x y e))
    refine ⟨hb,?_,?_⟩
    · intro l t z hz
      obtain ⟨S,hs,h⟩ := p.simple_shore t
      rw [hh hs h hz]
      exact hc _ t S hs h
    · intro x y z t v hv
      have htri : SimpleCycle G U (triangle x y z) :=
        ⟨⟨_,t.walk⟩,by simp [verts,triangle,t.1.ne,t.2.1.ne,t.2.2.ne.symm],by simp [triangle]⟩
      obtain ⟨S,hs,h⟩ := p.simple_shore htri
      rw [hh hs h hv]; exact ht _ _ _ t S hs h

theorem Paper.corollary_seven [Fintype V] (p : Plane P G univ) :
    (∃ w : List V, G.WordRepresents w) ↔ ∃ b, LeftWeights P G univ b := by
  rw [← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents,PW.corollary_seven p]
  exact exists_congr (fun _ => left_iff p)
end PW

