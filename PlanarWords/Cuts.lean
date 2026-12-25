module
public import PlanarWords.Sphere

/-! A nonempty circulation contains a backtrack or the entire oriented
boundary of a level set of its winding function. Removing this summand
and iterating proves the required form of cycle–cut duality. -/
@[expose] public section
namespace PW
open List Net
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {l : Darts V} {P : Surface V} {w : Weight V}

def CutRule (P : Surface V) (G : SimpleGraph V) (U : Finset V) (w : Weight V) :=
  ∀ S ⊆ P.faces, Enough (P.rim G U S).length (wt w (P.rim G U S))

private theorem firstPiece (p : Plane P G U) (o : Orient G U w) (hc : CutRule P G U w)
    (hl : Legal G U l) (hb : Balanced l) (hn : l ≠ []) :
    ∃ k, k <+~ l ∧ k ≠ [] ∧ Balanced k ∧ Enough k.length (wt w k) := by
  obtain ⟨⟨a,b⟩,he⟩ := List.exists_mem_of_ne_nil _ hn
  have e : Edge G U a b := hl _ he
  by_cases hr : (b,a) ∈ l
  · have hk : [(a,b),(b,a)] <+~ l := by
      apply Nodup.subperm
      · simp [e.ne]
      · simp [he,hr]
    have h := o.rev e
    refine ⟨_,hk,by simp,(Walk.cons e (Walk.one e.flip)).balanced,?_⟩
    simp [Enough,h]
  obtain ⟨z,hz⟩ := p.winding l hl hb
  let S := P.faces.filter (fun i => z (P.left b a) < z i)
  have he' : z (P.left b a) < z (P.left a b) := by
    have hh := hz a b e
    have hi := count_pos_iff.mpr he
    rw [flux,count_eq_zero.mpr hr] at hh
    omega
  have hi : (a,b) ∈ P.rim G U S := by
    rw [P.mem_rim]
    exact ⟨e,Finset.mem_filter.mpr ⟨p.incident e,he'⟩,
      by simp [S]⟩
  refine ⟨P.rim G U S,(P.nodup _ _ _).subperm ?_,ne_nil_of_mem hi,
    p.balance S,hc S (Finset.filter_subset _ _)⟩
  rintro ⟨x,y⟩ h
  obtain ⟨ex,hx,hy⟩ := P.mem_rim.mp h
  have h₁ : z (P.left b a) < z (P.left x y) := (Finset.mem_filter.mp hx).2
  have h₂ : ¬ z (P.left b a) < z (P.left y x) :=
    fun ht => hy (Finset.mem_filter.mpr ⟨p.incident ex.flip,ht⟩)
  have hh := hz x y ex
  rw [flux] at hh
  exact count_pos_iff.mp (by omega)

theorem Plane.circulation (p : Plane P G U) (o : Orient G U w) (hc : CutRule P G U w)
    (l : Darts V) (hl : Legal G U l) (hb : Balanced l) : Enough l.length (wt w l) := by
  by_cases hn : l = []
  · simp [hn,Enough]
  obtain ⟨k,hk,hne,bal,hc'⟩ := firstPiece p o hc hl hb hn
  obtain ⟨m,hm⟩ := removePart hk
  have hh := p.circulation o hc m (hl.rest hm) (hb.rest hm bal)
  rw [hm.length_eq,length_append,wt_perm hm,wt_append]
  unfold Enough at *
  omega
termination_by l.length
decreasing_by rw [hm.length_eq,length_append]; have := length_pos_iff.mpr hne; omega

theorem Plane.good_iff (p : Plane P G U) (o : Orient G U w) (h : NoFour G U) :
    Good G U w ↔ CutRule P G U w :=
  ⟨fun hw S _ => hw.balanced h (P.legal _ _ _) (p.balance S),
   fun hc => good_of_balanced o (p.circulation o hc)⟩
end PW

