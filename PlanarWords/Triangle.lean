module
public import PlanarWords.Dual

/-! Small dual cuts and the two readings of a facial triangle. -/
@[expose] public section
noncomputable section
namespace PW
open List
variable {V : Type} {G : SimpleGraph V} {U : Finset V} {P : Surface V}
  {l : Darts V} {x y z : V} {S : Faces} {i : ℕ}

def triangle (x y z : V) : Darts V := [(x,y),(y,z),(z,x)]

theorem Tri.walk (h : Tri G U x y z) : Walk G U x x (triangle x y z) :=
  .cons h.1 (.cons h.2.1 (.one h.2.2))

theorem wt_triangle (w : Weight V) (x y z : V) : wt w (triangle x y z) = turn w x y z := by
  simp [triangle,turn,add_assoc]

theorem triangle_rot (x y z : V) : triangle x y z ~ triangle y z x := by
  exact perm_append_comm (l₁ := [(x,y)]) (l₂ := [(y,z),(z,x)])

def Facial (P : Surface V) (G : SimpleGraph V) (U : Finset V) (x y z : V) :=
  ∃ i ∈ P.faces, P.rim G U {i} ~ triangle x y z

def Surface.W (P : Surface V) (G : SimpleGraph V) (U : Finset V) :=
  P.faces.filter fun i => (P.rim G U {i}).length = 3

theorem mem_W : i ∈ P.W G U ↔ i ∈ P.faces ∧ (P.rim G U {i}).length = 3 :=
  Finset.mem_filter

theorem small_cut [DecidableEq V] (hb : Balanced (P.rim G U S)) (hn : P.rim G U S ≠ [])
    (hl : (P.rim G U S).length ≤ 3) :
    ∃ a b c, Tri G U a b c ∧ P.rim G U S ~ triangle a b c := by
  obtain ⟨x,k,m,hk,hne,hp⟩ := extractClosed (P.legal G U S) hb hn
  have hh := hp.length_eq
  rw [length_append] at hh
  cases hk with
  | nil => contradiction
  | @cons a b _ _ ab p =>
    cases p with
    | nil => exact (ab.ne rfl).elim
    | @cons _ c _ t bc q =>
      cases q with
      | nil =>
        have hi : (x,b) ∈ P.rim G U S := hp.symm.subset (by simp)
        exact (P.no_reverse hi (hp.symm.subset (by simp))).elim
      | @cons _ d _ t cd r =>
        simp only [length_cons] at hh
        have ht : t = [] := length_eq_zero_iff.mp (by omega)
        have hm : m = [] := length_eq_zero_iff.mp (by omega)
        subst t m
        cases r
        exact ⟨x,b,c,⟨ab,bc,cd⟩,hp⟩

theorem face_triangle [DecidableEq V] (p : Plane P G U) (hi : i ∈ P.W G U) :
    ∃ a b c, Tri G U a b c ∧ P.rim G U {i} ~ triangle a b c := by
  have hh := (mem_W.mp hi).2
  exact small_cut (p.balance _) (by intro h; simp [h] at hh) hh.le

theorem face_on_edge [DecidableEq V] (p : Plane P G U) (hi : i ∈ P.W G U)
    (he : (x,y) ∈ P.rim G U {i}) :
    ∃ z, Tri G U x y z ∧ P.rim G U {i} ~ triangle x y z := by
  obtain ⟨a,b,c,ht,hp⟩ := face_triangle p hi
  have hh := hp.subset he
  simp only [triangle,mem_cons,Prod.mk.injEq,not_mem_nil,or_false] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,ht,hp⟩
  · exact ⟨_,ht.rot,hp.trans (triangle_rot _ _ _)⟩
  · exact ⟨_,ht.rot.rot,(hp.trans (triangle_rot _ _ _)).trans (triangle_rot _ _ _)⟩

variable [DecidableEq V]

theorem rim_compl (p : Plane P G U) (S : Faces) :
    P.rim G U (P.faces \ S) ~ (P.rim G U S).map Prod.swap := by
  apply (List.perm_ext_iff_of_nodup (P.nodup _ _ _) ((P.nodup _ _ _).map Prod.swap_injective)).mpr
  rintro ⟨u,v⟩
  constructor
  · intro hm
    obtain ⟨e,h₁,h₂⟩ := P.mem_rim.mp hm
    refine mem_map.mpr ⟨(v,u),?_,rfl⟩
    rw [P.mem_rim]
    exact ⟨e.flip,by
      by_contra hn
      exact h₂ (Finset.mem_sdiff.mpr ⟨p.incident e.flip,hn⟩),(Finset.mem_sdiff.mp h₁).2⟩
  · intro hm
    obtain ⟨⟨a,b⟩,h,eq⟩ := mem_map.mp hm
    simp only [Prod.swap,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨e,h₁,h₂⟩ := P.mem_rim.mp h
    exact P.mem_rim.mpr ⟨e.flip,Finset.mem_sdiff.mpr ⟨p.incident e.flip,h₂⟩,
      fun h => (Finset.mem_sdiff.mp h).2 h₁⟩

theorem reverse_rim (p : Plane P G U) (h : P.rim G U S ~ triangle x y z) :
    P.rim G U (P.faces \ S) ~ triangle y x z := by
  exact (rim_compl p S).trans ((h.map Prod.swap).trans (.cons _ (.swap _ _ _)))

/-- A nonexempt terminal piece has no bridges, no four-clique and
every three-cycle bounds a face, in one of the two directions. -/
structure Terminal (P : Surface V) (G : SimpleGraph V) (U : Finset V) : Prop where
  plane : Plane P G U
  noLoop : ∀ x y, Edge G U x y → P.left x y ≠ P.left y x
  noFour : NoFour G U
  facial : ∀ x y z, Tri G U x y z → Facial P G U x y z ∨ Facial P G U y x z

theorem Terminal.mixed_length [Fintype V] (h : Terminal P G U)
    (hs : S ⊆ P.faces) (hm : h.plane.net.Mixed (P.W G U) S) :
    4 ≤ (P.rim G U S).length := by
  let T := P.faces \ P.W G U
  change S ∩ T ≠ ∅ ∧ S ∩ T ≠ T at hm
  have hn := h.plane.nonempty hs (by intro he; simp [he] at hm) (by
    intro he
    apply hm.2
    rw [he]; unfold T; fsets)
  by_contra! hlt
  obtain ⟨a,b,c,t,he⟩ := small_cut (h.plane.balance S) hn (by omega)
  rcases h.facial a b c t with ⟨i,hi,hh⟩|⟨i,hi,hh⟩
  · have hs' := h.plane.same_shore hs (Finset.singleton_subset_iff.mpr hi) (he.trans hh.symm) hn
    have hw : i ∈ P.W G U := mem_W.mpr ⟨hi,hh.length_eq⟩
    apply hm.1
    rw [hs']; unfold T; fsets
  · have hr := reverse_rim h.plane he
    have hn' : P.rim G U (P.faces \ S) ≠ [] := by
      intro hx; have := hr.length_eq; simp [triangle,hx] at this
    have hs' := h.plane.same_shore Finset.sdiff_subset (Finset.singleton_subset_iff.mpr hi)
      (hr.trans hh.symm) hn'
    have hw : i ∈ P.W G U := mem_W.mpr ⟨hi,hh.length_eq⟩
    apply hm.2
    ext x; have := Finset.ext_iff.mp hs' x
    unfold T; fsets
end PW

