module
public import PlanarWords.Separators
public import PlanarWords.Triangle

/-! A three-cycle has a shore. If neither side is a single face, the
two open sides give a clique separator. -/
@[expose] public section
noncomputable section
namespace PW
open List
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U C : Finset V}
  {P : Surface V} {x y z a b : V} {S : Faces}

theorem tri_clique (h : Tri G U x y z) : Clique G {x,y,z} := by
  have := h.1.adj
  have := h.2.1.adj
  have := h.2.2.adj
  intro u v hu hv hne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  grind [SimpleGraph.Adj.symm]

theorem Plane.triangle_shore (p : Plane P G U) (t : Tri G U x y z) :
    ∃ S ⊆ P.faces, P.rim G U S ~ triangle x y z := by
  obtain ⟨f,hf⟩ := p.winding _ t.walk.legal t.walk.balanced
  let S := P.faces.filter (fun i => f (P.left y x) < f i)
  have he : f (P.left y x) < f (P.left x y) := by
    have hh := hf x y t.1
    have hh' : (y,x) ∉ triangle x y z := by
      simp [triangle,t.1.ne.symm,t.2.2.ne.symm,t.2.1.ne]
    have hm : 0 < (triangle x y z).count (x,y) := count_pos_iff.mpr (by simp [triangle])
    rw [flux,count_eq_zero.mpr hh'] at hh; omega
  have hi : (x,y) ∈ P.rim G U S :=
    P.mem_rim.mpr ⟨t.1,Finset.mem_filter.mpr ⟨p.incident t.1,he⟩,by simp [S]⟩
  have hs : P.rim G U S <+~ triangle x y z := by
    apply (P.nodup _ _ _).subperm
    rintro ⟨u,v⟩ hv
    obtain ⟨e,h₁,h₂⟩ := P.mem_rim.mp hv
    have ha : f (P.left y x) < f (P.left u v) := (Finset.mem_filter.mp h₁).2
    have hb : ¬ f (P.left y x) < f (P.left v u) :=
      fun h => h₂ (Finset.mem_filter.mpr ⟨p.incident e.flip,h⟩)
    have hh := hf u v e
    rw [flux] at hh
    exact count_pos_iff.mp (by omega)
  obtain ⟨u,v,w,_,hp⟩ := small_cut (p.balance S) (ne_nil_of_mem hi) hs.length_le
  exact ⟨S,Finset.filter_subset _ _,hs.perm_of_length_le hp.length_eq.symm.le⟩

private theorem monochrome (p : Plane P G U) (h : Atom G U) (hc : C ⊆ U)
    (cl : Clique G C) (sz : C.card ≤ 3) (z : Vector)
    (hoff : ∀ a b, Edge G U a b → a ∉ C → z (P.left a b) = z (P.left b a)) :
    ∀ a b x y, Edge G U a b → Edge G U x y → a ∉ C → x ∉ C →
      z (P.left a b) = z (P.left x y) := by
  have same : ∀ a, a ∉ C → ∀ b y, Edge G U a b → Edge G U a y →
      z (P.left a b) = z (P.left a y) :=
    fun a ha => p.link a z (fun b e => hoff a b e ha)
  intro a b x y e f ha hx
  obtain ⟨l,q⟩ := h C hc cl sz a (Finset.mem_sdiff.mpr ⟨e.src,ha⟩)
    x (Finset.mem_sdiff.mpr ⟨f.src,hx⟩)
  clear h
  induction q generalizing b with
  | nil => exact same _ ha _ _ e f
  | @cons a v x l r _ ih =>
    have hv := (Finset.mem_sdiff.mp r.dst).2
    have r' := r.up (Finset.sdiff_subset : U \ C ⊆ U)
    exact (same a ha _ _ e r').trans ((hoff _ _ r' ha).trans (ih a r'.flip f hv hx))

theorem sideFace (p : Plane P G U) (hs : S ⊆ P.faces)
    (hp : P.rim G U S ~ triangle x y z)
    (he : ∀ a b, Edge G U a b → P.left a b ∈ S → P.left b a ∉ S) :
    Facial P G U x y z := by
  have hx : (x,y) ∈ P.rim G U S := hp.symm.subset (by simp [triangle])
  obtain ⟨e,hl,hr⟩ := P.mem_rim.mp hx
  have h₁ : (x,y) ∈ P.rim G U {P.left x y} := by
    apply P.mem_rim.mpr
    exact ⟨e,by simp,fun hh => hr ((Finset.mem_singleton.mp hh).symm ▸ hl)⟩
  have h₂ : P.rim G U {P.left x y} <+~ P.rim G U S := by
    apply (P.nodup _ _ _).subperm
    rintro ⟨u,v⟩ hh
    obtain ⟨f,hf,_⟩ := P.mem_rim.mp hh
    have hm : P.left u v ∈ S := by rw [Finset.mem_singleton.mp hf]; exact hl
    exact P.mem_rim.mpr ⟨f,hm,he u v f hm⟩
  have h₃ := hp.length_eq
  obtain ⟨a,b,c,_,hb⟩ := small_cut (p.balance _) (ne_nil_of_mem h₁)
    (h₂.length_le.trans h₃.le)
  exact ⟨_,hs hl,(h₂.perm_of_length_le (h₃.trans hb.length_eq.symm).le).trans hp⟩

theorem onTriangle (_t : Tri G U x y z) (e : Edge G U a b)
    (ha : a ∈ ({x,y,z} : Finset V)) (hb : b ∈ ({x,y,z} : Finset V)) :
    (a,b) ∈ triangle x y z ∨ (b,a) ∈ triangle x y z := by
  have := e.ne
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  simp only [triangle,mem_cons,not_mem_nil,Prod.mk.injEq]
  grind

theorem Atom.facial (h : Atom G U) (p : Plane P G U) (x y z : V) (t : Tri G U x y z) :
    Facial P G U x y z ∨ Facial P G U y x z := by
  obtain ⟨S,hs,hp⟩ := p.triangle_shore t
  let C := ({x,y,z} : Finset V)
  have hc : C ⊆ U := by
    have := t.1.src
    have := t.1.dst
    have := t.2.1.dst
    unfold C; fsets
  have outside : ∀ u v, Edge G U u v → u ∉ C →
      (P.left u v ∈ S ↔ P.left v u ∈ S) := by
    intro u v e hu
    have h₁ : (u,v) ∉ P.rim G U S := by
      intro hh; have := hp.subset hh
      simp [triangle] at this
      unfold C at hu; fsets
    have h₂ : (v,u) ∉ P.rim G U S := by
      intro hh; have := hp.subset hh
      simp [triangle] at this
      unfold C at hu; fsets
    simp [e,e.flip] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have privateEnd : ∀ u v, Edge G U u v → (P.left u v ∈ S ↔ P.left v u ∈ S) →
      u ∉ C ∨ v ∉ C := by
    intro u v e he
    by_contra! hh
    rcases onTriangle t e hh.1 hh.2 with m|m
    · obtain ⟨_,hu,hv⟩ := P.mem_rim.mp (hp.symm.subset m)
      exact hv (he.mp hu)
    · obtain ⟨_,hv,hu⟩ := P.mem_rim.mp (hp.symm.subset m)
      exact hu (he.mpr hv)
  have uniform := monochrome p h hc (tri_clique t) Finset.card_le_three (fun i => mark i S)
    (fun u v e hu => by simp [mark,outside u v e hu])
  by_cases hh : ∀ a b, Edge G U a b → P.left a b ∈ S → P.left b a ∉ S
  · exact .inl (sideFace p hs hp hh)
  push Not at hh
  obtain ⟨a,b,e,ha,hb⟩ := hh
  have h₁ : ∃ a b, Edge G U a b ∧ a ∉ C ∧ P.left a b ∈ S := by
    rcases privateEnd a b e (by simp [ha,hb]) with h₁|h₁
    · exact ⟨a,b,e,h₁,ha⟩
    · exact ⟨b,a,e.flip,h₁,hb⟩
  obtain ⟨u,v,f,hu,hv⟩ := h₁
  right
  apply sideFace p Finset.sdiff_subset (reverse_rim p hp)
  intro i j g hi hj
  have h₂ := (Finset.mem_sdiff.mp hi).2
  have h₃ := (Finset.mem_sdiff.mp hj).2
  rcases privateEnd i j g (by simp [h₂,h₃]) with h'|h'
  · have := uniform u v i j f g hu h'
    simp [mark,hv,h₂] at this
  · have := uniform u v j i f g.flip hu h'
    simp [mark,hv,h₃] at this
end PW

