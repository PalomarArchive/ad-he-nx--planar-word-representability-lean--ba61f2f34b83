module
public import PlanarWords.Characterization
public import PlanarWords.Facial

/-! The terminal pieces exist for any sphere map. If the remaining
graph has a K₄, each of its edges already has two triangular faces.
Dual connectedness leaves no room for any other incident edges. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U C : Finset V} {P : Surface V}
  {a b x y : V}

omit [DecidableEq V] in
private theorem face_unique (t : Tri G U a b x) (t' : Tri G U a b y)
    (hx : Facial P G U a b x) (hy : Facial P G U a b y) : x = y := by
  obtain ⟨i,_,hi⟩ := hx
  obtain ⟨j,_,hj⟩ := hy
  have ha := (P.mem_rim.mp (hi.symm.subset (show (a,b) ∈ triangle a b x by simp [triangle]))).2.1
  have hb := (P.mem_rim.mp (hj.symm.subset (show (a,b) ∈ triangle a b y by simp [triangle]))).2.1
  have hij := (mem_singleton.mp ha).symm.trans (mem_singleton.mp hb)
  subst j
  have hm := (hi.symm.trans hj).subset (show (b,x) ∈ triangle a b x by simp [triangle])
  simp [triangle,t.1.ne.symm,t'.2.1.ne] at hm
  exact hm

private def Interior (P : Surface V) (G : SimpleGraph V) (U C : Finset V) (i : ℕ) :=
  ∀ a b, Edge G U a b → P.left a b = i → a ∈ C ∧ b ∈ C

private theorem interior_iff
    (loop : ∀ a b, Edge G U a b → P.left a b ≠ P.left b a)
    (fac : ∀ a b x, Tri G U a b x → Facial P G U a b x ∨ Facial P G U b a x)
    (hc : C ⊆ U) (hcl : Clique G C) (hs : C.card = 4) (e : Edge G U a b) :
    Interior P G U C (P.left a b) ↔ a ∈ C ∧ b ∈ C := by
  refine ⟨fun hi => hi a b e rfl,?_⟩
  rintro ⟨ha,hb⟩
  have hcard : 1 < ((C.erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨e.ne.symm,hb⟩),card_erase_of_mem ha,hs]
    decide
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hcard
  have tri : ∀ t ∈ (C.erase a).erase b, Tri G U a b t := by
    intro t ht
    simp only [mem_erase] at ht
    exact ⟨e,⟨e.dst,hc ht.2.2,hcl hb ht.2.2 ht.1.symm⟩,
      ⟨hc ht.2.2,e.src,hcl ht.2.2 ha ht.2.1⟩⟩
  have hh : ∃ t ∈ C, Facial P G U a b t := by
    rcases fac a b x (tri x hx) with h₁|h₁
    · exact ⟨x,(mem_erase.mp (mem_erase.mp hx).2).2,h₁⟩
    rcases fac a b y (tri y hy) with h₂|h₂
    · exact ⟨y,(mem_erase.mp (mem_erase.mp hy).2).2,h₂⟩
    exact (hxy (face_unique (tri x hx).rev (tri y hy).rev h₁ h₂)).elim
  obtain ⟨c,hc',i,_,hi⟩ := hh
  have eq : P.left a b = i :=
    mem_singleton.mp (P.mem_rim.mp (hi.symm.subset (show (a,b) ∈ triangle a b c by simp [triangle]))).2.1
  intro u v f hv
  have hf := loop u v f
  have hm : (u,v) ∈ P.rim G U {i} := by
    rw [P.mem_rim]
    exact ⟨f,mem_singleton.mpr (hv.trans eq),fun he => hf ((hv.trans eq).trans (mem_singleton.mp he).symm)⟩
  have ht := hi.subset hm
  simp [triangle] at ht
  grind

theorem Plane.noFour_of_facial (p : Plane P G U) (hn : ¬Small G U)
    (paths : ∀ x ∈ U, ∀ y ∈ U, ∃ l, Walk G U x y l)
    (loop : ∀ a b, Edge G U a b → P.left a b ≠ P.left b a)
    (fac : ∀ a b x, Tri G U a b x → Facial P G U a b x ∨ Facial P G U b a x) :
    NoFour G U := by
  classical
  intro x y z t hz ht had
  let C := ({x,y,z,t} : Finset V)
  have hc : C ⊆ U := by
    have := hz.1.src
    have := hz.1.dst
    have := hz.2.1.dst
    have := ht.2.1.dst
    unfold C; fsets
  have hcl : Clique G C := by
    have := hz.1.adj
    have := hz.2.1.adj
    have := hz.2.2.adj
    have := ht.2.1.adj
    have := ht.2.2.adj
    intro a b ha hb he
    simp only [C,mem_insert,mem_singleton] at ha hb
    grind [SimpleGraph.Adj.symm]
  have hs : C.card = 4 := by
    simp [C,hz.1.ne,hz.2.1.ne,hz.2.2.ne.symm,ht.2.1.ne,ht.2.2.ne.symm,had.ne]
  obtain ⟨u,hu,hu'⟩ := outside hn hcl hs.le
  let d : Vector := fun i => if Interior P G U C i then 1 else 0
  have he : ∀ a b, Edge G U a b → d (P.left a b) = d (P.left b a) := by
    intro a b e
    simp [d,interior_iff loop fac hc hcl hs e,interior_iff loop fac hc hcl hs e.flip,and_comm]
  have hx : x ∈ C := by simp [C]
  have hy : y ∈ C := by simp [C]
  obtain ⟨l,r⟩ := paths _ hu _ hz.1.src
  cases r with
  | nil => exact hu' hx
  | @cons _ v _ _ e _ =>
    have hh := p.connected d he _ (p.incident e) _ (p.incident hz.1)
    simp [d,interior_iff loop fac hc hcl hs e,interior_iff loop fac hc hcl hs hz.1,
      hx,hy,hu'] at hh

theorem Atom.noFour (h : Atom G U) (hn : ¬Small G U) (p : Plane P G U) : NoFour G U :=
  p.noFour_of_facial hn (fun _ hx _ hy => h.path hx hy) (h.noLoop hn p) (h.facial p)

theorem Atom.terminal (h : Atom G U) (hn : ¬Small G U) (p : Plane P G U) :
    Terminal P G U := ⟨p,h.noLoop hn p,h.noFour hn p,h.facial p⟩

theorem Plane.decompose (p : Plane P G U) : Nonempty (Pieces G U) := by
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    by_cases sm : Small G U
    · exact ⟨.small sm.1 sm.2⟩
    by_cases at' : Atom G U
    · exact ⟨.leaf P (at'.terminal sm p)⟩
    obtain ⟨A,B,ha,hb,s,_⟩ := split_of_not_atom at'
    obtain ⟨pa,hpa⟩ := p.restrict s.left
    obtain ⟨pb,hpb⟩ := p.restrict s.right
    obtain ⟨da⟩ := ih A ha hpa
    obtain ⟨db⟩ := ih B hb hpb
    exact ⟨.join s da db⟩

variable [Fintype V]

/-- Combinatorial planarity on an oriented sphere. -/
def Planar (G : SimpleGraph V) := ∃ P, Plane P G univ

theorem planar_characterization (h : Planar G) :
    G.IsWordRepresentable ↔ ∃ σ, ∀ d : Pieces G univ, d.passes σ := by
  obtain ⟨P,hp⟩ := h
  obtain ⟨d⟩ := hp.decompose
  rw [characterization d]
  exact ⟨fun ⟨σ,hs⟩ => ⟨σ,fun q => (d.independent q σ).mp hs⟩,
    fun ⟨σ,hs⟩ => ⟨σ,hs d⟩⟩

theorem exists_passing_iff (h : Planar G) :
    (∃ (d : Pieces G univ) (σ : Signs V), d.passes σ) ↔ G.IsWordRepresentable := by
  obtain ⟨P,hp⟩ := h
  obtain ⟨d⟩ := hp.decompose
  exact ⟨fun ⟨q,σ,hq⟩ => (characterization q).mpr ⟨σ,hq⟩,
    fun hw => ⟨d,(characterization d).mp hw⟩⟩
end PW

