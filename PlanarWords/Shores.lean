module
public import PlanarWords.Corollary

/-!
# A simple cycle is the entire directed boundary of one face set

A nonempty balanced subcollection cannot stop at a vertex of a simple
cycle, since its outgoing dart there is unique. This promotes a winding
level set to the whole cycle and realizes a 0/1 winding function.
-/
@[expose] public section
noncomputable section
namespace PW
open List
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {l k : Darts V} {P : Surface V} {x y : V}

theorem Balanced.exit (hl : Legal G U k) (h : Balanced k) (he : (x,y) ∈ k) :
    y ∈ verts k := by
  have hp := perm_cons_erase he
  let m := k.erase (x,y)
  have e : Edge G U x y := hl _ he
  have hm : Legal G U m := fun a ha => hl _ (hp.symm.subset (mem_cons_of_mem _ ha))
  have hg (f : V → ℤ) : wt (grad f) m = f y - f x := by
    have := h f
    rw [wt_perm hp,wt_cons,grad] at this
    unfold m; omega
  obtain ⟨a,b,ha,hb⟩ := extractWalk hm e.dst hg
  cases ha with
  | nil => exact False.elim (e.ne rfl)
  | @cons _ z _ _ _ _ =>
    have hz : (y,z) ∈ m := hb.symm.subset (by simp)
    exact mem_map.mpr ⟨_,hp.symm.subset (mem_cons_of_mem _ hz),rfl⟩

omit [DecidableEq V] in
theorem Walk.invariant (p : Walk G U x y k) (S : V → Prop) (h : S x)
    (hs : ∀ a b, (a,b) ∈ k → S a → S b) : S y := by
  induction p with
  | nil => exact h
  | cons _ _ ih =>
    exact ih (hs _ _ (by simp) h) (fun a b he => hs a b (mem_cons_of_mem _ he))

theorem SimpleCycle.minimal (h : SimpleCycle G U l) (hk : k ⊆ l)
    (hb : Balanced k) (hn : k ≠ []) : l ⊆ k := by
  obtain ⟨⟨a,p⟩,hd,_⟩ := h
  have hl : Legal G U k := fun e he => p.legal e (hk he)
  have keep (u v : V) (he : (u,v) ∈ l) (hu : u ∈ verts k) : (u,v) ∈ k := by
    obtain ⟨e,he',hh⟩ := mem_map.mp hu
    have eq := inj_on_of_nodup_map hd (hk he') he hh
    exact eq ▸ he'
  have step (u v : V) (he : (u,v) ∈ l) (hu : u ∈ verts k) : v ∈ verts k :=
    hb.exit hl (keep u v he hu)
  obtain ⟨⟨x,y⟩,he⟩ := exists_mem_of_ne_nil k hn
  rintro ⟨u,v⟩ hu
  obtain ⟨b,c,hp,q,_⟩ := p.between (mem_map.mpr ⟨_,hk he,rfl⟩ : x ∈ verts l)
      (mem_map.mpr ⟨_,hu,rfl⟩ : u ∈ verts l)
  exact keep u v hu (q.invariant (fun t => t ∈ verts k)
    (mem_map.mpr ⟨_,he,rfl⟩) (fun _ _ h' => step _ _ (hp.symm.subset (mem_append_left _ h'))))

theorem SimpleCycle.no_reverse (h : SimpleCycle G U l) (he : (x,y) ∈ l) : (y,x) ∉ l := by
  intro hr
  obtain ⟨a,p⟩ := h.1
  have e : Edge G U x y := p.legal _ he
  have hp := h.minimal (k := [(x,y),(y,x)]) (by simp [he,hr])
    (Walk.cons e (Walk.one e.flip)).balanced (by simp)
  have hh := ((Nodup.of_map Prod.fst h.2.1).subperm hp).length_le
  have := h.2.2
  simp at hh; omega

theorem Plane.simple_shore (p : Plane P G U) (t : SimpleCycle G U l) :
    ∃ S ⊆ P.faces, P.rim G U S ~ l := by
  obtain ⟨a,q⟩ := t.1
  obtain ⟨⟨x,y⟩,hx⟩ := exists_mem_of_ne_nil l (by intro he; have := t.2.2; simp [he] at this)
  have e : Edge G U x y := q.legal _ hx
  obtain ⟨f,hf⟩ := p.winding _ q.legal q.balanced
  let S := P.faces.filter (fun i => f (P.left y x) < f i)
  have he : f (P.left y x) < f (P.left x y) := by
    have hh := hf x y e
    have hm : 0 < l.count (x,y) := count_pos_iff.mpr hx
    rw [flux,count_eq_zero.mpr (t.no_reverse hx)] at hh; omega
  have hi : (x,y) ∈ P.rim G U S :=
    P.mem_rim.mpr ⟨e,Finset.mem_filter.mpr ⟨p.incident e,he⟩,by simp [S]⟩
  have hs : P.rim G U S ⊆ l := by
    rintro ⟨u,v⟩ hv
    obtain ⟨d,h₁,h₂⟩ := P.mem_rim.mp hv
    have ha : f (P.left y x) < f (P.left u v) := (Finset.mem_filter.mp h₁).2
    have hb : ¬ f (P.left y x) < f (P.left v u) :=
      fun h => h₂ (Finset.mem_filter.mpr ⟨p.incident d.flip,h⟩)
    have hh := hf u v d
    rw [flux] at hh
    exact count_pos_iff.mp (by omega)
  have hk := t.minimal hs (p.balance S) (ne_nil_of_mem hi)
  exact ⟨S,Finset.filter_subset _ _,((P.nodup _ _ _).subperm hs).perm_of_length_le
    ((Nodup.of_map Prod.fst t.2.1).subperm hk).length_le⟩

end PW

