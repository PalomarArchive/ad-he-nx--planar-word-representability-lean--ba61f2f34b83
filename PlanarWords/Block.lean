module
public import PlanarWords.LinkOrder

/-! In a 2-connected plane graph, two distinct edges at a vertex
belong to a common simple cycle. In particular every face has just
one sector at every incident vertex. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {x y t : V} {l : Darts V}

structure TwoConnected (G : SimpleGraph V) (U : Finset V) : Prop where
  size : 3 ≤ U.card
  path : ∀ x ∈ U, ∀ y ∈ U, ∃ l, Walk G U x y l
  delete : ∀ x ∈ U, ∀ y ∈ U.erase x, ∀ t ∈ U.erase x, ∃ l, Walk G (U.erase x) y t l

omit [DecidableEq V] in
theorem Walk.shorten (p : Walk G U x y l) :
    ∃ k, Walk G U x y k ∧ (verts k).Nodup ∧ y ∉ verts k := by
  classical
  induction p with
  | nil h => exact ⟨[],.nil h,by simp [verts]⟩
  | @cons x z y l e q ih =>
    by_cases h : x = y
    · subst x; exact ⟨[],.nil e.src,by simp [verts]⟩
    obtain ⟨k,s,hs,hy⟩ := ih
    by_cases hx : x ∈ verts k
    · obtain ⟨a,b,rfl,_,u,_⟩ := s.split hx
      simp only [verts,List.map_append,List.mem_append,not_or,List.nodup_append] at hs hy
      exact ⟨b,u,hs.2.1,hy.2⟩
    · exact ⟨_,.cons e s,List.nodup_cons.mpr ⟨hx,hs⟩,
        fun hh => (List.mem_cons.mp hh).elim (Ne.symm h) hy⟩

namespace TwoConnected
variable (h : TwoConnected G U)
include h

theorem second (e : Edge G U x y) : ∃ t, Edge G U x t ∧ t ≠ y := by
  have hh : 1 < (U.erase y).card := by
    rw [card_erase_of_mem e.dst]; have := h.size; omega
  have hx : ∃ t ∈ U.erase y, t ≠ x := by
    obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hh
    by_cases h : u = x
    · exact ⟨v,hv,h ▸ hn.symm⟩
    exact ⟨u,hu,h⟩
  obtain ⟨t,ht,hn⟩ := hx
  obtain ⟨_,p⟩ := h.delete y e.dst x (mem_erase.mpr ⟨e.ne,e.src⟩) t ht
  cases p with
  | nil => exact False.elim (hn rfl)
  | cons f _ => exact ⟨_,f.up (erase_subset _ _),(mem_erase.mp f.dst).1⟩

theorem through (e : Edge G U x y) (d : Edge G U x t) (hn : y ≠ t) :
    ∃ k, SimpleCycle G U k ∧ (x,y) ∈ k ∧ (t,x) ∈ k := by
  obtain ⟨_,p⟩ := h.delete x e.src y (mem_erase.mpr ⟨e.ne.symm,e.dst⟩)
    t (mem_erase.mpr ⟨d.ne.symm,d.dst⟩)
  obtain ⟨k,q,hk,ht⟩ := p.shorten
  have hx : x ∉ verts k := by
    intro he
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp he
    exact (mem_erase.mp (q.legal (a,b) ha).src).1 rfl
  refine ⟨(x,y)::(k ++ [(t,x)]),⟨⟨x,.cons e ((q.up (erase_subset _ _)).append (.one d.flip))⟩,
    ?_,?_⟩,by simp,by simp⟩
  · simp only [verts,List.map_cons,List.map_append,List.map_nil]
    change (x :: (verts k ++ [t])).Nodup
    simp [List.nodup_append,hk,hx,d.ne]
    rintro a ha rfl; exact ht ha
  · have := q.nonempty hn
    simp; omega

theorem sectors (p : Plane P G U) : SimpleSectors P G U := by
  intro x y t e d he
  by_contra hn
  obtain ⟨k,hk,hy,ht⟩ := h.through e d hn
  obtain ⟨S,_,hs⟩ := p.simple_shore hk
  have hy' := (P.mem_rim.mp (hs.symm.subset hy)).2.1
  have ht' := (P.mem_rim.mp (hs.symm.subset ht)).2.2
  exact ht' (he ▸ hy')

theorem noLoop (p : Plane P G U) (x y : V) (e : Edge G U x y) :
    P.left x y ≠ P.left y x := by
  obtain ⟨t,d,hn⟩ := h.second e
  obtain ⟨k,hk,hy,_⟩ := h.through e d hn.symm
  obtain ⟨S,_,hs⟩ := p.simple_shore hk
  obtain ⟨_,hh,h'⟩ := P.mem_rim.mp (hs.symm.subset hy)
  exact fun he => h' (he ▸ hh)

theorem rotation [Fintype V] (p : Plane P G U) : Nonempty (Rotation P G U) :=
  p.rotation (h.sectors p) (h.noLoop p)
end TwoConnected
end PW
