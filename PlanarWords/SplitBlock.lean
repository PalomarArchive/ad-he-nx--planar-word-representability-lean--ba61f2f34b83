module
public import PlanarWords.Block
public import PlanarWords.Existence

/-!
# Two-connectivity on the sides of a clique separator

An excursion outside one side can be replaced by an edge of the
intersection, even after deleting a vertex of the separator.
-/
@[expose] public section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U A B : Finset V}
  {x y : V} {l : Darts V}

namespace Split
variable (s : Split G U A B)
include s

theorem erase (v : V) : Split G (U.erase v) (A.erase v) (B.erase v) := by
  refine ⟨erase_subset_erase _ s.left,erase_subset_erase _ s.right,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    exact (s.cover hm).imp (fun h => mem_erase.mpr ⟨hn,h⟩) (fun h => mem_erase.mpr ⟨hn,h⟩)
  · intro a b e
    have hu := (mem_erase.mp e.src).1
    have hv := (mem_erase.mp e.dst).1
    exact (s.edges (e.up (erase_subset _ _))).imp
      (fun h => ⟨mem_erase.mpr ⟨hu,h.src⟩,mem_erase.mpr ⟨hv,h.dst⟩,e.adj⟩)
      (fun h => ⟨mem_erase.mpr ⟨hu,h.src⟩,mem_erase.mpr ⟨hv,h.dst⟩,e.adj⟩)
  · intro a b h k i j
    exact s.shared (mem_erase.mp h).2 (mem_erase.mp k).2 (mem_erase.mp i).2 (mem_erase.mp j).2

omit [DecidableEq V] in
theorem project (q : Walk G U x y l) (hx : x ∈ A) (hy : y ∈ A) : ∃ k, Walk G A x y k := by
  classical
  suffices hh : (x ∈ A → ∃ k, Walk G A x y k) ∧
      (x ∉ A → ∀ u ∈ A, u ∈ B → ∃ k, Walk G A u y k) from hh.1 hx
  clear hx
  induction q with
  | nil h => exact ⟨fun _ => ⟨_,.nil hy⟩,fun hn => (hn hy).elim⟩
  | @cons a b c l e q ih =>
    specialize ih hy
    by_cases hb : b ∈ A
    · obtain ⟨k,p⟩ := ih.1 hb
      refine ⟨fun ha => ⟨_,.cons ⟨ha,hb,e.adj⟩ p⟩,?_⟩
      intro hn u hu hv
      have hh := (s.edges e).resolve_left (fun f => hn f.src)
      by_cases he : u = b
      · subst u; exact ⟨_,p⟩
      · exact ⟨_,.cons ⟨hu,hb,s.shared hu hv hb hh.dst he⟩ p⟩
    · have hh := (s.edges e).resolve_left (fun f => hb f.dst)
      exact ⟨fun ha => ih.2 hb a ha hh.src,fun _ => ih.2 hb⟩

theorem block (h : TwoConnected G U) (ha : 3 ≤ A.card) : TwoConnected G A := by
  refine ⟨ha,?_,?_⟩
  · intro x hx y hy
    obtain ⟨_,p⟩ := h.path x (s.left hx) y (s.left hy)
    exact s.project p hx hy
  · intro x hx y hy z hz
    obtain ⟨_,p⟩ := h.delete x (s.left hx) y (erase_subset_erase x s.left hy) z
      (erase_subset_erase x s.left hz)
    exact (s.erase x).project p hy hz
end Split
end PW
