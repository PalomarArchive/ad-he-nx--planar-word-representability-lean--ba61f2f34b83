module
public import PlanarWords.Color
public import PlanarWords.PaperSigns

/-! The two examples in Section 5. All adjacency calculations here are
proved by reduction in the kernel. -/
@[expose] public section
namespace PW.Examples
open Finset
def ofPairs {n : ℕ} (L : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x,y) ∈ L ∨ (y,x) ∈ L)
  symm := by constructor; intro x y h; exact ⟨Ne.symm h.1,h.2.symm⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

instance {n : ℕ} (L : List (Fin n × Fin n)) : DecidableRel (ofPairs L).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ((x,y) ∈ L ∨ (y,x) ∈ L)))

private theorem step {n : ℕ} {G : SimpleGraph (Fin n)} {x y}
    (h : G.Adj x y) : Edge G univ x y := ⟨mem_univ _,mem_univ _,h⟩

abbrev prism : SimpleGraph (Fin 6) :=
  ofPairs [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
def shade (x : Fin 6) := if x.val < 3 then x.val else (x.val + 1) % 3

theorem prism_colouring : Good prism univ (desc shade) :=
  three_color (fun i _ => (show ∀ x, shade x ≤ 2 by decide) i)
    (fun a b e => (show ∀ x y, prism.Adj x y → shade x ≠ shade y by decide) a b e.adj)

/-- The triangles are read in coherent orientations, namely 012 and 354. -/
theorem prism_signs (p q : ℤ) :
    (∃ w, Good prism univ w ∧ Paper.encode (turn w) 0 1 2 = p ∧
      Paper.encode (turn w) 3 5 4 = q) ↔
      (p = 1 ∧ q = -1) ∨ (p = -1 ∧ q = 1) := by
  constructor
  · rintro ⟨w,h,rfl,rfl⟩
    have a : Tri prism univ 0 1 2 := ⟨step (by decide),step (by decide),step (by decide)⟩
    have b : Tri prism univ 3 5 4 := ⟨step (by decide),step (by decide),step (by decide)⟩
    have d : Edge prism univ 0 3 := step (by decide)
    have e : Edge prism univ 1 4 := step (by decide)
    have f : Edge prism univ 2 5 := step (by decide)
    have hx := h.quad a.1.flip d b.2.2.flip e.flip (by decide) (by decide)
    have hy := h.quad a.2.1.flip e b.2.1.flip f.flip (by decide) (by decide)
    have hz := h.quad a.2.2.flip f b.1.flip d.flip (by decide) (by decide)
    have he : Extends prism univ (turn w) := ⟨w,h,fun {_ _ _} _ => rfl⟩
    have ht := (he.localOrders.triangle a).1
    unfold turn at ht
    have := h.rev a.1; have := h.rev a.2.1; have := h.rev a.2.2
    have := h.rev b.1; have := h.rev b.2.1; have := h.rev b.2.2
    have := h.rev d; have := h.rev e; have := h.rev f
    unfold Paper.encode turn
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨_,prism_colouring,by decide,by decide⟩
    · exact ⟨_,prism_colouring.backwards,by decide,by decide⟩

/-- 0,1,2 are the central triangle, 3,4,5 the common neighbours
on edges 01,12,20 respectively, and 6 the final vertex. -/
abbrev mycielskiK3 : SimpleGraph (Fin 7) :=
  ofPairs [(0,1),(1,2),(2,0),(0,3),(1,3),(1,4),(2,4),(2,5),(0,5),(6,3),(6,4),(6,5)]

theorem obstruction : ¬∃ w : List (Fin 7), mycielskiK3.WordRepresents w := by
  rw [← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents,word_iff_good]
  rintro ⟨w,h⟩
  have a : Tri mycielskiK3 univ 0 1 2 := ⟨step (by decide),step (by decide),step (by decide)⟩
  have p : Tri mycielskiK3 univ 0 1 3 := ⟨a.1,step (by decide),step (by decide)⟩
  have q : Tri mycielskiK3 univ 1 2 4 := ⟨a.2.1,step (by decide),step (by decide)⟩
  have r : Tri mycielskiK3 univ 2 0 5 := ⟨a.2.2,step (by decide),step (by decide)⟩
  have d : Edge mycielskiK3 univ 6 3 := step (by decide)
  have e : Edge mycielskiK3 univ 6 4 := step (by decide)
  have f : Edge mycielskiK3 univ 6 5 := step (by decide)
  have hx := h.quad p.2.2 r.2.1 f.flip d (by decide) (by decide)
  have hy := h.quad q.2.2 p.2.1 d.flip e (by decide) (by decide)
  have hz := h.quad r.2.2 q.2.1 e.flip f (by decide) (by decide)
  have he : Extends mycielskiK3 univ (turn w) := ⟨w,h,fun {_ _ _} _ => rfl⟩
  have hp := he.diamond a p (by decide)
  have hq := he.diamond a.rot q (by decide)
  have hr := he.diamond a.rot.rot r (by decide)
  have := h.rev d; have := h.rev e; have := h.rev f
  unfold turn at hp hq hr
  omega
end PW.Examples
