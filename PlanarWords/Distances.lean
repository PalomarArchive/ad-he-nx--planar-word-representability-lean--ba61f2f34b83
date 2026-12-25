module
public import PlanarWords.Signs

/-!
# An embedding-free recognition system

A pair of vertices stores a truncated shortest-path distance. Distances
on the edges sum to 1 in the two directions, those on nonedges to at
least 2. Triangle coordinates are fixed by the candidate prescription.
All off-diagonal distances are between zero and two.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {w : Weight V} {x y z : V}

def dist (G : SimpleGraph V) (w : Weight V) : Weight V := fun x y =>
  if ∃ k, Walk G univ x y k ∧ wt w k = 0 then 0
  else if ∃ k, Walk G univ x y k ∧ wt w k = 1 then 1 else 2

theorem dist_range (G : SimpleGraph V) (w : Weight V) (x y : V) :
    0 ≤ dist G w x y ∧ dist G w x y ≤ 2 := by
  unfold dist; split_ifs <;> omega

theorem dist_witness (h : dist G w x y < 2) :
    ∃ k, Walk G univ x y k ∧ wt w k = dist G w x y := by
  unfold dist at *
  split_ifs at * <;> first | assumption | omega

theorem Orient.dist_le (o : Orient G univ w) {l} (p : Walk G univ x y l) :
    dist G w x y ≤ wt w l := by
  have := o.walk p
  unfold dist
  split_ifs with h₀ h₁
  · omega
  · by_contra! h; exact h₀ ⟨_,p,by omega⟩
  · by_contra! h
    rcases (show wt w l = 0 ∨ wt w l = 1 by omega) with he|he
    · exact h₀ ⟨_,p,he⟩
    · exact h₁ ⟨_,p,he⟩

theorem Orient.triangle_dist (o : Orient G univ w) (a b c : V) :
    dist G w a c ≤ dist G w a b + dist G w b c := by
  have := dist_range G w a b; have := dist_range G w b c
  have := dist_range G w a c
  by_cases h : dist G w a b < 2
  · by_cases h' : dist G w b c < 2
    · obtain ⟨k,p,hp⟩ := dist_witness h
      obtain ⟨l,q,hq⟩ := dist_witness h'
      simpa only [wt_append,hp,hq] using o.dist_le (p.append q)
    omega
  omega

theorem Good.dist_edge (h : Good G univ w) (e : Edge G univ x y) :
    dist G w x y = w x y := by
  have hu := h.dist_le (Walk.one e)
  simp at hu
  have := h.bit e
  obtain ⟨k,p,hk⟩ := dist_witness (G := G) (w := w) (x := x) (y := y) (by omega)
  have := h.shortest e p
  omega

theorem Good.dist_far (h : Good G univ w) (hn : x ≠ y) (ha : ¬G.Adj x y) :
    2 ≤ dist G w x y + dist G w y x := by
  have := dist_range G w x y; have := dist_range G w y x
  by_contra! hl
  obtain ⟨k,p,hp⟩ := dist_witness (G := G) (w := w) (x := x) (y := y) (by omega)
  obtain ⟨l,q,hq⟩ := dist_witness (G := G) (w := w) (x := y) (y := x) (by omega)
  exact ha (h.circuit hn p q (by omega)).2

/-- The tolerances are measured in integer units at scale C. -/
structure Approx (G : SimpleGraph V) (σ : Signs V) (C R : ℤ) (d : Weight V) : Prop where
  scale : 0 ≤ C
  err : 0 ≤ R
  nonneg : ∀ a b, 0 ≤ d a b
  edge : ∀ a b, G.Adj a b → C - R ≤ d a b + d b a ∧ d a b + d b a ≤ C + R
  far : ∀ a b, a ≠ b → ¬G.Adj a b → 2*C - R ≤ d a b + d b a
  path : ∀ a b c, a ≠ b → a ≠ c → G.Adj b c → d a c ≤ d a b + d b c + R
  tri : ∀ a b c, Tri G univ a b c →
    C * σ a b c - R ≤ turn d a b c ∧ turn d a b c ≤ C * σ a b c + R
end PW
