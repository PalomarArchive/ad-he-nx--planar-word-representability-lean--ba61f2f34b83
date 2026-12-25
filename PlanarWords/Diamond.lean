module
public import PlanarWords.Circular
public import PlanarWords.PaperSigns
/-! Lemma 2, including validity of the given linear order on a diamond. -/
@[expose] public section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {a b x y : V} {r : V → ℕ}

omit [DecidableEq V] in
private theorem via_common (hi : Function.Injective r) {l : Darts V}
    (p : Walk G U x y l) (hne : x ≠ y) (hn : ¬G.Adj x y)
    (hu : ∀ i ∈ U, i = a ∨ i = b ∨ i = x ∨ i = y)
    (ha : a ≠ y) (hb : b ≠ y)
    (he : desc r x a + desc r a y = desc r x b + desc r b y) :
    desc r x a + desc r a y ≤ wt (desc r) l := by
  cases p with
  | nil => contradiction
  | @cons _ z _ k e q =>
    rw [wt_cons]
    rcases hu z e.dst with h|h|h|h
    · subst z
      exact add_le_add (le_refl _) (desc_lower hi q ha)
    · subst z
      rw [he]
      exact add_le_add (le_refl _) (desc_lower hi q hb)
    · exact (e.ne h.symm).elim
    · exact (hn (h ▸ e.adj)).elim

omit [DecidableEq V] in
theorem diamond_pair (hi : Function.Injective r) (s : Tri G U a b x) (t : Tri G U a b y)
    (hn : ¬G.Adj x y) (hu : ∀ i ∈ U, i = a ∨ i = b ∨ i = x ∨ i = y)
    (he : turn (desc r) a b x = turn (desc r) a b y)
    {l k : Darts V} (ne : x ≠ y) (p : Walk G U x y l) (q : Walk G U y x k) :
    2 ≤ wt (desc r) l + wt (desc r) k := by
  have o : Orient G U (desc r) := descOrient hi
  have := o.rev s.2.1; have := o.rev t.2.1
  have := o.rev s.2.2; have := o.rev t.2.2
  unfold turn at he
  have h₁ := via_common hi p ne hn hu t.2.2.ne.symm t.2.1.ne (by omega)
  have h₂ := via_common (a:=a) (b:=b) hi q ne.symm (fun e => hn e.symm)
    (by intro i h; have := hu i h; grind) s.2.2.ne.symm s.2.1.ne (by omega)
  omega

omit [DecidableEq V] in
theorem lemma_two_diamond (hi : Function.Injective r) (s : Tri G U a b x) (t : Tri G U a b y)
    (hn : ¬G.Adj x y) (hu : ∀ i ∈ U, i = a ∨ i = b ∨ i = x ∨ i = y) :
    Good G U (desc r) ↔ turn (desc r) a b x = turn (desc r) a b y := by
  constructor
  · intro h
    have hh : Extends G U (turn (desc r)) := ⟨_,h,fun {_ _ _} _ => rfl⟩
    exact hh.diamond s t hn
  · intro he
    refine ⟨descOrient hi,?_⟩
    intro i j l k ne p q h
    refine ⟨le_antisymm h (desc_pair hi p q ne),?_⟩
    by_contra hn'
    have h₁ := hu i p.src
    have h₂ := hu j p.dst
    have hz : i = x ∧ j = y ∨ i = y ∧ j = x := by
      have := s.1.adj; have := s.2.1.adj; have := s.2.2.adj
      have := t.2.1.adj; have := t.2.2.adj
      grind [SimpleGraph.Adj.symm]
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := diamond_pair hi s t hn hu he ne p q; omega
    · have := diamond_pair hi s t hn hu he ne.symm q p; omega

namespace Paper
/-- Each row gives the vertex sequence, the four signs and diamond validity.
The four inputs to the function are the positions of 0,1,2,3 respectively. -/
def row (i j k l : ℕ) : (ℤ × ℤ × ℤ × ℤ) × Bool :=
  let v := encode (turn (desc (id : ℕ → ℕ)))
  ((v j k l,v i l k,v i j l,v i k j),decide (v i j k = v i j l))

theorem table :
    row 0 1 2 3 = (( 1,-1, 1,-1),true) ∧
    row 0 1 3 2 = ((-1, 1, 1,-1),true) ∧
    row 0 2 1 3 = ((-1,-1, 1, 1),false) ∧
    row 0 3 1 2 = (( 1,-1,-1, 1),true) ∧
    row 0 2 3 1 = (( 1, 1,-1,-1),false) ∧
    row 0 3 2 1 = ((-1, 1,-1, 1),true) := by unfold row; simp only [Prod.mk.injEq]; decide
end Paper
end PW

