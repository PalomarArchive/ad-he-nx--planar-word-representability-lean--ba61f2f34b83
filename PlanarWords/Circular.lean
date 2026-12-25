module
public import PlanarWords.Simple
public import PlanarWords.Words

/-!
# Bad cycles and circular orders

Reading a directed simple cycle around a circular order is equivalent
to one descent when the circle is cut to give a linear order. Both
traversal directions are among the walks quantified over below.
-/
@[expose] public section
namespace PW
open List
variable {V : Type} {G : SimpleGraph V} {U : Finset V}
  {l a b : Darts V} {x y : V} {r : V → ℕ}

def Bad (G : SimpleGraph V) (U : Finset V) (r : V → ℕ) (l : Darts V) :=
  SimpleCycle G U l ∧ wt (desc r) l = 1 ∧ ¬Complete G l

def Chordless (G : SimpleGraph V) (U : Finset V) (l : Darts V) :=
  ∀ x y a b, Walk G U x y a → Walk G U y x b → l ~ a ++ b →
    G.Adj x y → a.length ≤ 1 ∨ b.length ≤ 1

theorem desc_lower (hi : Function.Injective r) (p : Walk G U x y a) (hn : x ≠ y) :
    desc r x y ≤ wt (desc r) a := by
  have hh := (descOrient hi).walk p
  by_cases h : wt (desc r) a = 0
  · have := (asc p h).resolve_left hn
    simp [desc,this,h]
  rw [desc]; split <;> omega

theorem desc_pair (hi : Function.Injective r) (p : Walk G U x y a)
    (q : Walk G U y x b) (hn : x ≠ y) :
    1 ≤ wt (desc r) a + wt (desc r) b := by
  have hp := desc_lower hi p hn
  have hq := desc_lower hi q hn.symm
  have := hi.ne hn
  rw [desc] at hp hq
  split_ifs at * <;> omega

theorem desc_closed (hi : Function.Injective r) (p : Walk G U x x l) (hn : l ≠ []) :
    1 ≤ wt (desc r) l := by
  cases p with
  | nil => contradiction
  | cons e q => simpa using desc_pair hi (Walk.one e) q e.ne

theorem desc_nodup (hi : Function.Injective r) (p : Walk G U x x l)
    (hc : wt (desc r) l ≤ 1) : (verts l).Nodup := by
  by_contra hn
  obtain ⟨y,a,b,c,h,pa,pb,pc,hb,hc'⟩ := p.repeatVertex hn
  have := desc_closed hi pb hb
  have hh := desc_closed hi (pa.append pc) (by simp [hc'])
  rw [wt_append] at hh
  rw [h,wt_append,wt_append] at hc
  omega

theorem Walk.short_complete (p : Walk G U x x l) (hl : l.length ≤ 3) : Complete G l := by
  cases p with
  | nil => simp [Complete,verts]
  | @cons _ y _ _ e q =>
    cases q with
    | nil => exact False.elim (e.ne rfl)
    | @cons _ z _ _ f t =>
      cases t with
      | nil =>
        have := e.adj
        simp only [Complete,verts,map_cons,map_nil,mem_cons,not_mem_nil,or_false]
        grind [SimpleGraph.Adj.symm]
      | @cons _ u _ k g v =>
        have hh : k = [] := by apply length_eq_zero_iff.mp; simp only [length_cons] at hl; omega
        subst k; cases v
        have := e.adj; have := f.adj; have := g.adj
        simp only [Complete,verts,map_cons,map_nil,mem_cons,not_mem_nil,or_false]
        grind [SimpleGraph.Adj.symm]

theorem Bad.four (h : Bad G U r l) : 4 ≤ l.length := by
  obtain ⟨x,p⟩ := h.1.1
  by_contra! hlt
  exact h.2.2 (p.short_complete (by omega))

theorem bad_of_pair (hi : Function.Injective r) (p : Walk G U x y a)
    (q : Walk G U y x b) (hn : x ≠ y) (hne : ¬G.Adj x y)
    (hc : wt (desc r) a + wt (desc r) b ≤ 1) : Bad G U r (a ++ b) := by
  have he : wt (desc r) (a ++ b) = 1 := by
    have := desc_pair hi p q hn
    rw [wt_append]; omega
  have hl := p.two hn hne
  have hr := q.two hn.symm (fun e => hne e.symm)
  refine ⟨⟨⟨_,p.append q⟩,desc_nodup hi (p.append q) he.le,by rw [length_append]; omega⟩,he,?_⟩
  intro h
  apply hne
  exact h (by cases p <;> simp [verts] at *) (by cases q <;> simp [verts] at *) hn

theorem valid_iff (hi : Function.Injective r) :
    Good G U (desc r) ↔ ¬ ∃ l, Bad G U r l := by
  constructor
  · rintro h ⟨_,⟨⟨_,p⟩,_⟩,hc,hn⟩
    exact hn (h.complete p hc.le)
  · intro hn
    refine ⟨descOrient hi,?_⟩
    intro x y a b ne p q h
    exact ⟨le_antisymm h (desc_pair hi p q ne),by
      by_contra he; exact hn ⟨_,bad_of_pair hi p q ne he h⟩⟩

/-- On the original graph, the circular test is exactly the
semi-transitivity test on the forward orientation. -/
theorem circular_iff [Fintype V] (hi : Function.Injective r) :
    (direct G Finset.univ (desc r)).IsSemiTransitiveOrientationOf G ↔ ¬∃ l, Bad G Finset.univ r l := by
  rw [← valid_iff hi]
  exact ⟨fun h => good_of_agreement h (descOrient hi) (fun _ _ e hw => ⟨e,hw⟩),
    Good.toSemi⟩
end PW

