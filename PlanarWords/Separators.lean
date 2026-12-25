module
public import PlanarWords.Glue
public import PlanarWords.Restriction

/-! Splitting along clique separators of order at most three. -/
@[expose] public section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U C : Finset V}
  {P : Surface V} {a b x y : V}

def Small (G : SimpleGraph V) (U : Finset V) := Clique G U ∧ U.card ≤ 4

/-- Deleting a clique of order at most three leaves all remaining
vertices mutually reachable. -/
def Atom (G : SimpleGraph V) (U : Finset V) :=
  ∀ C ⊆ U, Clique G C → C.card ≤ 3 →
    ∀ x ∈ U \ C, ∀ y ∈ U \ C, ∃ l, Walk G (U \ C) x y l

theorem split_of_separator (hc : C ⊆ U) (hcl : Clique G C)
    (hx : x ∈ U \ C) (hy : y ∈ U \ C) (hn : ∀ l, ¬Walk G (U \ C) x y l) :
    ∃ A B, A ⊂ U ∧ B ⊂ U ∧ Split G U A B ∧ A ∩ B = C := by
  classical
  let R (v : V) := ∃ l, Walk G (U \ C) x v l
  let A := U.filter fun i => i ∈ C ∨ R i
  let B := U.filter fun i => i ∈ C ∨ ¬ R i
  have ha : A ⊆ U := filter_subset _ _
  have hb : B ⊆ U := filter_subset _ _
  have hx' : R x := ⟨[],.nil hx⟩
  have hy' : ¬ R y := by rintro ⟨k,hk⟩; exact hn k hk
  have hor : ∀ i ∈ U, i ∈ A ∨ i ∈ B := by
    intro i hi; simp only [A,B,mem_filter,hi]; grind only
  have hboth : A ∩ B = C := by
    ext i
    simp only [A,B,mem_inter,mem_filter]
    grind
  have adj : ∀ a b, Edge G U a b → a ∉ C → b ∉ C → R a → R b := by
    rintro a b e ha hb ⟨l,p⟩
    exact ⟨_,p.append (.one ⟨mem_sdiff.mpr ⟨e.src,ha⟩,mem_sdiff.mpr ⟨e.dst,hb⟩,e.adj⟩)⟩
  refine ⟨A,B,⟨ha,?_⟩,⟨hb,?_⟩,⟨ha,hb,fun h => hor _ h,?_,?_⟩,hboth⟩
  · intro h
    have := (mem_filter.mp (h (mem_sdiff.mp hy).1)).2
    exact hy' (this.resolve_left (mem_sdiff.mp hy).2)
  · intro h
    have := (mem_filter.mp (h (mem_sdiff.mp hx).1)).2
    exact (this.resolve_left (mem_sdiff.mp hx).2) hx'
  · intro a b e
    have hu := adj a b e
    have hv := adj b a e.flip
    have ha := e.src
    have hb := e.dst
    have : a ∈ A ∧ b ∈ A ∨ a ∈ B ∧ b ∈ B := by
      simp only [A,B,mem_filter]
      generalize R a = X at hu hv ⊢
      generalize R b = Y at hu hv ⊢
      clear * - ha hb hu hv
      tauto
    exact this.imp (fun h => ⟨h.1,h.2,e.adj⟩) (fun h => ⟨h.1,h.2,e.adj⟩)
  · intro a b aa ab ba bb hne
    rw [← hboth] at hcl
    exact hcl (mem_inter.mpr ⟨aa,ab⟩) (mem_inter.mpr ⟨ba,bb⟩) hne

theorem split_of_not_atom (hn : ¬Atom G U) :
    ∃ A B, A ⊂ U ∧ B ⊂ U ∧ Split G U A B ∧ (A ∩ B).card ≤ 3 := by
  classical
  unfold Atom at hn
  push Not at hn
  obtain ⟨C,hc,hcl,hs,x,hx,y,hy,hn⟩ := hn
  obtain ⟨A,B,ha,hb,h,he⟩ := split_of_separator hc hcl hx hy hn
  exact ⟨A,B,ha,hb,h,he.symm ▸ hs⟩

theorem Atom.path (h : Atom G U) (hx : x ∈ U) (hy : y ∈ U) : ∃ l, Walk G U x y l := by
  have hh := h ∅ (empty_subset _) (by simp [Clique]) (by simp)
  simp only [sdiff_empty] at hh
  exact hh _ hx _ hy

omit [DecidableEq V] in
theorem Walk.constant {d : V → ℤ} {l : Darts V} (p : Walk G U x y l)
    (h : ∀ a b, Edge G U a b → d a = d b) : d x = d y := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

omit [DecidableEq V] in
theorem outside (hn : ¬Small G U) (hc : Clique G C) (hs : C.card ≤ 4) :
    ∃ t ∈ U, t ∉ C := by
  by_contra! h
  have hu : U ⊆ C := fun _ hi => h _ hi
  exact hn ⟨fun _ _ ha hb => hc (hu ha) (hu hb),(card_le_card hu).trans hs⟩

theorem Atom.second (h : Atom G U) (hn : ¬Small G U) (e : Edge G U a b) :
    ∃ y, Edge G U a y ∧ y ≠ b := by
  have hc : Clique G {a,b} := by
    intro i j hi hj hij
    simp only [mem_insert,mem_singleton] at hi hj
    have := e.adj
    grind [SimpleGraph.Adj.symm]
  obtain ⟨t,ht,hne⟩ := outside hn hc (le_trans card_le_two (by decide))
  simp at hne
  have hh := h {b} (singleton_subset_iff.mpr e.dst) (by simp [Clique]) (by simp)
  obtain ⟨l,p⟩ := hh a (by simp [e.src,e.ne]) t (by simp [ht,hne.2])
  cases p with
  | nil => exact (hne.1 rfl).elim
  | cons f _ => exact ⟨_,f.up sdiff_subset,by simpa using (mem_sdiff.mp f.dst).2⟩

theorem Atom.noLoop (h : Atom G U) (hn : ¬Small G U) (p : Plane P G U)
    (a b : V) (e : Edge G U a b) : P.left a b ≠ P.left b a := by
  obtain ⟨y,f,hy⟩ := h.second hn e
  have hh := h {a} (singleton_subset_iff.mpr e.src) (by simp [Clique]) (by simp)
  obtain ⟨l,q⟩ := hh y (by simp [f.dst,f.ne.symm]) b (by simp [e.dst,e.ne.symm])
  have ha : (a,b) ∉ l := fun ht => (mem_sdiff.mp (q.legal (a,b) ht).src).2 (by simp)
  have hb : (b,a) ∉ l := fun ht => (mem_sdiff.mp (q.legal (b,a) ht).dst).2 (by simp)
  have r := Walk.cons f ((q.up (show U \ {a} ⊆ U from sdiff_subset)).append (Walk.one e.flip))
  obtain ⟨z,hz⟩ := p.winding _ r.legal r.balanced
  intro he
  have ht := hz a b e
  rw [he] at ht
  simp [flux,List.count_append,List.count_eq_zero.mpr ha,
    List.count_eq_zero.mpr hb,e.ne,e.ne.symm,hy] at ht
end PW

