module
public import PlanarWords.Walk
public import PlanarWords.Pure

/-! Integral directed edge multiplicities. Testing against gradients
expresses conservation of flow at each vertex. -/
@[expose] public section
namespace PW
open List
variable {V : Type} {G : SimpleGraph V} {U : Finset V} {x y : V}
  {l k m : Darts V} {w : Weight V}

def grad (t : V → ℤ) : Weight V := fun x y => t x - t y
def Balanced (l : Darts V) := ∀ t, wt (grad t) l = 0
def Legal (G : SimpleGraph V) (U : Finset V) (l : Darts V) :=
  ∀ e ∈ l, Edge G U e.1 e.2

theorem wt_perm (h : l ~ k) (w : Weight V) : wt w l = wt w k := (h.map _).sum_eq
theorem Walk.legal (p : Walk G U x y l) : Legal G U l := by
  induction p with
  | nil => simp [Legal]
  | cons e _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact e
    · exact ih d hd

theorem Walk.grad (p : Walk G U x y l) (t : V → ℤ) :
    wt (PW.grad t) l = t x - t y := by
  induction p with
  | nil => simp
  | cons _ _ ih => rw [wt_cons,ih,PW.grad]; omega

theorem Walk.balanced (p : Walk G U x x l) : Balanced l :=
  fun t => by rw [p.grad,sub_self]

theorem Balanced.rest (h : Balanced l) (hp : l ~ k ++ m) (hk : Balanced k) :
    Balanced m := by
  intro t
  have hh := h t
  rwa [wt_perm hp,wt_append,hk t,zero_add] at hh

theorem Legal.rest (h : Legal G U l) (hp : l ~ k ++ m) : Legal G U m :=
  fun e he => h e (hp.symm.subset (mem_append_right _ he))

theorem removePart {α : Type} {a b : List α} (h : a <+~ b) : ∃ c, b ~ a ++ c := by
  obtain ⟨z,hz,hs⟩ := subperm_iff.mp h
  suffices hh : ∃ c, z ~ a ++ c by
    obtain ⟨c,hc⟩ := hh
    exact ⟨c,hz.symm.trans hc⟩
  clear h hz
  induction hs with
  | slnil => exact ⟨[],.refl _⟩
  | cons e _ ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨e::c,(hc.cons e).trans perm_middle.symm⟩
  | cons_cons e _ ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c,hc.cons e⟩

private theorem has_exit (h : ∀ t, wt (grad t) l = t x - t y) (hn : x ≠ y) :
    ∃ z, (x,z) ∈ l := by
  classical
  by_contra! hne
  let t (i : V) : ℤ := if i = x then 1 else 0
  have hu : wt (grad t) l ≤ 0 := by
    clear h
    induction l with
    | nil => simp
    | cons e k ih =>
      obtain ⟨a,b⟩ := e
      have ha : a ≠ x := by intro he; subst a; exact hne b (by simp)
      have hh := ih (fun z hz => hne z (mem_cons_of_mem _ hz))
      rw [wt_cons,grad]
      simp only [t,ha,↓reduceIte] at hh ⊢
      split <;> omega
  rw [h t] at hu
  simp [t,hn.symm] at hu

/-- An integral arc list with a single unit of excess has a path from
its source to its sink. Removing that path leaves a circulation. -/
theorem extractWalk {l : Darts V} {x : V} (hl : Legal G U l) (hx : x ∈ U)
    (h : ∀ t, wt (grad t) l = t x - t y) : ∃ k m, Walk G U x y k ∧ l ~ k ++ m := by
  classical
  by_cases hn : x = y
  · subst y; exact ⟨[],l,.nil hx,.refl _⟩
  obtain ⟨z,hz⟩ := has_exit h hn
  obtain ⟨k,hk⟩ : ∃ k, l ~ (x,z)::k := ⟨_,perm_cons_erase hz⟩
  have hlen := hk.length_eq
  simp only [length_cons] at hlen
  have e : Edge G U x z := hl _ hz
  have h' : Legal G U k := fun d hd => hl _ (hk.symm.subset (mem_cons_of_mem _ hd))
  have hk' : ∀ t, wt (grad t) k = t z - t y := by
    intro t
    have hh := h t
    rw [wt_perm hk,wt_cons,grad] at hh
    omega
  obtain ⟨a,b,ha,hb⟩ := extractWalk h' e.dst hk'
  exact ⟨_,b,.cons e ha,hk.trans (hb.cons _)⟩
termination_by l.length
decreasing_by rw [hk.length_eq]; simp

theorem extractClosed (hl : Legal G U l) (h : Balanced l) (hne : l ≠ []) :
    ∃ x k m, Walk G U x x k ∧ k ≠ [] ∧ l ~ k ++ m := by
  match l with
  | [] => contradiction
  | (x,y)::l =>
    have e : Edge G U x y := hl (x,y) (by simp)
    have h' : Legal G U l := fun d hd => hl _ (mem_cons_of_mem _ hd)
    have hk : ∀ t, wt (grad t) l = t y - t x := by
      intro t; have hh := h t
      rw [wt_cons,grad] at hh; omega
    obtain ⟨a,b,ha,hb⟩ := extractWalk h' e.dst hk
    exact ⟨x,_,b,.cons e ha,by simp,hb.cons _⟩

/-- Linear lower bounds on the cost of a circulation can be checked on
its closed walk summands. This version only needs a predicate stable
under addition of (length,cost) pairs. -/
theorem byWalks {l : Darts V} (w : Weight V) (P : ℤ → ℤ → Prop)
    (hz : P 0 0) (hadd : ∀ a b c d, P a b → P c d → P (a+c) (b+d))
    (hw : ∀ x k, Walk G U x x k → k ≠ [] → P k.length (wt w k))
    (hl : Legal G U l) (h : Balanced l) : P l.length (wt w l) := by
  by_cases he : l = []
  · simpa [he] using hz
  obtain ⟨x,k,m,p,hk,hp⟩ := extractClosed hl h he
  have ht := hp.length_eq
  rw [length_append] at ht
  have hn := length_pos_iff.mpr hk
  have hm := byWalks w P hz hadd hw (hl.rest hp) (h.rest hp p.balanced)
  rw [ht,Nat.cast_add,wt_perm hp,wt_append]
  exact hadd _ _ _ _ (hw _ _ p hk) hm
termination_by l.length
decreasing_by rw [hp.length_eq,length_append]; have := length_pos_iff.mpr hk; omega

end PW

