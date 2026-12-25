module
public import PlanarWords.Sequence

/-! A prescription stores the number of descents (one or two) around
each ordered triangle. One descent means agreement with the traversal. -/
@[expose] public section
namespace PW
open Finset
variable {V : Type} {G : SimpleGraph V} {U A : Finset V} {x y u v z : V}
  {w : Weight V}

abbrev Signs (V : Type) := V → V → V → ℤ
def turn (w : Weight V) : Signs V := fun x y z => w x y + w y z + w z x
def Tri (G : SimpleGraph V) (U : Finset V) (x y z : V) :=
  Edge G U x y ∧ Edge G U y z ∧ Edge G U z x

def Clique (G : SimpleGraph V) (U : Finset V) :=
  ∀ ⦃x y⦄, x ∈ U → y ∈ U → x ≠ y → G.Adj x y

def Shows (G : SimpleGraph V) (U : Finset V) (σ : Signs V) (w : Weight V) :=
  ∀ ⦃x y z⦄, Tri G U x y z → σ x y z = turn w x y z

def Extends (G : SimpleGraph V) (U : Finset V) (σ : Signs V) :=
  ∃ w, Good G U w ∧ Shows G U σ w

def Diamond (G : SimpleGraph V) (U : Finset V) (σ : Signs V) :=
  ∀ ⦃u v x y⦄, Tri G U u v x → Tri G U u v y → ¬G.Adj x y → σ u v x = σ u v y

def desc (r : V → ℕ) : Weight V := fun x y => if r x < r y then 0 else 1

/-- On cliques of size three this just says the signs are a cyclic
prescription. On size four it is precisely the common-order test (K). -/
def LocalOrders (G : SimpleGraph V) (U : Finset V) (σ : Signs V) :=
  ∀ C ⊆ U, Clique G C → C.card ≤ 4 →
    ∃ r : V → ℕ, Function.Injective r ∧ Shows G C σ (desc r)

variable {σ : Signs V}

theorem Tri.up (t : Tri G A x y z) (ha : A ⊆ U) : Tri G U x y z :=
  ⟨t.1.up ha,t.2.1.up ha,t.2.2.up ha⟩

theorem Tri.rot (t : Tri G U x y z) : Tri G U y z x := ⟨t.2.1,t.2.2,t.1⟩

theorem Tri.rev (t : Tri G U x y z) : Tri G U y x z :=
  ⟨t.1.flip,t.2.2.flip,t.2.1.flip⟩

theorem Shows.down (h : Shows G U σ w) (ha : A ⊆ U) : Shows G A σ w :=
  fun _ _ _ t => h (t.up ha)

theorem Extends.down (h : Extends G U σ) (ha : A ⊆ U) : Extends G A σ := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw.restrict ha,he.down ha⟩

theorem Diamond.down (h : Diamond G U σ) (ha : A ⊆ U) : Diamond G A σ :=
  fun _ _ _ _ p q => h (p.up ha) (q.up ha)

theorem LocalOrders.down (h : LocalOrders G U σ) (ha : A ⊆ U) : LocalOrders G A σ :=
  fun C hc => h C (hc.trans ha)

theorem Good.turn_le (h : Good G U w) (p : Tri G U u v x)
    (q : Tri G U u v y) (hn : ¬G.Adj x y) : turn w u v x ≤ turn w u v y := by
  by_cases he : x = y
  · rw [he]
  have px := Walk.cons p.2.1.flip (Walk.one q.2.1)
  have qy := Walk.cons q.2.2 (Walk.one p.2.2.flip)
  have hc : ¬ wt w [(x,v),(v,y)] + wt w [(y,u),(u,x)] ≤ 1 :=
    fun ht => hn (h.circuit he px qy ht).2
  simp only [wt_cons,wt_nil] at hc
  have := h.rev p.2.1
  have := h.rev p.2.2
  unfold turn
  omega

theorem Extends.diamond (h : Extends G U σ) : Diamond G U σ := by
  obtain ⟨w,hw,hs⟩ := h
  intro u v x y p q hn
  rw [hs p,hs q]
  exact le_antisymm (hw.turn_le p q hn) (hw.turn_le q p (fun e => hn e.symm))

theorem Extends.ranked [Fintype V] (h : Extends G U σ) :
    ∃ r : V → ℕ, Function.Injective r ∧ Good G U (desc r) ∧ Shows G U σ (desc r) := by
  obtain ⟨w,hw,hs⟩ := h
  obtain ⟨r,hi,hr⟩ := hw.number
  have he : ∀ a b, Edge G U a b → desc r a b = w a b := by
    intro a b e
    unfold desc
    simp only [← hr a b e]
    rcases hw.bit e with h|h <;> simp [h]
  refine ⟨r,hi,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro a b e; rw [he _ _ e]; exact hw.nonneg e
  · intro a b e; rw [he _ _ e,he _ _ e.flip]; exact hw.rev e
  · intro a b l k hn p q
    rw [p.wt_congr he,q.wt_congr he]
    exact hw.circuit hn p q
  · intro a b c t
    rw [hs t,turn,turn,he _ _ t.1,he _ _ t.2.1,he _ _ t.2.2]

theorem Extends.localOrders [Fintype V] (h : Extends G U σ) : LocalOrders G U σ := by
  obtain ⟨r,hi,_,hs⟩ := h.ranked
  exact fun C hc _ _ => ⟨r,hi,hs.down hc⟩

theorem descOrient {r : V → ℕ} (hi : Function.Injective r) : Orient G U (desc r) := by
  constructor
  · intro a b _; unfold desc; split <;> omega
  · intro a b e
    have := hi.ne e.ne
    unfold desc; split_ifs <;> omega

theorem asc {r : V → ℕ} {l : Darts V} (h : Walk G U x y l)
    (hz : wt (desc r) l = 0) : x = y ∨ r x < r y := by
  induction h with
  | nil => exact .inl rfl
  | @cons x z y l e p ih =>
    rw [wt_cons] at hz
    have pos : 0 ≤ wt (desc r) l := by
      clear * - l r
      induction l with
      | nil => simp
      | cons a l ih => obtain ⟨u,v⟩ := a; rw [wt_cons,desc]; split <;> omega
    have hx : r x < r z := by rw [desc] at hz; split at hz <;> omega
    rw [desc,ite_eq_left hx] at hz
    rcases ih (by omega) with rfl|hh
    · exact .inr hx
    · exact .inr (hx.trans hh)

theorem cliqueExtends (h : LocalOrders G U σ) (hc : Clique G U) (hn : U.card ≤ 4) :
    Extends G U σ := by
  obtain ⟨r,hi,hs⟩ := h U (by rfl) hc hn
  have ho : Orient G U (desc r) := descOrient hi
  refine ⟨_,⟨ho,?_⟩,hs⟩
  intro a b l k hab p q ht
  refine ⟨?_,hc p.src p.dst hab⟩
  have := ho.walk p
  have := ho.walk q
  by_contra he
  have hu := (asc p (r := r) (by omega)).resolve_left hab
  have hv := (asc q (r := r) (by omega)).resolve_left hab.symm
  omega

theorem Good.turn_range (h : Good G U w) (p : Tri G U u v x) :
    1 ≤ turn w u v x ∧ turn w u v x ≤ 2 := by
  have hi := h.lower (.one p.1) (.cons p.2.1 (.one p.2.2)) p.1.ne
  have hj := h.lower (.one p.rev.1) (.cons p.rev.2.1 (.one p.rev.2.2)) p.rev.1.ne
  simp only [wt_cons,wt_nil] at hi hj
  have := h.rev p.1
  have := h.rev p.2.1
  have := h.rev p.2.2
  unfold turn; omega

theorem LocalOrders.triangle [DecidableEq V] (h : LocalOrders G U σ) (p : Tri G U u v x) :
    (σ u v x = 1 ∨ σ u v x = 2) ∧ σ u v x + σ v u x = 3 ∧ σ u v x = σ v x u := by
  let C := ({u,v,x} : Finset V)
  have hu := p.1.src
  have hv := p.1.dst
  have hx := p.2.1.dst
  have ha : C ⊆ U := by unfold C; fsets
  have hc : Clique G C := by
    have := p.1.adj
    have := p.2.1.adj
    have := p.2.2.adj
    unfold Clique
    simp only [C,mem_insert,mem_singleton]
    grind [SimpleGraph.Adj.symm]
  have hn : C.card ≤ 4 := by
    have := p.1.ne
    have := p.2.1.ne
    have := p.2.2.ne.symm
    simp [C, *]
  obtain ⟨w,hw,hs⟩ := cliqueExtends (h.down ha) hc hn
  have t : Tri G C u v x := ⟨⟨by simp [C],by simp [C],p.1.adj⟩,
    ⟨by simp [C],by simp [C],p.2.1.adj⟩,⟨by simp [C],by simp [C],p.2.2.adj⟩⟩
  rw [hs t,hs t.rev,hs t.rot]
  have := hw.rev t.1
  have := hw.rev t.2.1
  have := hw.rev t.2.2
  have hh := hw.turn_range t
  unfold turn at *
  omega
end PW

