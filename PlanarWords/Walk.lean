module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PlanarWords.Partition

/-! Edges have cost zero in the chosen direction, one in the reverse
direction. A walk is stored by its list of directed edge traversals. -/
@[expose] public section
namespace PW
variable {V : Type} {G : SimpleGraph V} {U A B : Finset V} {u v x y z : V}

abbrev Weight (V : Type) := V → V → ℤ
abbrev Darts (V : Type) := List (V × V)
def wt (w : Weight V) (l : Darts V) : ℤ := (l.map fun e => w e.1 e.2).sum

variable {w : Weight V} {l k : Darts V}

@[simp] theorem wt_nil : wt w [] = 0 := rfl
@[simp] theorem wt_cons : wt w ((u,v)::l) = w u v + wt w l := by simp [wt]
@[simp] theorem wt_append : wt w (l ++ k) = wt w l + wt w k := by simp [wt]

structure Edge (G : SimpleGraph V) (U : Finset V) (x y : V) : Prop where
  src : x ∈ U
  dst : y ∈ U
  adj : G.Adj x y

theorem Edge.flip (h : Edge G U x y) : Edge G U y x := ⟨h.dst,h.src,h.adj.symm⟩
theorem Edge.ne (h : Edge G U x y) : x ≠ y := h.adj.ne
theorem Edge.up (h : Edge G A x y) (ha : A ⊆ B) : Edge G B x y := ⟨ha h.src,ha h.dst,h.adj⟩

inductive Walk (G : SimpleGraph V) (U : Finset V) : V → V → Darts V → Prop
  | nil {x : V} : x ∈ U → Walk G U x x []
  | cons {x y z : V} {l : Darts V} : Edge G U x y → Walk G U y z l → Walk G U x z ((x,y)::l)

namespace Walk
theorem one (e : Edge G U x y) : Walk G U x y [(x,y)] := .cons e (.nil e.dst)
theorem src (h : Walk G U x y l) : x ∈ U := by cases h with
  | nil h => exact h
  | cons e _ => exact e.src

theorem dst (h : Walk G U x y l) : y ∈ U := by induction h with
  | nil h => exact h
  | cons _ _ ih => exact ih

theorem up (h : Walk G A x y l) (ha : A ⊆ B) : Walk G B x y l := by
  induction h with
  | nil h => exact .nil (ha h)
  | cons e _ ih => exact .cons (e.up ha) ih

theorem append (h : Walk G U x y l) (q : Walk G U y z k) : Walk G U x z (l ++ k) := by
  induction h with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem eq_nil (h : Walk G U x y []) : x = y := by cases h; rfl

theorem nonempty (h : Walk G U x y l) (hn : x ≠ y) : 1 ≤ l.length := by
  cases h with
  | nil => contradiction
  | cons => simp

theorem two (h : Walk G U x y l) (hn : x ≠ y) (ha : ¬ G.Adj x y) : 2 ≤ l.length := by
  cases h with
  | nil => contradiction
  | cons e q =>
    cases q with
    | nil => exact (ha e.adj).elim
    | cons => simp

theorem wt_congr {w' : Weight V} (h : Walk G U x y l)
    (he : ∀ a b, Edge G U a b → w a b = w' a b) : wt w l = wt w' l := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [wt_cons,wt_cons,he _ _ e,ih]
end Walk

structure Orient (G : SimpleGraph V) (U : Finset V) (w : Weight V) : Prop where
  nonneg : ∀ {x y}, Edge G U x y → 0 ≤ w x y
  rev : ∀ {x y}, Edge G U x y → w x y + w y x = 1

theorem Orient.bit (h : Orient G U w) (e : Edge G U x y) : w x y = 0 ∨ w x y = 1 := by
  have := h.rev e
  have := h.nonneg e
  have := h.nonneg e.flip
  omega

theorem Orient.walk (h : Orient G U w) (p : Walk G U x y l) : 0 ≤ wt w l := by
  induction p with
  | nil => simp
  | cons e _ ih => rw [wt_cons]; exact add_nonneg (h.nonneg e) ih

/-- Two distinct vertices on a closed walk of cost at most one must be
adjacent. Cost zero is forbidden even when the vertices are adjacent. -/
structure Good (G : SimpleGraph V) (U : Finset V) (w : Weight V)  : Prop extends Orient G U w where
  circuit : ∀ {x y : V} {l k : Darts V}, x ≠ y → Walk G U x y l → Walk G U y x k →
    wt w l + wt w k ≤ 1 → wt w l + wt w k = 1 ∧ G.Adj x y

theorem Good.lower (h : Good G U w) (p : Walk G U x y l) (q : Walk G U y x k)
    (hn : x ≠ y) : 1 ≤ wt w l + wt w k := by
  by_contra! hlt
  have := (h.circuit hn p q hlt.le).1
  omega

theorem Good.shortest (h : Good G U w) (e : Edge G U x y) (p : Walk G U x y l) :
    w x y ≤ wt w l := by
  have hh := h.lower p (Walk.one e.flip) e.ne
  simp at hh
  have := h.rev e
  omega

theorem Good.restrict (h : Good G U w) (ha : A ⊆ U) : Good G A w where
  nonneg := fun e => h.nonneg (e.up ha)
  rev := fun e => h.rev (e.up ha)
  circuit := fun hn p q => h.circuit hn (p.up ha) (q.up ha)

end PW
