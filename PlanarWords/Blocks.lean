module
public import PlanarWords.Dissection
public import PlanarWords.Result

/-!
# The paper's block and triangle decomposition

First separate disconnected components and split at single cut vertices.
An isolated vertex, a bridge, and the empty graph are exempt. On reaching
a two-connected block use only separating triangle cuts. The final theorem
starts with a spherical rotation system and ends at the literal predicate
that a list of vertices represents the graph.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U A B : Finset V}
  {P : Surface V}

/-- A tree of component and cut-vertex splits, followed on each block
by a dissection in an arbitrary chosen plane embedding. -/
inductive Blocks (G : SimpleGraph V) : {U : Finset V} → Pieces G U → Prop
  | tiny {U : Finset V} (cl : Clique G U) (n : U.card ≤ 2) :
      Blocks G (.small cl (Nat.le.step (Nat.le.step n)))
  | block {U : Finset V} {P : Surface V} {d : Pieces G U}
      (h : Dissection G P d) : Blocks G d
  | split {U A B : Finset V} {d : Pieces G A} {e : Pieces G B}
      (s : Split G U A B) (ha : A ⊂ U) (hb : B ⊂ U) (hs : (A ∩ B).card ≤ 1)
      (left : Blocks G d) (right : Blocks G e) : Blocks G (.join s d e)

theorem block_or_split (G : SimpleGraph V) (U : Finset V) :
    (Clique G U ∧ U.card ≤ 2) ∨ TwoConnected G U ∨
    ∃ A B, A ⊂ U ∧ B ⊂ U ∧ Split G U A B ∧ (A ∩ B).card ≤ 1 := by
  classical
  by_cases conn : ∀ x ∈ U, ∀ y ∈ U, ∃ l, Walk G U x y l
  · by_cases size : 3 ≤ U.card
    · right
      by_cases del : ∀ x ∈ U, ∀ a ∈ U.erase x, ∀ b ∈ U.erase x, ∃ l, Walk G (U.erase x) a b l
      · exact .inl ⟨size,conn,del⟩
      push Not at del
      obtain ⟨x,hx,a,ha,b,hb,hn⟩ := del
      rw [← sdiff_singleton_eq_erase] at ha hb hn
      obtain ⟨A,B,hA,hB,s,he⟩ := split_of_separator (singleton_subset_iff.mpr hx)
        (by simp [Clique]) ha hb hn
      exact .inr ⟨A,B,hA,hB,s,by simp [he]⟩
    · left
      refine ⟨?_,by omega⟩
      intro x y hx hy hn
      obtain ⟨l,p⟩ := conn x hx y hy
      cases p with
      | nil => exact (hn rfl).elim
      | @cons a b c l e _ =>
        by_cases he : b = y
        · exact he ▸ e.adj
        have hh : ({x,b,y} : Finset V) ⊆ U := by
          have := e.dst
          fsets
        have hcard := card_le_card hh
        simp [e.ne,he,hn] at hcard
        omega
  · push Not at conn
    obtain ⟨x,hx,y,hy,hn⟩ := conn
    obtain ⟨A,B,hA,hB,s,he⟩ := split_of_separator (empty_subset U) (G := G)
      (x := x) (y := y) (by simp [Clique]) (by simpa) (by simpa) (by simpa)
    exact .inr (.inr ⟨A,B,hA,hB,s,by simp [he]⟩)

theorem Plane.blocks (p : Plane P G U) : ∃ d : Pieces G U, Blocks G d := by
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    rcases block_or_split G U with ⟨cl,h⟩|h|⟨A,B,ha,hb,s,hs⟩
    · exact ⟨_,.tiny cl h⟩
    · obtain ⟨d,hd⟩ := h.dissect p
      exact ⟨d,.block hd⟩
    · obtain ⟨Q,pq⟩ := p.restrict s.left
      obtain ⟨R,pr⟩ := p.restrict s.right
      obtain ⟨d,hd⟩ := ih A ha pq
      obtain ⟨e,he⟩ := ih B hb pr
      exact ⟨_,.split s ha hb hs hd he⟩

theorem Blocks.bound {d : Pieces G U} (h : Blocks G d) : d.splits ≤ 2*U.card - 3 := by
  induction h with
  | tiny => simp [Pieces.splits]
  | block h => have := h.bound; omega
  | @split U A B d e s ha hb hs _ _ l r =>
    have he : A ∪ B = U := Subset.antisymm (union_subset s.left s.right)
      (fun _ hu => mem_union.mpr (s.cover hu))
    have hh := card_union_add_card_inter A B
    rw [he] at hh
    have := card_lt_card ha
    have := card_lt_card hb
    rw [Pieces.splits]
    omega

namespace Paper
variable [Fintype V]

theorem block_criterion (hp : SpherePlanar G) :
    (∃ d : Pieces G univ, Blocks G d) ∧
    (∀ d : Pieces G univ, Blocks G d →
      d.splits ≤ 2 * Fintype.card V - 3 ∧
      ((∃ w : List V, G.WordRepresents w) ↔ ∃ s, passes d s) ∧
      (∀ s, passes d s ↔ ∃ r : V → ℕ, Function.Injective r ∧
        (direct G univ (desc r)).IsSemiTransitiveOrientationOf G ∧
        ∀ ⦃x y z⦄, Tri G univ x y z → s x y z = encode (turn (desc r)) x y z)) ∧
    (∀ d d' : Pieces G univ, Blocks G d → Blocks G d' → ∀ s, passes d s ↔ passes d' s) := by
  obtain ⟨_,⟨e⟩⟩ := hp.embedding
  refine ⟨e.plane.blocks,fun d hd => ⟨?_,theorem_one d,realization d⟩,
    fun d d' _ _ => independent d d'⟩
  simpa only [card_univ] using hd.bound
end Paper
end PW
