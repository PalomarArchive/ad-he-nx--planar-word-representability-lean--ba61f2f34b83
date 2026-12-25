module
public import PlanarWords.Terminal
public import PlanarWords.Glue
public import PlanarWords.Words

/-!
# Recognition by local orders and face partitions

Any complete decomposition is allowed. In particular, different terminal
embeddings and different choices of separator give the same answer for
each prescribed set of triangle signs.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {σ : Signs V}

inductive Pieces (G : SimpleGraph V) : Finset V → Type
  | small {U : Finset V} (cl : Clique G U) (sz : U.card ≤ 4) : Pieces G U
  | leaf {U : Finset V} (P : Surface V) (h : Terminal P G U) : Pieces G U
  | join {U A B : Finset V} (s : Split G U A B) (left : Pieces G A)
      (right : Pieces G B) : Pieces G U

namespace Pieces
def faces (σ : Signs V) : {U : Finset V} → Pieces G U → Prop
  | _, .small _ _ => True
  | _, .leaf _ h => h.Pass σ
  | _, .join _ l r => faces σ l ∧ faces σ r

def passes (d : Pieces G U) (σ : Signs V) :=
  Diamond G U σ ∧ LocalOrders G U σ ∧ d.faces σ

theorem extend (d : Pieces G U) : d.passes σ → Extends G U σ := by
  induction d with
  | small hc hn => exact fun hh => cliqueExtends hh.2.1 hc hn
  | leaf P h => exact fun hh => h.extends_of_pass hh.1 hh.2.1 hh.2.2
  | join s _ _ hl hr =>
    rintro ⟨hd,hk,hf⟩
    exact glue s hd (hl ⟨hd.down s.left,hk.down s.left,hf.1⟩)
      (hr ⟨hd.down s.right,hk.down s.right,hf.2⟩)

theorem check (d : Pieces G U) (h : Extends G U σ) : d.passes σ := by
  refine ⟨h.diamond,h.localOrders,?_⟩
  induction d with
  | small => trivial
  | leaf P t => exact t.of_extends h
  | join s _ _ hl hr => exact ⟨hl (h.down s.left),hr (h.down s.right)⟩

theorem iff_extends (d : Pieces G U) : d.passes σ ↔ Extends G U σ :=
  ⟨d.extend,d.check⟩

theorem independent (d d' : Pieces G U) (σ : Signs V) : d.passes σ ↔ d'.passes σ :=
  d.iff_extends.trans d'.iff_extends.symm
end Pieces

/-- Fixed-prescription form of Theorem 1. The injective numbering is a
linear vertex order. The chosen orientation is exactly its forward order. -/
theorem prescription (d : Pieces G univ) (σ : Signs V) :
    d.passes σ ↔ ∃ r : V → ℕ, Function.Injective r ∧
      (direct G univ (desc r)).IsSemiTransitiveOrientationOf G ∧
      Shows G univ σ (desc r) := by
  constructor
  · intro hp
    obtain ⟨r,hi,hg,hs⟩ := (d.extend hp).ranked
    exact ⟨r,hi,hg.toSemi,hs⟩
  · rintro ⟨r,hi,hg,hs⟩
    apply d.check
    refine ⟨desc r,?_,hs⟩
    have o : Orient G univ (desc r) := descOrient hi
    have hh : ∀ a b, Edge G univ a b → desc r a b = 0 →
        (direct G univ (desc r)).Adj a b := fun _ _ e hz => ⟨e,hz⟩
    exact good_of_agreement hg o hh

/-- Both directions apply to the actual word predicate on the original
simple graph, with no bound on its number of vertices. -/
theorem characterization (d : Pieces G univ) :
    G.IsWordRepresentable ↔ ∃ σ, d.passes σ := by
  rw [word_iff_good]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨turn w,d.check ⟨w,hw,fun _ _ _ _ => rfl⟩⟩
  · rintro ⟨σ,hσ⟩
    obtain ⟨w,hw,_⟩ := d.extend hσ
    exact ⟨w,hw⟩
end PW

