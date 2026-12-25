module
public import PlanarWords.WheelFailure

/-!
# Sharpness of the partition size (Theorem 8)

The witness is explicit. For t ≥ 3 the wheel construction uses 3t+1
vertices and 7t−1 edges. We quantify over the actual terminal test,
with W and T computed from the embedding.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset Wheel

def Sharp {V : Type} [DecidableEq V] [Fintype V] (P : Surface V) (G : SimpleGraph V)
    (t : ℕ) :=
  ∃ (h : Terminal P G univ) (σ : Signs V) (a : Vector),
    let N := h.plane.net
    let W := P.W G univ
    let T := N.T W
    let passes := Checks T (N.K W a) (N.bound W a)
    T.card = t ∧ NoFour G univ ∧ Diamond G univ σ ∧ LocalOrders G univ σ ∧
    TriangleData P G univ σ a ∧
    (∀ l, Parts T l → 2 ≤ l.length → l.length < t → passes l) ∧
    ¬passes (T.toList.map fun i => {i}) ∧ ¬G.IsWordRepresentable

theorem Wheel.sharp (n : ℕ) : Sharp (surface n) (graph n) (n+3) := by
  refine ⟨terminal n,signs n,values,?_⟩
  dsimp only
  rw [white]
  change ((D n).T (labels n)).card = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    (∀ l, Parts ((D n).T (labels n)) l → 2 ≤ l.length → l.length < n+3 →
      Checks ((D n).T (labels n)) ((D n).K (labels n) values) ((D n).bound (labels n) values) l) ∧
    ¬Checks ((D n).T (labels n)) ((D n).K (labels n) values) ((D n).bound (labels n) values)
      (((D n).T (labels n)).toList.map fun i => {i}) ∧ _
  rw [terminals]
  refine ⟨holes_card n,no_four n,diamond n,orders n,data n,?_,?_,nonword n⟩
  · intro l hl h₂ ht
    exact passes_smaller l hl h₂ (by rwa [holes_card])
  · have hh := (terminal n).prescribed (diamond n) (orders n) (data n)
    rw [white] at hh
    exact fails hh

/-- For every t ≥ 3, a concrete K₄-free terminal piece witnessing that
testing partitions with at most t−1 blocks does not suffice. -/
theorem theorem_eight (t : ℕ) (ht : 3 ≤ t) :
    Sharp (surface (t-3)) (graph (t-3)) t := by
  have hh := Wheel.sharp (t-3)
  rwa [Nat.sub_add_cancel ht] at hh

end PW

