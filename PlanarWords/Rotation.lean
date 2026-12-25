module
public import PlanarWords.Euler
public import PlanarWords.Existence

/-!
# An elementary sufficient input for the characterization

A rotation system describes the oriented embedding. Each vertex permutation
is one cycle on the neighbors. Consecutive darts of a face have the same
label. Disconnected components may share a face. Roots meet all components.
Euler's count is written as |E| + 1 + |roots| = |V| + |faces|.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Surface V}
  {U : Finset V}

structure Rotation (P : Surface V) (G : SimpleGraph V) (U : Finset V) where
  next : V → V ≃ V
  preserves : ∀ x y, Edge G U x (next x y) ↔ Edge G U x y
  cycle : ∀ x y t, Edge G U x y → Edge G U x t → ∃ n : ℕ, (next x)^[n] y = t
  face : ∀ x y, Edge G U x y → P.left x y = P.left (next x y) x

namespace Rotation
variable (r : Rotation P G U)

omit [DecidableEq V] [Fintype V] in
include r in
theorem link (x : V) (z : Vector) (hz : ∀ y, Edge G U x y → z (P.left x y) = z (P.left y x))
    (y t : V) (ey : Edge G U x y) (et : Edge G U x t) :
    z (P.left x y) = z (P.left x t) := by
  obtain ⟨n,rfl⟩ := r.cycle x y t ey et
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at et ⊢
    have e := (r.preserves _ _).mp et
    exact (ih e).trans ((congrArg z (r.face _ _ e)).trans (hz _ et).symm)

omit [DecidableEq V] in
include r in
theorem orthogonal (z : Vector) : Orthogonal G U (diff P z) := by
  intro t
  let c (e : V × V) := z (P.left e.1 e.2) * (t e.1 - t e.2)
  have hs : ∑ e ∈ darts G U, z (P.left e.1 e.2) * t e.1 =
      ∑ e ∈ darts G U, z (P.left e.1 e.2) * t e.2 := by
    refine sum_bij' (fun e _ => (r.next e.1 e.2,e.1)) (fun e _ => (e.2,(r.next e.2).symm e.1))
      ?_ ?_ ?_ ?_ ?_
    · intro e he
      apply mem_darts.mpr
      exact ((r.preserves _ _).mpr (mem_darts.mp he)).flip
    · intro e he
      apply mem_darts.mpr
      apply (r.preserves _ _).mp
      simpa using (mem_darts.mp he).flip
    · intro e _; simp
    · intro e _; simp
    · intro e he
      simp only [← r.face _ _ (mem_darts.mp he)]
  have he : ∑ e ∈ darts G U, c e = 0 := by
    simp only [c,mul_sub,sum_sub_distrib,hs,sub_self]
  rw [pairDarts] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  simp only [c,diff,Prod.swap]
  rw [← neg_sub (t x) (t y),mul_neg,sub_mul,sub_eq_add_neg]
end Rotation

structure SphereEmbedding (P : Surface V) (G : SimpleGraph V) (U : Finset V)
    extends Rotation P G U where
  roots : Finset V
  sub : roots ⊆ U
  meets : Reaches U roots (reps G U) Prod.fst Prod.snd
  hasFace : P.faces.Nonempty
  incident : ∀ ⦃x y⦄, Edge G U x y → P.left x y ∈ P.faces
  dualConnected : ∀ z : Vector, (∀ x y, Edge G U x y → z (P.left x y) = z (P.left y x)) →
    ∀ i ∈ P.faces, ∀ j ∈ P.faces, z i = z j
  euler : (reps G U).card + 1 + roots.card = U.card + P.faces.card

theorem SphereEmbedding.plane (e : SphereEmbedding P G U) : Plane P G U where
  incident := e.incident
  balance := balance_of_orth e.orthogonal
  link := e.link
  connected := e.dualConnected
  winding := fun _ hl hb => winding_of_euler e.incident e.dualConnected e.orthogonal
    e.hasFace e.sub e.meets e.euler.le hl hb

theorem SphereEmbedding.planar (e : SphereEmbedding P G univ) : Planar G := ⟨_,e.plane⟩

/-- The unbounded characterization with a concrete list of letters on
the left. The right side has no quantification over orientations or words. -/
theorem theorem_one (e : SphereEmbedding P G univ) :
    (∃ w : List V, G.WordRepresents w) ↔
      ∃ (d : Pieces G univ) (σ : Signs V), d.passes σ := by
  rw [← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents]
  exact (exists_passing_iff e.planar).symm
end PW

