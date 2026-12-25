module
public import PlanarWords.Adjusted
public import PlanarWords.TreeSize

/-! Any approximately feasible distance table forces exact partition
inequalities. This implication uses planarity only in the proof. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {d : Weight V} {σ : Signs V} {C R : ℤ}

namespace Plane
variable (p : Plane P G U)

def outScaled (C : ℤ) (d : Weight V) :=
  p.net.load C (fun j => C - d j.2.1 j.2.2) none

theorem scaled_identity (C : ℤ) (d : Weight V) (S : Faces) :
    wt (adjusted C d) (P.rim G U S) = C * p.net.g S - mass (p.outScaled C d) S := by
  rw [rim_weight,outScaled,p.net.load_sum,Net.g,hits,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ he
  obtain ⟨e,hr⟩ := mem_reps.mp he
  change ref x y at hr
  have hn : ¬ref y x := fun h => (revRef e.ne).mp h hr
  by_cases hx : P.left x y ∈ S <;> by_cases hy : P.left y x ∈ S <;>
    simp [net,cost,adjusted,hr,hn,touched,mark,hx,hy]

omit [DecidableEq V] in
theorem rim_limit (P : Surface V) (G : SimpleGraph V) (U : Finset V) (S : Faces) :
    (P.rim G U S).length ≤ Fintype.card V * Fintype.card V + 1 := by
  simp only [Surface.rim,length_toList]
  exact (card_le_univ _).trans (by rw [Fintype.card_prod]; omega)
end Plane

namespace Approx
variable (h : Approx G σ C R d)
include h

theorem demand (t : Terminal P G U) {a : Vector} (ha : TriangleData P G U σ a)
    (i : ℕ) (hi : i ∈ P.W G U) :
    C * a i - 4*R ≤ t.plane.outScaled C d i ∧
      t.plane.outScaled C d i ≤ C * a i + 4*R := by
  obtain ⟨x,y,z,tri,hp⟩ := face_triangle t.plane hi
  have h₀ := h.tri _ _ _ (tri.up (subset_univ _))
  have h₁ := h.adjust tri.1
  have h₂ := h.adjust tri.2.1
  have h₃ := h.adjust tri.2.2
  have hg : t.plane.net.g {i} = t.plane.net.degree i := by
    rw [Net.g,hits,Net.degree,loadAt,loadAt,← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    have := t.noLoop _ _ (mem_reps.mp he).1
    simp only [touched,mark,mem_singleton,Plane.net]; split_ifs <;> grind
  have hh := t.plane.scaled_identity C d {i}
  rw [hg,t.plane.degree_eq i t.noLoop,← t.plane.rim_size {i},(mem_W.mp hi).2,
    wt_perm hp,wt_triangle] at hh
  simp only [mass,sum_singleton,Nat.cast_ofNat] at hh
  rw [ha i (mem_W.mp hi).1 x y z tri hp,mul_sub]
  unfold turn at hh h₀
  omega

theorem aggregate (t : Terminal P G U) {a : Vector} (ha : TriangleData P G U σ a)
    (L : Faces) (hl : L ⊆ P.W G U) :
    C * mass a L - (L.card : ℤ)*(4*R) ≤ mass (t.plane.outScaled C d) L ∧
    mass (t.plane.outScaled C d) L ≤ C * mass a L + (L.card : ℤ)*(4*R) := by
  have h₁ := sum_le_sum (s := L) (fun i hi => (h.demand t ha i (hl hi)).1)
  have h₂ := sum_le_sum (s := L) (fun i hi => (h.demand t ha i (hl hi)).2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₂
  exact ⟨h₁,h₂⟩

end Approx
end PW
