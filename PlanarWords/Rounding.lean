module
public import PlanarWords.ChainOrders
public import PlanarWords.Existence

/-! Lifting the face-weight certificate to one word. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {B : Darts V → ℝ} {P : Surface V} {b : RealVector}

namespace Net
variable {β : Type} (D : Net β)
theorem degree_sum (S : Faces) :
    mass D.degree S = 2 * D.g S - D.size S := by
  have hh : mass D.degree S = mass (loadAt D.E D.L) S + mass (loadAt D.E D.R) S :=
    sum_add_distrib
  rw [hh,mass_load,mass_load,← sum_add_distrib,D.size_sum,g,hits,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  have := D.left e he
  have := D.right e he
  simp only [mark,boundary,touched,mem_sdiff]
  split_ifs <;> grind

def liftVector (b : RealVector) : RealVector := fun i => ((D.degree i : ℝ) + b i)/2

theorem lift_sum (b : RealVector) (S : Faces) :
    total (D.liftVector b) S = ((2 * (D.g S : ℝ) - (D.size S : ℝ)) + total b S) / 2 := by
  unfold total liftVector
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_add_distrib,← Int.cast_sum,← mass,degree_sum]
  push_cast
  rfl

theorem lift_total (hb : total b D.F = 0) : total (D.liftVector b) D.F = (D.m : ℝ) := by
  have hg : D.g D.F = D.m := by
    have hu : ∀ e ∈ D.E, touched (D.L e) (D.R e) D.F = 1 :=
      fun e he => by simp [touched,D.left e he]
    unfold g hits; rw [sum_congr rfl hu]; simp [m]
  have hz : D.g (D.F \ D.F) = 0 := by simp [g,hits,touched]
  rw [lift_sum,hb,size,hg,hz]; push_cast; ring
end Net

theorem Fractional.pass (f : Fractional G U B) (h : Terminal P G U) :
    h.Pass (induced B) := by
  let D := h.plane.net
  let z := facesOf P G U B
  let a : Vector := fun i => if z i = 1 then 2 else 1
  have data : TriangleData P G U (induced B) a := by
    intro i _ x y t tr he
    have eq : z i = B (triangle x y t) := f.perm (h.plane.rim_circ _) he
    simp only [a,eq,induced]
    split <;> norm_num
  have pr := h.prescribed f.diamond f.localOrders data
  refine ⟨a,data,D.test_of_real pr.subset (D.lift_total (f.sum_zero h.plane)) ?_ ?_⟩
  · intro i hi
    obtain ⟨x,y,t,tr,he⟩ := face_triangle h.plane hi
    have eq : z i = B (triangle x y t) := f.perm (h.plane.rim_circ _) he
    have hd : D.degree i = 3 := pr.deg i hi
    change D.liftVector z i = (a i : ℝ)
    rw [Net.liftVector,hd,eq,f.signed tr,data i (mem_W.mp hi).1 _ _ _ tr he]
    push_cast; ring
  · intro S hs hm
    have hh := f.cut h.noFour (h.plane.rim_circ S) (h.mixed_length hs hm)
    rw [f.rim h.plane,← Int.cast_natCast,h.plane.rim_size] at hh
    change total z S ≤ (D.size S : ℝ) - 4 at hh
    change total (D.liftVector z) S ≤ (D.g S : ℝ) - 2
    rw [D.lift_sum]; linarith

theorem Fractional.extendsSigns (f : Fractional G U B) (d : Pieces G U) :
    Extends G U (induced B) := by
  induction d with
  | small hc hn => exact cliqueExtends f.localOrders hc hn
  | leaf P h => exact h.extends_of_pass f.diamond f.localOrders (f.pass h)
  | join s _ _ hl hr => exact glue s f.diamond (hl (f.restrict s.left)) (hr (f.restrict s.right))

theorem word_of_face_weights (p : Plane P G univ) (h : FaceWeights P G univ b) :
    G.IsWordRepresentable := by
  obtain ⟨B,hf⟩ := fractional_of_weights p h
  obtain ⟨d⟩ := p.decompose
  obtain ⟨w,hw,_⟩ := hf.extendsSigns d
  exact (word_iff_good G).mpr ⟨w,hw⟩
end PW

