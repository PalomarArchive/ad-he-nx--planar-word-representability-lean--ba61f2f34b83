module
public import PlanarWords.MetricCut

/-! A uniform polynomial scale suffices for all pieces. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
namespace Distance
def square (n : ℕ) := n*n+1
def margin (n r : ℕ) := square n * (4*r)
def scale (n r : ℕ) := margin n r + square n * (3 * margin n r) + 1
end Distance
open Distance
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {d : Weight V} {σ : Signs V} {r : ℕ}

namespace Approx
variable (h : Approx G σ (Distance.scale (Fintype.card V) r) (r : ℤ) d)
include h

theorem leaf (t : Terminal P G U) (hk : LocalOrders G U σ) : t.Pass σ := by
  let n := Fintype.card V
  let C := (Distance.scale n r : ℤ)
  let R := (margin n r : ℤ)
  have hw : P.W G U ⊆ t.plane.net.F := fun _ hi => (mem_W.mp hi).1
  have hf : t.plane.net.F.card ≤ square n := face_limit t.plane
  have hn : (0 : ℤ) ≤ R := by unfold R; omega
  have gap : R + t.plane.net.F.card * (3*R) < C := by
    have := mul_le_mul_of_nonneg_right
      (show (t.plane.net.F.card : ℤ) ≤ square n by exact_mod_cast hf)
      (show 0 ≤ 3*R by omega)
    simp only [C,Distance.scale,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    unfold R at *; omega
  have ha := demands_data P hk
  refine ⟨_,ha,t.plane.net.test_of_approx (x := t.plane.outScaled C d) hw
    h.scale hn gap (t.plane.net.load_eq_m _ _ _) ?_ ?_⟩
  · intro L hl
    have hh := h.aggregate t ha L hl
    have hc := (card_le_card (hl.trans hw)).trans hf
    have hu : (L.card : ℤ) * (4*r) ≤ R := by
      unfold R margin
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by omega)
    unfold C n at *
    omega
  · intro S hs hm
    have hh := h.cut t.noFour (P.legal _ _ _) (t.plane.balance S) (t.mixed_length hs hm)
    rw [toll_eq,t.plane.scaled_identity] at hh
    have hu : ((P.rim G U S).length : ℤ) * (3*r) ≤ R := by
      unfold R margin
      push_cast
      apply mul_le_mul _ _ (by omega) (by omega)
      · exact_mod_cast Plane.rim_limit P G U S
      · omega
    rw [mul_sub]
    unfold C n at *
    omega

theorem faces (a : Pieces G U) (hk : LocalOrders G U σ) : a.faces σ := by
  induction a with
  | small => trivial
  | leaf _ t => exact h.leaf t hk
  | join s _ _ l r => exact ⟨l (hk.down s.left),r (hk.down s.right)⟩

theorem exact_of_approx (p : Planar G) (hd : Diamond G univ σ) (hk : LocalOrders G univ σ) :
    Extends G univ σ := by
  obtain ⟨_,hp⟩ := p
  obtain ⟨a⟩ := hp.decompose
  exact a.extend ⟨hd,hk,h.faces a hk⟩
end Approx
end PW
