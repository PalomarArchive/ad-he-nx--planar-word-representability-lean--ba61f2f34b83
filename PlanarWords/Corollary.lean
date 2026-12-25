module
public import PlanarWords.Rounding

/-! The converse construction for Corollary 7. A directed edge
contributes +1 to its left face and −1 to its right face. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} {G : SimpleGraph V} {U : Finset V}
  {l : Darts V} {P : Surface V} {w : Weight V} {x y : V}

def back (w : Weight V) : Weight V := fun x y => w y x
def imb (w : Weight V) : Weight V := fun x y => w y x - w x y

theorem Walk.backwards (p : Walk G U x y l) (w : Weight V) :
    ∃ k, Walk G U y x k ∧ wt w k = wt (back w) l := by
  induction p with
  | nil h => exact ⟨[],.nil h,rfl⟩
  | cons e _ ih =>
    obtain ⟨k,q,hk⟩ := ih
    exact ⟨_,q.append (.one e.flip),by simp [hk,back,add_comm]⟩

theorem Good.backwards (h : Good G U w) : Good G U (back w) := by
  refine ⟨⟨fun e => h.nonneg e.flip,fun e => h.rev e.flip⟩,?_⟩
  intro x y l k hn p q hc
  obtain ⟨l',p',hp⟩ := p.backwards w
  obtain ⟨k',q',hq⟩ := q.backwards w
  rw [← hp,← hq] at hc ⊢
  obtain ⟨he,ha⟩ := h.circuit hn.symm p' q' hc
  exact ⟨he,ha.symm⟩

theorem imbalance (h : Orient G U w) (hl : Legal G U l) :
    wt (imb w) l = l.length - 2*wt w l ∧ wt w l + wt (back w) l = l.length := by
  induction l with
  | nil => simp
  | cons e k ih =>
    obtain ⟨u,v⟩ := e
    have := h.rev (hl (u,v) (by simp))
    specialize ih fun e he => hl _ (List.mem_cons_of_mem _ he)
    simp only [wt_cons,List.length_cons,imb,back,Nat.cast_add,Nat.cast_one] at *
    omega

theorem imb_bounds (h : Good G U w) (hs : SimpleCycle G U l) :
    CycleBound G l (wt (imb w) l : ℝ) := by
  obtain ⟨⟨x,p⟩,_,hn⟩ := hs
  have he : l ≠ [] := by intro hh; simp [hh] at hn
  have hh := imbalance h.toOrient p.legal
  have := h.closed p he
  have := h.backwards.closed p he
  constructor
  · have hb : |wt (imb w) l| ≤ (l.length : ℤ) - 2 := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast hb
  · intro hn'
    have h₁ : ¬ wt w l ≤ 1 := fun ht => hn' (h.complete p ht)
    have h₂ : ¬ wt (back w) l ≤ 1 := fun ht => hn' (h.backwards.complete p ht)
    have hb : |wt (imb w) l| ≤ (l.length : ℤ) - 4 := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast hb

variable [DecidableEq V] [Fintype V]

theorem imb_flux (hl : Legal G U l) (w : Weight V) :
    wt (imb w) l = ∑ e ∈ reps G U, flux l e.1 e.2 * imb w e.1 e.2 := by
  rw [tally hl,pairDarts]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  simp only [Prod.swap,imb,flux]
  ring

def faceImbalance (P : Surface V) (G : SimpleGraph V) (U : Finset V) (w : Weight V) :
    RealVector := fun i => wt (imb w) (P.rim G U {i})

theorem imb_eval (p : Plane P G U) (w : Weight V) (z : Vector) :
    evaluate P.faces (faceImbalance P G U w) z =
    ∑ e ∈ reps G U, ((diff P z e.1 e.2 : ℤ) : ℝ) * (imb w e.1 e.2 : ℝ) := by
  unfold evaluate faceImbalance
  simp_rw [fun i => imb_flux (P.legal G U {i}) w,Int.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have h := (mem_reps.mp he).1
  simp_rw [fun i => flux_rim (P := P) {i} h,Int.cast_mul,Int.cast_sub,← mul_assoc,← sum_mul]
  congr 1
  simp [diff,mark,mul_sub,sum_sub_distrib,mul_ite,p.incident h,p.incident h.flip]

theorem weight_identity (p : Plane P G U) (hl : Legal G U l) (w : Weight V)
    (z : Vector) (hz : Winds P G U l z) :
    evaluate P.faces (faceImbalance P G U w) z = (wt (imb w) l : ℝ) := by
  rw [imb_eval p,imb_flux hl,Int.cast_sum]
  apply sum_congr rfl
  intro e he
  rw [Int.cast_mul,hz _ _ (mem_reps.mp he).1]

theorem weights_of_good (p : Plane P G U) (h : Good G U w) :
    FaceWeights P G U (faceImbalance P G U w) := by
  refine ⟨?_,?_,?_⟩
  · have hh := weight_identity (l := []) p (by simp [Legal]) w (fun _ => 1)
      (by intro x y _; simp [diff,flux])
    simpa [evaluate,total] using hh
  · intro l hs z hz
    obtain ⟨x,p'⟩ := hs.1
    rw [weight_identity p p'.legal _ z hz]
    exact imb_bounds h hs
  · intro a b c t z hz
    rw [weight_identity p t.walk.legal _ z hz,(imbalance h.toOrient t.walk.legal).1,wt_triangle]
    have hh := h.turn_range t
    rcases (show turn w a b c = 1 ∨ turn w a b c = 2 by omega) with ht|ht <;>
      norm_num [triangle,ht]

/-- Corollary 7. No restriction to a particular block size is necessary
when all face evaluations are made by winding numbers. -/
theorem corollary_seven (p : Plane P G univ) :
    G.IsWordRepresentable ↔ ∃ b, FaceWeights P G univ b := by
  constructor
  · intro hw
    obtain ⟨w,h⟩ := (word_iff_good G).mp hw
    exact ⟨_,weights_of_good p h⟩
  · rintro ⟨b,hb⟩
    exact word_of_face_weights p hb
end PW

