module
public import PlanarWords.DistanceRows
/-! An actual orientation gives an exact integral table. -/
@[expose] public section
noncomputable section
namespace PW.Distance
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {w : Weight V} {σ : Signs V}

def fill (G : SimpleGraph V) [DecidableRel G.Adj] (w : Weight V) : Table V
  | (none,x,y) => dist G w x y
  | (some a,b,c) =>
    if a = b then
      if b = c ∨ G.Adj b c then 0 else dist G w b c + dist G w c b - 2
    else dist G w a b + dist G w b c - dist G w a c

theorem fill_bound (h : Good G univ w) (j : Col V) :
    0 ≤ fill G w j ∧ fill G w j ≤ 4 := by
  obtain ⟨_|a,b,c⟩ := j
  · rw [fill]; have := dist_range G w b c; omega
  · rw [fill]
    have := dist_range G w a b
    have := dist_range G w b c
    have := dist_range G w c b
    have := dist_range G w a c
    have := h.triangle_dist a b c
    split
    · split
      · omega
      · rename_i hn; have := h.dist_far (not_or.mp hn).1 (not_or.mp hn).2; omega
    · omega

theorem fill_eq (h : Good G univ w) (hs : Shows G univ σ w) (r : Row V) :
    lhs G (fill G w) r = target G σ 1 r := by
  obtain ⟨_|⟨b,x⟩,y,z⟩ := r
  · by_cases he : y = z
    · simp [lhs,target,he]
    by_cases ha : G.Adj y z
    · have e : Edge G univ y z := ⟨mem_univ _,mem_univ _,ha⟩
      simp [lhs,target,he,ha,varAt,fill,h.dist_edge e,h.dist_edge e.flip,h.rev e]
    · simp [lhs,target,he,ha,varAt,slack,fill]
  · cases b
    · rw [lhs,target]; split
      · rename_i he
        simp [fill,varAt,slack,he.1]
      · rfl
    · by_cases he : triangleAt G x y z
      · have ht := (triangleAt_iff G x y z).mp he
        simp [lhs,target,he,varAt,fill,h.dist_edge ht.1,h.dist_edge ht.2.1,h.dist_edge ht.2.2,
          hs ht,turn]
      · simp [lhs,target,he]

theorem scaled_eq (C : ℤ) (z : Table V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : Listing V) (σ : Signs V) (r : Row V) :
    (box G l σ).dot (entry G r) (fun j => C * z j) = C * lhs G z r := by
  rw [← read_row G l σ r z,BoxSystem.dot,BoxSystem.dot,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] in
theorem scaled_target (C : ℤ) (r : Row V) :
    C * target G σ 1 r = target G σ C r := by
  obtain ⟨_|⟨b,x⟩,y,z⟩ := r
  · simp only [target]; split_ifs <;> ring
  · cases b <;> simp only [target] <;> (try split_ifs) <;> ring

theorem exact_point (l : Listing V) (h : Extends G univ σ) :
    ∃ z, (box G l σ).exactPoint z := by
  obtain ⟨w,hw,hs⟩ := h
  let C := (precision V : ℤ)
  refine ⟨fun j => C * fill G w j,?_,?_⟩
  · intro j _
    have := fill_bound hw j
    have hc : 0 ≤ C := by unfold C; omega
    change 0 ≤ C * fill G w j ∧ C * fill G w j ≤ ((4 * precision V : ℕ) : ℤ)
    push_cast
    rw [mul_comm (4:ℤ)]
    exact ⟨mul_nonneg hc this.1,mul_le_mul_of_nonneg_left this.2 hc⟩
  · intro i _
    change (box G l σ).dot (entry G i) _ = target G σ C i
    rw [scaled_eq,fill_eq hw hs,scaled_target]
end PW.Distance
