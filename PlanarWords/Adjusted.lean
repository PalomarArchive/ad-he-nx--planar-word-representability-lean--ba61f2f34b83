module
public import PlanarWords.Distances
public import PlanarWords.Dual

/-! Correct the reversal sum, then add a small toll per edge to
absorb the errors in the distance inequalities along any walk. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {d : Weight V} {σ : Signs V} {C R : ℤ} {x y : V} {l k : Darts V}

def adjusted (C : ℤ) (d : Weight V) : Weight V :=
  fun x y => if ref x y then d x y else C - d y x

def toll (C R : ℤ) (d : Weight V) : Weight V := fun x y => adjusted C d x y + 3*R

theorem toll_eq (C R : ℤ) (d : Weight V) (l : Darts V) :
    wt (toll C R d) l = wt (adjusted C d) l + l.length * (3*R) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    rw [wt_cons,wt_cons,ih,List.length_cons,Nat.cast_succ,add_mul,one_mul,toll]; omega

namespace Approx
variable (h : Approx G σ C R d)
include h

theorem adjust (e : Edge G U x y) :
    d x y - R ≤ adjusted C d x y ∧ adjusted C d x y ≤ d x y + R := by
  have := h.err; have := h.edge _ _ e.adj
  unfold adjusted; split <;> omega

theorem toll_le (e : Edge G U x y) : d x y + 2*R ≤ toll C R d x y := by
  have := h.adjust e; unfold toll; omega

theorem cost_path (p : Walk G U x y l) (hn : x ≠ y) :
    d x y + R ≤ wt (toll C R d) l := by
  classical
  let f (z : V) := if x = z then 0 else d x z + R
  have step (a b : V) (e : Edge G U a b) : f b ≤ f a + toll C R d a b := by
    have := h.toll_le e
    have := h.err; have := h.nonneg a b; have := h.nonneg x a
    by_cases ha : x = a
    · subst a; simp [f,e.ne]; omega
    by_cases hb : x = b
    · simp only [f,ite_eq_right ha,ite_eq_left hb]; omega
    have := h.path x a b ha hb e.adj
    simp [f,ha,hb]; omega
  have hh {a b k} (q : Walk G U a b k) : f b ≤ f a + wt (toll C R d) k := by
    induction q with
    | nil => simp
    | cons e _ ih => have := step _ _ e; rw [wt_cons]; omega
  simpa [f,hn] using hh p

theorem closed (p : Walk G U x x l) (hn : l ≠ []) : C ≤ wt (toll C R d) l := by
  cases p with
  | nil => contradiction
  | cons e q =>
    have := h.cost_path q e.ne.symm
    have := h.toll_le e; have := h.edge _ _ e.adj; have := h.err
    rw [wt_cons]; omega

theorem pair (p : Walk G U x y l) (q : Walk G U y x k) (hl : l ≠ []) (hk : k ≠ [])
    (hv : wt (toll C R d) l + wt (toll C R d) k < 2*C) : Edge G U x y := by
  by_cases hn : x = y
  · subst y; have := h.closed p hl; have := h.closed q hk; omega
  refine ⟨p.src,p.dst,?_⟩
  by_contra hb
  have := h.cost_path p hn
  have := h.cost_path q (Ne.symm hn)
  have := h.far x y hn hb; have := h.err; omega

theorem short (hn : NoFour G U) (p : Walk G U x x l)
    (ht : wt (toll C R d) l < 2*C) : l.length ≤ 3 := by
  by_contra! hlen
  cases p with
  | nil => simp at hlen
  | @cons a b _ _ ab q =>
    cases q with
    | nil => simp at hlen
    | @cons _ c _ _ bc r =>
      cases r with
      | nil => simp at hlen
      | @cons _ v _ m cv s =>
        simp only [List.length_cons] at hlen
        have hm : m ≠ [] := by intro he; simp [he] at hlen
        simp only [wt_cons] at ht
        have ac := h.pair (.cons ab (.one bc)) (.cons cv s) (by simp) (by simp)
          (by simp only [wt_cons,wt_nil]; omega)
        have bv := h.pair (.cons bc (.one cv)) (s.append (.one ab)) (by simp) (by simp)
          (by simp only [wt_append,wt_cons,wt_nil]; omega)
        have va := h.pair s (.cons ab (.cons bc (.one cv))) hm (by simp)
          (by simp only [wt_cons,wt_nil]; omega)
        exact hn ⟨ab,bc,ac.flip⟩ ⟨ab,bv,va⟩ cv.adj

theorem cut (hn : NoFour G U) (hl : Legal G U l) (hb : Balanced l) (hs : 4 ≤ l.length) :
    2*C ≤ wt (toll C R d) l := by
  let B (a b : ℤ) := (a = 0 ∧ b = 0) ∨ (C ≤ b ∧ (4 ≤ a → 2*C ≤ b))
  have := h.scale
  have hh := byWalks (toll C R d) B (by simp [B]) (by unfold B; intros; omega)
    (G := G) (U := U) (fun _ _ p hp => Or.inr ⟨h.closed p hp,by
      intro hk
      by_contra! h'
      have := h.short hn p h'; omega⟩) hl hb
  unfold B at hh; omega
end Approx
end PW
