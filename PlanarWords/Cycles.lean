module
public import PlanarWords.Balance
public import PlanarWords.Signs

/-! Cost-one closed walks in a K₄-free graph have length at most three. -/
@[expose] public section
namespace PW
open List Net
variable {V : Type} {G : SimpleGraph V} {U : Finset V} {x y : V}
  {l k : Darts V} {w : Weight V}

def NoFour (G : SimpleGraph V) (U : Finset V) :=
  ∀ ⦃x y z t⦄, Tri G U x y z → Tri G U x y t → ¬G.Adj z t

theorem Good.closed (h : Good G U w) (p : Walk G U x x l) (hn : l ≠ []) : 1 ≤ wt w l := by
  cases p with
  | nil => contradiction
  | cons e q =>
    have hh := h.lower (.one e) q e.ne
    simpa using hh

theorem Good.pair (h : Good G U w) (p : Walk G U x y l) (q : Walk G U y x k)
    (hp : l ≠ []) (hq : k ≠ []) (ht : wt w l + wt w k ≤ 1) : Edge G U x y := by
  by_cases hn : x = y
  · subst y
    have := h.closed p hp
    have := h.closed q hq
    omega
  exact ⟨p.src,p.dst,(h.circuit hn p q ht).2⟩

theorem Good.length_bound (h : Good G U w) (hn : NoFour G U)
    (p : Walk G U x x l) (ht : wt w l ≤ 1) : l.length ≤ 3 := by
  by_contra! hlen
  cases p with
  | nil => simp at hlen
  | @cons a b _ _ ab q =>
    cases q with
    | nil => simp at hlen
    | @cons _ c _ _ bc r =>
      cases r with
      | nil => simp at hlen
      | @cons _ d _ m cd s =>
        simp only [length_cons] at hlen
        have hm : m ≠ [] := by intro he; simp [he] at hlen
        simp only [wt_cons] at ht
        have ac := h.pair (.cons ab (.one bc)) (.cons cd s) (by simp) (by simp)
          (by simp only [wt_cons,wt_nil]; omega)
        have bd := h.pair (.cons bc (.one cd)) (s.append (.one ab)) (by simp) (by simp)
          (by simp only [wt_append,wt_cons,wt_nil]; omega)
        have da := h.pair s (.cons ab (.cons bc (.one cd))) hm (by simp)
          (by simp only [wt_cons,wt_nil]; omega)
        exact hn ⟨ab,bc,ac.flip⟩ ⟨ab,bd,da⟩ cd.adj

theorem Good.balanced (h : Good G U w) (hn : NoFour G U)
    (hl : Legal G U l) (hb : Balanced l) : Enough l.length (wt w l) := by
  apply byWalks w Enough (by unfold Enough; omega) _ _ hl hb
  · intro a b c d p q
    unfold Enough at *
    omega
  · intro x k p hk
    have hh := h.closed p hk
    by_cases hw : wt w k ≤ 1
    · have := h.length_bound hn p hw
      exact ⟨by omega,.inr (by omega)⟩
    exact ⟨by omega,.inl (by omega)⟩

theorem good_of_balanced (o : Orient G U w)
    (h : ∀ l, Legal G U l → Balanced l → Enough l.length (wt w l)) : Good G U w := by
  refine ⟨o,?_⟩
  intro x y l k hn p q ht
  have hh := h _ (p.append q).legal (p.append q).balanced
  rw [length_append,wt_append] at hh
  have := p.nonempty hn
  have := q.nonempty hn.symm
  unfold Enough at hh
  refine ⟨by omega,?_⟩
  by_contra hxy
  have := p.two hn hxy
  have := q.two hn.symm (fun e => hxy e.symm)
  omega
end PW

