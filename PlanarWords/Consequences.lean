module
public import PlanarWords.Near
public import PlanarWords.LeftWeights

/-! Two families where the nonlocal tests simplify. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {σ : Signs V}

theorem Near.realize (h : Near P G U) (p : Plane P G U)
    (hd : Diamond G U σ) (hk : LocalOrders G U σ) : Extends G U σ := by
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    by_cases sm : Small G U
    · exact cliqueExtends hk sm.1 sm.2
    by_cases ha : Atom G U
    · have ht := ha.terminal sm p
      have hh := demands_data P hk
      apply ht.extends_of_pass hd hk
      refine ⟨_,hh,(p.net.partTest_iff (ht.prescribed hd hk hh)).mp ?_⟩
      exact Inequalities.vacuous (Nat.lt_succ_of_le h)
    obtain ⟨A,B,hA,hB,s,hs⟩ := split_of_not_atom ha
    obtain ⟨_,pa,ha'⟩ := h.restrict p s hs
    obtain ⟨_,pb,hb'⟩ := h.restrict p s.flip (by rw [inter_comm]; exact hs)
    exact glue s hd (ih _ hA ha' pa (hd.down s.left) (hk.down s.left))
      (ih _ hB hb' pb (hd.down s.right) (hk.down s.right))

theorem near_triangulations (h : Near P G univ) (p : Plane P G univ) :
    G.IsWordRepresentable ↔ ∃ s, Paper.Cyclic G univ s ∧ Diamond G univ s ∧ Paper.K G univ s := by
  constructor
  · intro hw
    obtain ⟨d⟩ := p.decompose
    obtain ⟨s,hc,hd,hk,_⟩ := (Paper.theorem_one d).mp
      ((SimpleGraph.isWordRepresentable_iff_exists_wordRepresents _).mp hw)
    exact ⟨s,hc,hd,hk⟩
  · rintro ⟨s,hc,hd,hk⟩
    obtain ⟨w,hw,_⟩ := h.realize p (Paper.decode_diamond hd)
      (hc.rules (Paper.tetra_of_k hk)).localOrders
    exact (word_iff_good _).mpr ⟨w,hw⟩

omit [DecidableEq V] [Fintype V] in
theorem triangle_free_length (h : ∀ x y z, ¬Tri G U x y z)
    {l : Darts V} (t : SimpleCycle G U l) : 4 ≤ l.length := by
  obtain ⟨⟨x,p⟩,_,hn⟩ := t
  cases p with
  | nil => simp at hn
  | cons e q =>
    cases q with
    | nil => simp at hn
    | cons f r =>
      cases r with
      | nil => simp at hn
      | cons g s =>
        cases s with
        | nil => exact False.elim (h _ _ _ ⟨e,f,g⟩)
        | cons => simp

theorem triangle_free_planar (hp : Planar G) (ht : ∀ x y z, ¬Tri G univ x y z) :
    G.IsWordRepresentable := by
  obtain ⟨P,p⟩ := hp
  apply (corollary_seven p).mpr
  refine ⟨fun _ => 0,by simp [total],?_,fun a b c t => False.elim (ht a b c t)⟩
  intro l t z _
  have hh : (4 : ℝ) ≤ l.length := by exact_mod_cast triangle_free_length ht t
  simp only [CycleBound,evaluate,mul_zero,sum_const_zero,abs_zero]
  exact ⟨by linarith,fun _ => by linarith⟩
end PW

