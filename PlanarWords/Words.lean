module
public import PlanarWords.Sequence

/-! Equivalence with the word definition, via PaperLib's checked HKP theorem. -/
@[expose] public section
namespace PW
open Relation Finset
variable {V : Type} {D : Digraph V} {G : SimpleGraph V} {U : Finset V}
  {a b x y : V} {l k : Darts V} {w : Weight V}

private theorem cheap (o : Orient G U w) (h : ∀ a b, Edge G U a b → w a b = 0 → D.Adj a b)
    (p : Walk G U x y l) (hl : wt w l = 0) : ReflTransGen D.Adj x y := by
  induction p with
  | nil => exact .refl
  | cons e q ih =>
    rw [wt_cons] at hl
    have := o.nonneg e
    have := o.walk q
    exact .head (h _ _ e (by omega)) (ih (by omega))

private theorem costly (o : Orient G U w) (h : ∀ a b, Edge G U a b → w a b = 0 → D.Adj a b)
    (p : Walk G U x y l) (hl : wt w l = 1) :
    ∃ a b, D.Adj a b ∧ ReflTransGen D.Adj x b ∧ ReflTransGen D.Adj a y := by
  induction p with
  | nil => simp at hl
  | @cons x z y l e q ih =>
    rw [wt_cons] at hl
    rcases o.bit e with he|he
    · obtain ⟨a,b,ha,hb,hc⟩ := ih (by omega)
      exact ⟨a,b,ha,.head (h _ _ e he) hb,hc⟩
    · have := o.rev e
      exact ⟨z,x,h _ _ e.flip (by omega),.refl,cheap o h q (by omega)⟩

private theorem closeArc (o : Orient G U w)
    (h : ∀ a b, Edge G U a b → w a b = 0 → D.Adj a b) (hs : D.IsSemiTransitive)
    (hn : x ≠ y) (p : Walk G U x y l) (q : Walk G U y x k)
    (hp : wt w l = 0) (hq : wt w k ≤ 1) : wt w k = 1 ∧ D.Adj x y := by
  have pr := cheap o h p hp
  have he : wt w k = 1 := by
    by_contra ht
    have := o.walk q
    exact hn (hs.1.eq_of_reflTransGen pr (cheap o h q (by omega)))
  obtain ⟨a,b,e,r,s⟩ := costly o h q he
  exact ⟨he, shortcut hs e s pr r hn⟩

theorem good_of_agreement [Fintype V] (h : D.IsSemiTransitiveOrientationOf G)
    (o : Orient G univ w) (hw : ∀ a b, Edge G univ a b → w a b = 0 → D.Adj a b) :
    Good G univ w := by
  refine ⟨o,?_⟩
  intro x y l k hn p q hc
  have := o.walk p
  have := o.walk q
  by_cases hp : wt w l = 0
  · obtain ⟨he,had⟩ := closeArc o hw h.2 hn p q hp (by omega)
    exact ⟨by omega,h.1.adj_of_adj had⟩
  · obtain ⟨he,had⟩ := closeArc o hw h.2 hn.symm q p (by omega) (by omega)
    exact ⟨by omega,(h.1.adj_of_adj had).symm⟩

theorem ofSemi [Fintype V] (h : D.IsSemiTransitiveOrientationOf G) :
    ∃ w, Good G univ w := by
  classical
  let w : Weight V := fun a b => if D.Adj a b then 0 else 1
  have o : Orient G univ w := by
    constructor
    · intro a b _; unfold w; split <;> omega
    · intro a b e
      rcases h.1.adj_or_adj_of_adj e.adj with he|he
      · simp [w,he,h.1.1 he]
      · simp [w,he,h.1.1 he]
  have hw : ∀ a b, Edge G univ a b → w a b = 0 → D.Adj a b := by
    intro a b _ hw; simpa [w] using hw
  exact ⟨w,good_of_agreement h o hw⟩

theorem Good.toSemi [Fintype V] (h : Good G univ w) :
    (direct G univ w).IsSemiTransitiveOrientationOf G := by
  have ho : (direct G univ w).IsOrientationOf G := by
    refine ⟨h.acyclic.isOriented,?_⟩
    ext x y
    change (x ≠ y ∧ ((Edge G univ x y ∧ w x y = 0) ∨ (Edge G univ y x ∧ w y x = 0))) ↔ _
    constructor
    · rintro ⟨_,⟨e,_⟩|⟨e,_⟩⟩
      · exact e.adj
      · exact e.adj.symm
    · intro e
      have ex : Edge G univ x y := ⟨mem_univ _,mem_univ _,e⟩
      refine ⟨e.ne,?_⟩
      rcases h.bit ex with he|he
      · exact .inl ⟨ex,he⟩
      · have := h.rev ex
        exact .inr ⟨ex.flip,by omega⟩
  refine ⟨ho,h.acyclic,?_⟩
  intro n hn a hinj hs he i j hij
  let p : Seq (direct G univ w) (a ⟨0,by omega⟩) (a ⟨n-1,by omega⟩) :=
    ⟨n-1,fun k => a ⟨min k (n-1),by omega⟩,by simp,by simp,by
      intro k hk
      simp only [min_eq_left (show k ≤ n-1 by omega),min_eq_left (show k+1 ≤ n-1 by omega)]
      exact hs k (by omega)⟩
  have sub : ∀ (u v : Fin n), u < v → TransGen (direct G univ w).Adj (a u) (a v) := by
    intro u v huv
    have hu := p.segment u v huv (by change v.val ≤ n-1; omega)
    simpa [p,min_eq_left (show u.val ≤ n-1 by omega),min_eq_left (show v.val ≤ n-1 by omega)] using hu
  have sub' : ∀ (u v : Fin n), u ≤ v → ∃ l, Walk G univ (a u) (a v) l ∧ wt w l = 0 := by
    intro u v huv
    rcases huv.eq_or_lt with rfl|hl
    · exact ⟨[],.nil (mem_univ _),rfl⟩
    exact zeroPath (mem_univ _) (sub u v hl).to_reflTransGen
  obtain ⟨k,q,hk⟩ := sub' i j hij.le
  obtain ⟨l,r,hl⟩ := sub' j ⟨n-1,by omega⟩ (by change j.val ≤ n-1; omega)
  obtain ⟨m,s,hm⟩ := sub' ⟨0,by omega⟩ i (by change 0 ≤ i.val; omega)
  have hc := h.rev he.1
  have hz := he.2
  have hp := h.circuit (hinj.ne hij.ne) q (r.append (.cons he.1.flip s))
    (by rw [wt_append,wt_cons,hk,hl,hm]; omega)
  exact (ho.adj_or_adj_of_adj hp.2).resolve_right fun hv => h.acyclic _ (.tail (sub i j hij) hv)

theorem word_iff_good [Fintype V] (G : SimpleGraph V) :
    G.IsWordRepresentable ↔ ∃ w, Good G univ w := by
  rw [SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable]
  exact ⟨fun ⟨_,h⟩ => ofSemi h,fun ⟨_,h⟩ => ⟨_,h.toSemi⟩⟩
end PW

