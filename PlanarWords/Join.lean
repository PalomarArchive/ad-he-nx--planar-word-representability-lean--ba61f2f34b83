module
public import PlanarWords.Signs

/-! Gluing at a clique. A walk can be compressed on either side, since
a detour between vertices of the separator costs at least the direct edge. -/
@[expose] public section
namespace PW
open Finset
variable {V : Type} {G : SimpleGraph V} {U A B : Finset V} {x y u v : V}
  {w : Weight V} {σ : Signs V} {l k : Darts V}

structure Split (G : SimpleGraph V) (U A B : Finset V) : Prop where
  left : A ⊆ U
  right : B ⊆ U
  cover : ∀ {x : V}, x ∈ U → x ∈ A ∨ x ∈ B
  edges : ∀ {x y : V}, Edge G U x y → Edge G A x y ∨ Edge G B x y
  shared : ∀ {x y : V}, x ∈ A → x ∈ B → y ∈ A → y ∈ B → x ≠ y → G.Adj x y

theorem Split.flip (s : Split G U A B) : Split G U B A :=
  ⟨s.right,s.left,fun h => (s.cover h).symm,fun h => (s.edges h).symm,
    fun xb xa yb ya => s.shared xa xb ya yb⟩

private def Route (G : SimpleGraph V) (A B : Finset V) (w : Weight V) (x y : V) (n : ℤ) :=
  ∃ (v : V) (p q : Darts V), Walk G B x v p ∧ Walk G A v y q ∧ wt w p + wt w q ≤ n

private theorem Split.route (s : Split G U A B) (hb : Good G B w)
    (p : Walk G U x y l) (hy : y ∈ A) :
    (x ∈ A → ∃ k, Walk G A x y k ∧ wt w k ≤ wt w l) ∧
    (x ∈ B → Route G A B w x y (wt w l)) := by
  induction p with
  | @nil x hx =>
    exact ⟨fun _ => ⟨[],.nil hy,le_rfl⟩,fun h => ⟨x,[],[],.nil h,.nil hy,by simp⟩⟩
  | @cons x z y l e _ ih =>
    rw [wt_cons]
    specialize ih hy
    rcases s.edges e with ea|eb
    · obtain ⟨k,q,hk⟩ := ih.1 ea.dst
      have hh := Walk.cons ea q
      exact ⟨fun _ => ⟨_,hh,by rw [wt_cons]; omega⟩,
        fun h => ⟨x,[],_,.nil h,hh,by rw [wt_nil,wt_cons]; omega⟩⟩
    · obtain ⟨v,k,m,r,t,hk⟩ := ih.2 eb.dst
      have hr := Walk.cons eb r
      refine ⟨?_,fun _ => ⟨v,_,_,hr,t,by rw [wt_cons]; omega⟩⟩
      intro hx
      by_cases he : x = v
      · subst v
        have := hb.walk hr
        rw [wt_cons] at this
        exact ⟨_,t,by omega⟩
      have ha := s.shared hx eb.src t.src r.dst he
      have hh := hb.shortest ⟨eb.src,r.dst,ha⟩ hr
      rw [wt_cons] at hh
      exact ⟨_,.cons ⟨hx,t.src,ha⟩ t,by rw [wt_cons]; omega⟩

private theorem within (s : Split G U A B) (ha : Good G A w) (hb : Good G B w)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (p : Walk G U x y l) (q : Walk G U y x k)
    (hc : wt w l + wt w k ≤ 1) : wt w l + wt w k = 1 ∧ G.Adj x y := by
  obtain ⟨l',p',hl⟩ := (s.route hb p hy).1 hx
  obtain ⟨k',q',hk⟩ := (s.route hb q hx).1 hy
  obtain ⟨he,hxy⟩ := ha.circuit hne p' q' (by omega)
  exact ⟨by omega,hxy⟩

private theorem through (h : Good G A w) (e : Edge G A u v)
    (p : Walk G A v x l) (q : Walk G A x u k) (hn : v ≠ x) (hm : x ≠ u)
    (hc : wt w l + wt w k ≤ w v u) :
    Tri G A u v x ∧ turn w u v x = 1 := by
  have he := h.rev e
  have had := (h.circuit hn p (q.append (.one e)) (by simp; omega)).2
  have hax := (h.circuit hm q (.cons e p) (by rw [wt_cons]; omega)).2
  have t : Tri G A u v x := ⟨e,⟨p.src,p.dst,had⟩,⟨q.src,q.dst,hax⟩⟩
  have := h.shortest t.2.1 p
  have := h.shortest t.2.2 q
  have := h.turn_range t
  refine ⟨t,?_⟩
  unfold turn at *
  omega

private theorem across (s : Split G U A B) (ha : Good G A w) (hb : Good G B w)
    (sa : Shows G A σ w) (sb : Shows G B σ w) (hd : Diamond G U σ)
    (hx : x ∈ A) (hx' : x ∉ B) (hy : y ∈ B) (hy' : y ∉ A)
    (p : Walk G U x y l) (q : Walk G U y x k) (hc : wt w l + wt w k ≤ 1) : False := by
  obtain ⟨u,i,j,xi,uy,h₁⟩ := (s.flip.route ha p hy).2 hx
  obtain ⟨v,m,n,yv,vx,h₂⟩ := (s.route hb q hx).2 hy
  have hu := xi.dst
  have hu' := uy.src
  have hv := vx.src
  have hv' := yv.dst
  have hn : x ≠ u := by grind
  have hm : y ≠ v := by grind
  by_cases he : u = v
  · subst v
    have := ha.lower xi vx hn
    have := hb.lower yv uy hm
    omega
  have e := s.shared hu hu' hv hv' he
  have hs := ha.shortest ⟨hv,hu,e.symm⟩ (vx.append xi)
  have ht := hb.shortest ⟨hu',hv',e⟩ (uy.append yv)
  rw [wt_append] at hs ht
  have ee : Edge G A u v := ⟨hu,hv,e⟩
  have he' := ha.rev ee
  obtain ⟨ta,za⟩ := through ha ee vx xi (by grind) hn (by omega)
  obtain ⟨tb,zb⟩ := through hb ⟨hv',hu',e.symm⟩ uy yv (by grind) hm (by omega)
  have hxy : ¬ G.Adj x y := by
    intro h
    rcases s.edges ⟨s.left hx,s.right hy,h⟩ with e|e
    · exact hy' e.dst
    · exact hx' e.src
  have eq := hd (ta.up s.left) (tb.rev.up s.right) hxy
  rw [sa ta,sb tb.rev] at eq
  have := hb.rev tb.2.1
  have := hb.rev tb.2.2
  unfold turn at *
  omega

theorem Good.join (s : Split G U A B) (ha : Good G A w) (hb : Good G B w)
    (sa : Shows G A σ w) (sb : Shows G B σ w) (hd : Diamond G U σ) : Good G U w := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a b e; exact (s.edges e).elim ha.nonneg hb.nonneg
  · intro a b e; exact (s.edges e).elim ha.rev hb.rev
  intro a b l k hn p q hc
  by_cases h : a ∈ A ∧ b ∈ A
  · exact within s ha hb h.1 h.2 hn p q hc
  by_cases h' : a ∈ B ∧ b ∈ B
  · exact within s.flip hb ha h'.1 h'.2 hn p q hc
  have := s.cover p.src
  have := s.cover p.dst
  exfalso
  by_cases h₁ : a ∈ A
  · exact across s ha hb sa sb hd h₁ (by grind) (by grind) (by grind) p q hc
  · exact across s.flip hb ha sb sa hd (by grind) h₁ (by grind) (by grind) p q hc

theorem Split.shows (s : Split G U A B) (sa : Shows G A σ w) (sb : Shows G B σ w) :
    Shows G U σ w := by
  intro a b c t
  have h₁ : a ∈ A ∧ b ∈ A ∨ a ∈ B ∧ b ∈ B :=
    (s.edges t.1).imp (fun e => ⟨e.src,e.dst⟩) (fun e => ⟨e.src,e.dst⟩)
  have h₂ : b ∈ A ∧ c ∈ A ∨ b ∈ B ∧ c ∈ B :=
    (s.edges t.2.1).imp (fun e => ⟨e.src,e.dst⟩) (fun e => ⟨e.src,e.dst⟩)
  have h₃ : c ∈ A ∧ a ∈ A ∨ c ∈ B ∧ a ∈ B :=
    (s.edges t.2.2).imp (fun e => ⟨e.src,e.dst⟩) (fun e => ⟨e.src,e.dst⟩)
  rcases (show a ∈ A ∧ b ∈ A ∧ c ∈ A ∨ a ∈ B ∧ b ∈ B ∧ c ∈ B by grind) with
    ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · exact sa ⟨⟨ha,hb,t.1.adj⟩,⟨hb,hc,t.2.1.adj⟩,⟨hc,ha,t.2.2.adj⟩⟩
  · exact sb ⟨⟨ha,hb,t.1.adj⟩,⟨hb,hc,t.2.1.adj⟩,⟨hc,ha,t.2.2.adj⟩⟩
end PW

