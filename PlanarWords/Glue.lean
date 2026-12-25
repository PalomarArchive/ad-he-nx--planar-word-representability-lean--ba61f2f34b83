module
public import PlanarWords.Join

@[expose] public section
namespace PW
open Finset
variable {V : Type} {G : SimpleGraph V} {U A B : Finset V} {x y u v : V}
  {w w' : Weight V} {σ : Signs V} {l : Darts V}

def Shift (G : SimpleGraph V) (U : Finset V) (w w' : Weight V) (t : V → ℤ) :=
  ∀ ⦃x y⦄, Edge G U x y → w' x y = w x y + t x - t y

theorem Shift.path {t : V → ℤ} (h : Shift G U w w' t) (p : Walk G U x y l) :
    wt w' l = wt w l + t x - t y := by
  induction p with
  | nil => simp
  | cons e _ ih => rw [wt_cons,wt_cons,ih,h e]; omega

theorem transport {t : V → ℤ} (h : Shift G U w w' t) (hw : Good G U w)
    (hs : Shows G U σ w) (hn : ∀ ⦃a b⦄, Edge G U a b → 0 ≤ w' a b) :
    Good G U w' ∧ Shows G U σ w' := by
  refine ⟨⟨⟨fun e => hn e,?_⟩,?_⟩,?_⟩
  · intro a b e; rw [h e,h e.flip]; have := hw.rev e; omega
  · intro a b l k hne p q
    rw [h.path p,h.path q]
    intro hc
    obtain ⟨he,hxy⟩ := hw.circuit hne p q (by omega)
    exact ⟨by omega,hxy⟩
  · intro a b c e
    rw [hs e,turn,turn,h e.1,h e.2.1,h e.2.2]; omega

theorem transport_eq (h : ∀ ⦃a b⦄, Edge G U a b → w' a b = w a b) (hw : Good G U w)
    (hs : Shows G U σ w) : Good G U w' ∧ Shows G U σ w' :=
  transport (t := fun _ => 0) (by intro a b e; simp [h e]) hw hs
    (by intro a b e; rw [h e]; exact hw.nonneg e)

/-- Rotate a topological order so the pivot comes first. -/
theorem rotate [Fintype V] (h : Extends G U σ) (u : V) :
    ∃ w, Good G U w ∧ Shows G U σ w ∧ ∀ x, Edge G U u x → w u x = 0 := by
  obtain ⟨r,hi,hw,hs⟩ := h.ranked
  let t (a : V) : ℤ := if r a < r u then 1 else 0
  let w : Weight V := fun a b => desc r a b + t a - t b
  have hn : ∀ ⦃a b⦄, Edge G U a b → 0 ≤ w a b := by
    intro a b _
    unfold w desc t
    split_ifs <;> omega
  obtain ⟨ha,hb⟩ := transport (t := t) (fun _ _ _ => rfl) hw hs hn
  refine ⟨w,ha,hb,?_⟩
  intro x e
  have := hi.ne e.ne
  unfold w desc t
  split_ifs <;> omega

private theorem align [Fintype V] (s : Split G U A B) (ha : Extends G A σ) (hb : Extends G B σ) :
    ∃ a b, (Good G A a ∧ Shows G A σ a) ∧ (Good G B b ∧ Shows G B σ b) ∧
      ∀ ⦃x y⦄, Edge G A x y → Edge G B x y → a x y = b x y := by
  by_cases hj : ∃ u, u ∈ A ∧ u ∈ B
  · obtain ⟨p,hp,hp'⟩ := hj
    obtain ⟨a,ga,sa,ra⟩ := rotate ha p
    obtain ⟨b,gb,sb,rb⟩ := rotate hb p
    refine ⟨a,b,⟨ga,sa⟩,⟨gb,sb⟩,?_⟩
    intro x y e f
    by_cases h : p = x
    · subst x; rw [ra _ e,rb _ f]
    by_cases k : p = y
    · subst y
      have := ga.rev e
      have := gb.rev f
      have := ra _ e.flip
      have := rb _ f.flip
      omega
    have ax : Edge G A p x := ⟨hp,e.src,s.shared hp hp' e.src f.src h⟩
    have bx : Edge G B p x := ⟨hp',f.src,ax.adj⟩
    have ay : Edge G A p y := ⟨hp,e.dst,s.shared hp hp' e.dst f.dst k⟩
    have by' : Edge G B p y := ⟨hp',f.dst,ay.adj⟩
    have eq := (sa ⟨ax,e,ay.flip⟩).symm.trans (sb ⟨bx,f,by'.flip⟩)
    have := ga.rev ay
    have := gb.rev by'
    rw [turn,turn,ra _ ax,rb _ bx] at eq
    have := ra _ ay
    have := rb _ by'
    omega
  obtain ⟨a,ga,sa⟩ := ha
  obtain ⟨b,gb,sb⟩ := hb
  exact ⟨a,b,⟨ga,sa⟩,⟨gb,sb⟩,fun x _ e f => (hj ⟨x,e.src,f.src⟩).elim⟩

theorem glue [Fintype V] (s : Split G U A B) (hd : Diamond G U σ)
    (ha : Extends G A σ) (hb : Extends G B σ) : Extends G U σ := by
  classical
  obtain ⟨a,b,⟨ga,sa⟩,⟨gb,sb⟩,he⟩ := align s ha hb
  let w : Weight V := fun x y => if Edge G A x y then a x y else b x y
  obtain ⟨g₁,s₁⟩ := transport_eq (w' := w) (by intro x y e; simp [w,e]) ga sa
  have h : ∀ ⦃x y⦄, Edge G B x y → w x y = b x y := by
    intro x y e; unfold w; split
    · exact he ‹_› e
    · rfl
  obtain ⟨g₂,s₂⟩ := transport_eq h gb sb
  exact ⟨w,Good.join s g₁ g₂ s₁ s₂ hd,s.shows s₁ s₂⟩
end PW

