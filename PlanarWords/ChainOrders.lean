module
public import PlanarWords.Fractional

/-! Diamond equality and the tetrahedral compatibility relation follow
from cancellation of oriented chains. -/
@[expose] public section
noncomputable section
namespace PW
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U C : Finset V}
  {B : Darts V → ℝ} {x y z t : V} {l : Darts V}

def induced (B : Darts V → ℝ) : Signs V :=
  fun x y z => if B (triangle x y z) = 1 then 1 else 2

omit [DecidableEq V] in
theorem binary (B : Darts V → ℝ) (x y z : V) :
    induced B x y z = 1 ∨ induced B x y z = 2 := by
  unfold induced; split <;> simp

theorem Fractional.signed (h : Fractional G U B) (p : Tri G U x y z) :
    B (triangle x y z) = 3 - 2 * (induced B x y z : ℝ) := by
  rcases h.tri _ _ _ p with h'|h' <;> norm_num [induced,h']

theorem flux_cons (x y : V) (l : Darts V) (a b : V) :
    flux ((x,y)::l) a b = flux l a b +
      (if (x,y) = (a,b) then 1 else 0) - (if (y,x) = (a,b) then 1 else 0) := by
  simp only [flux,List.count_cons,beq_iff_eq,Prod.mk.injEq]
  split_ifs <;> grind

theorem Fractional.reverse (h : Fractional G U B) (p : Tri G U x y z) :
    induced B x y z + induced B y x z = 3 := by
  have hh := h.eq (p.walk.circ.add p.rev.walk.circ)
    (show Circ G U [] from ⟨by simp [Legal],by simp [Balanced]⟩) (by
      intro a b _
      rw [flux_add]
      simp only [triangle,flux_cons]
      have h0 : flux ([] : Darts V) a b = 0 := by simp [flux]
      omega)
  rw [h.add p.walk.circ p.rev.walk.circ,h.empty,h.signed p,h.signed p.rev] at hh
  have : (induced B x y z : ℝ) + (induced B y x z : ℝ) = 3 := by linarith
  exact_mod_cast this

theorem Fractional.rotate (h : Fractional G U B) (p : Tri G U x y z) :
    induced B x y z = induced B y z x := by
  unfold induced; rw [h.perm p.walk.circ (triangle_rot _ _ _)]

theorem Fractional.four (h : Fractional G U B)
    (p : Tri G U x y z) (q : Tri G U x z t) (r : Tri G U x y t) (s : Tri G U y z t) :
    induced B x y z + induced B x z t = induced B x y t + induced B y z t := by
  have hh := h.eq (p.walk.circ.add q.walk.circ) (r.walk.circ.add s.walk.circ) (by
    intro a b _
    rw [flux_add,flux_add]
    simp only [triangle,flux_cons]
    omega)
  rw [h.add p.walk.circ q.walk.circ,h.add r.walk.circ s.walk.circ,
      h.signed p,h.signed q,h.signed r,h.signed s] at hh
  have he : (induced B x y z : ℝ) + (induced B x z t : ℝ) =
      (induced B x y t : ℝ) + (induced B y z t : ℝ) := by linarith
  exact_mod_cast he

theorem Fractional.diamond (h : Fractional G U B) : Diamond G U (induced B) := by
  intro u v x y p q hn
  by_cases hxy : x = y
  · rw [hxy]
  let k := [(v,x),(x,u),(u,y),(y,v)]
  have w : Walk G U v v k := .cons p.2.1 (.cons p.2.2 (.cons q.2.2.flip (.one q.2.1.flip)))
  have hs : SimpleCycle G U k := by
    refine ⟨⟨v,w⟩,?_,by simp [k]⟩
    simp [verts,k,p.1.ne.symm,p.2.1.ne,p.2.2.ne,q.2.1.ne,q.2.2.ne.symm,hxy]
  have hb := (h.bound k hs).2 (fun hc => hn (hc (by simp [k,verts]) (by simp [k,verts]) hxy))
  have hz : B k = 0 := by
    have hh : |B k| ≤ 0 := by simpa [k] using hb
    exact abs_nonpos_iff.mp hh
  have he := h.eq p.walk.circ (q.walk.circ.add w.circ) (by
    intro a b _
    rw [flux_add]
    simp only [triangle,k,flux_cons]
    have h0 : flux ([] : Darts V) a b = 0 := by simp [flux]
    omega)
  rw [h.add q.walk.circ w.circ,hz,add_zero] at he
  unfold induced; rw [he]

omit [DecidableEq V] in
theorem Clique.triangle (cl : Clique G C) (hc : C ⊆ U) (hx : x ∈ C) (hy : y ∈ C)
    (hz : z ∈ C) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) : Tri G U x y z :=
  ⟨⟨hc hx,hc hy,cl hx hy hxy⟩,⟨hc hy,hc hz,cl hy hz hyz⟩,⟨hc hz,hc hx,cl hz hx hzx⟩⟩

/-- The order conditions are local identities involving at most four vertices. -/
structure SignRules (G : SimpleGraph V) (U : Finset V) (σ : Signs V) : Prop where
  binary : ∀ {x y z}, Tri G U x y z → σ x y z = 1 ∨ σ x y z = 2
  reverse : ∀ {x y z}, Tri G U x y z → σ x y z + σ y x z = 3
  rotate : ∀ {x y z}, Tri G U x y z → σ x y z = σ y z x
  four : ∀ {x y z t}, Tri G U x y z → Tri G U x z t → Tri G U x y t → Tri G U y z t →
    σ x y z + σ x z t = σ x y t + σ y z t

variable {σ : Signs V}
theorem SignRules.localOrders [Fintype V] (h : SignRules G U σ) :
    LocalOrders G U σ := by
  intro C hc cl _
  rcases C.eq_empty_or_nonempty with he|⟨p,hp⟩
  · refine ⟨fun x => (Fintype.equivFin V x).val,
      Fin.val_injective.comp (Fintype.equivFin V).injective,?_⟩
    intro a b c e; have := e.1.src; simp [he] at this
  let D : Digraph V := ⟨fun a b => a ∈ C ∧ b ∈ C ∧ a ≠ b ∧
    (a = p ∨ (b ≠ p ∧ σ p a b = 1))⟩
  have tr : ∀ a b c, D.Adj a b → D.Adj b c → D.Adj a c := by
    rintro a b c ⟨ha,hb,hab,h₁⟩ ⟨_,hc',hbc,h₂⟩
    have hbp : b ≠ p := by grind
    have hcp : c ≠ p := by grind
    by_cases hap : a = p
    · exact ⟨ha,hc',by grind,.inl hap⟩
    have t₁ := cl.triangle hc hp ha hb (Ne.symm hap) hab hbp
    have hac : a ≠ c := by
      intro eq; subst c; have := h.reverse t₁; have := h.rotate t₁.rev; grind
    have h₃ := h.four t₁ (cl.triangle hc hp hb hc' hbp.symm hbc hcp)
      (cl.triangle hc hp ha hc' (Ne.symm hap) hac hcp) (cl.triangle hc ha hb hc' hab hbc hac.symm)
    have := h.binary (cl.triangle hc ha hb hc' hab hbc hac.symm)
    have := h.binary (cl.triangle hc hp ha hc' (Ne.symm hap) hac hcp)
    exact ⟨ha,hc',hac,.inr ⟨hcp,by grind⟩⟩
  have ac : D.IsAcyclic := by
    have collapse : ∀ {a b}, Relation.TransGen D.Adj a b → D.Adj a b := by
      intro a b h'
      induction h' with
      | single e => exact e
      | tail _ e ih => exact tr _ _ _ ih e
    exact fun a h' => (collapse h').2.2.1 rfl
  obtain ⟨f,hf⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp ac
  let r (x : V) := (f x).val
  have hi : Function.Injective r := Fin.val_injective.comp f.injective
  have before : ∀ a ∈ C, a ≠ p → r p < r a :=
    fun a ha hap => hf (u := p) (v := a) ⟨hp,ha,(Ne.symm hap),.inl rfl⟩
  have pivot : ∀ a b, Tri G C p a b → σ p a b = turn (desc r) p a b := by
    intro a b t
    have ha := t.2.1.src
    have hb := t.2.1.dst
    have rap := before _ ha t.1.ne.symm
    have rbp := before _ hb t.2.2.ne
    rcases h.binary (t.up hc) with h'|h'
    · have hlt : r a < r b := hf (u := a) (v := b)
        ⟨ha,hb,t.2.1.ne,.inr ⟨t.2.2.ne,h'⟩⟩
      unfold turn desc; split_ifs <;> omega
    · have hr := h.reverse (t.up hc)
      have he := h.rotate ((t.up hc).rev)
      have hlt : r b < r a := hf (u := b) (v := a)
        ⟨hb,ha,t.2.1.ne.symm,.inr ⟨t.1.ne.symm,by omega⟩⟩
      unfold turn desc; split_ifs <;> omega
  refine ⟨r,hi,?_⟩
  intro a b c t
  by_cases ha : p = a
  · subst a; exact pivot b c t
  by_cases hb : p = b
  · subst b; rw [h.rotate (t.up hc),pivot _ _ t.rot]; unfold turn; omega
  by_cases hc' : p = c
  · subst c; rw [← h.rotate (t.rot.rot.up hc),pivot _ _ t.rot.rot]; unfold turn; omega
  have t₁ := cl.triangle (Finset.Subset.refl C) hp t.1.src t.1.dst ha t.1.ne (Ne.symm hb)
  have t₂ := cl.triangle (Finset.Subset.refl C) hp t.1.dst t.2.1.dst hb t.2.1.ne (Ne.symm hc')
  have t₃ := cl.triangle (Finset.Subset.refl C) hp t.1.src t.2.1.dst ha t.2.2.ne.symm (Ne.symm hc')
  have eq := h.four (t₁.up hc) (t₂.up hc) (t₃.up hc) (t.up hc)
  rw [pivot _ _ t₁,pivot _ _ t₂,pivot _ _ t₃] at eq
  have := (descOrient hi).rev t₁.2.2
  have := (descOrient hi).rev t.2.2
  unfold turn at *
  omega

theorem Fractional.localOrders [Fintype V] (h : Fractional G U B) :
    LocalOrders G U (induced B) := by
  exact SignRules.localOrders ⟨fun {_ _ _} _ => binary B _ _ _,
    fun {_ _ _} => h.reverse,fun {_ _ _} => h.rotate,fun {_ _ _ _} => h.four⟩
end PW
