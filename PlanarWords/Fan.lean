module
public import PlanarWords.Block
public import PlanarWords.Consequences
/-! In a 2-connected near-triangulation the triangular sectors
connect all the edges at a vertex. There is at most one gap. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {x y t : V} {α : Type}

theorem Near.fan (hn : Near P G U) (p : Plane P G U) (h : TwoConnected G U)
    (f : V → V → α) (hf : ∀ a b c, Tri G U a b c → f a b = f a c)
    (e : Edge G U x y) (d : Edge G U x t) : f x y = f x t := by
  classical
  obtain ⟨r⟩ := h.rotation p
  have special : ∃ b, Edge G U x b ∧
      ∀ a, Edge G U x a → a ≠ b → P.left x a ∈ P.W G U := by
    by_cases hh : ∃ b, Edge G U x b ∧ P.left x b ∉ P.W G U
    · obtain ⟨b,hb,hb'⟩ := hh
      refine ⟨b,hb,?_⟩
      intro a ha he
      by_contra hm
      exact he (h.sectors p _ _ _ ha hb (card_le_one.mp hn _
        (mem_sdiff.mpr ⟨p.incident ha,hm⟩) _ (mem_sdiff.mpr ⟨p.incident hb,hb'⟩)))
    · exact ⟨y,e,fun a ha _ => by_contra (fun he => hh ⟨a,ha,he⟩)⟩
  obtain ⟨b,hb,hs⟩ := special
  have step (a : V) (ha : Edge G U x a) (he : a ≠ b) : f x a = f x (r.next x a) := by
    have hu := (r.preserves x a).mpr ha
    have hd : (x,a) ∈ P.rim G U {P.left x a} :=
      P.mem_rim.mpr ⟨ha,mem_singleton_self _,by simp [(h.noLoop p x a ha).symm]⟩
    obtain ⟨c,ht,hp⟩ := face_on_edge p (hs a ha he) hd
    have hv : (r.next x a,x) ∈ P.rim G U {P.left x a} := by
      rw [P.mem_rim]
      exact ⟨hu.flip,mem_singleton.mpr (r.face _ _ ha).symm,
        by simp [r.face _ _ ha,h.noLoop p _ _ hu]⟩
    have hh := hp.subset hv
    simp [triangle,ha.ne,ht.2.2.ne.symm] at hh
    exact hf _ _ _ (by rwa [show r.next x a = c by grind])
  have all (a : V) (ha : Edge G U x a) : f x a = f x b := by
    obtain ⟨k,hk⟩ := r.cycle x a b ha hb
    induction k generalizing a with
    | zero => change a = b at hk; rw [hk]
    | succ k ih =>
      by_cases he : a = b
      · rw [he]
      rw [step a ha he]
      apply ih _ ((r.preserves _ _).mpr ha)
      rw [Function.iterate_succ_apply] at hk; exact hk
  exact (all y e).trans (all t d).symm

theorem Near.uniform (hn : Near P G U) (p : Plane P G U) (h : TwoConnected G U)
    (f : V → V → α) (hs : ∀ x y, Edge G U x y → f x y = f y x)
    (hf : ∀ a b c, Tri G U a b c → f a b = f a c)
    {z : V} (e : Edge G U x y) (d : Edge G U z t) : f x y = f z t := by
  obtain ⟨l,q⟩ := h.path x e.src z d.src
  induction q generalizing y with
  | nil => exact hn.fan p h f hf e d
  | @cons a b c _ g _ ih =>
    exact (hn.fan p h f hf e g).trans ((hs a b g).trans (ih g.flip d))
end PW
