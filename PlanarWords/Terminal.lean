module
public import PlanarWords.Triangle

/-! The terminal-piece equivalence. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {w : Weight V} {σ : Signs V} {t : V × V → ℕ} {a : Vector}

/-- Reading a triangle with its face on the left, its required outdegree
is three minus the number of descents. -/
def TriangleData (P : Surface V) (G : SimpleGraph V) (U : Finset V) (σ : Signs V)
    (a : Vector) : Prop :=
  ∀ i ∈ P.faces, ∀ x y z, Tri G U x y z →
    List.Perm (P.rim G U {i}) (triangle x y z) → a i = 3 - σ x y z

namespace Terminal
variable (h : Terminal P G U)

def Pass (h : Terminal P G U) (σ : Signs V) :=
  ∃ a : Vector, TriangleData P G U σ a ∧ h.plane.net.Test (P.W G U) a

theorem single (o : Orient G U w) (hm : h.plane.Matches w t)
    {i : ℕ} {x y z : V} (he : List.Perm (P.rim G U {i}) (triangle x y z)) :
    loadAt h.plane.net.E t i = 3 - turn w x y z := by
  have hh := h.plane.identity o hm {i}
  rw [wt_perm he,wt_triangle] at hh
  have hd := h.plane.degree_eq i h.noLoop
  have hl := h.plane.rim_size {i}
  rw [he.length_eq] at hl
  change (3 : ℤ) = _ at hl
  have hg : h.plane.net.g {i} = h.plane.net.degree i := by
    rw [Net.g,hits,Net.degree,loadAt,loadAt,← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    have := h.noLoop _ _ (mem_reps.mp he).1
    simp only [touched,mark,mem_singleton,Plane.net]
    split_ifs <;> grind
  rw [hg,mass,sum_singleton] at hh
  omega

theorem of_extends (he : Extends G U σ) : h.Pass σ := by
  obtain ⟨w,hw,hs⟩ := he
  obtain ⟨t,ht,hm⟩ := h.plane.tail_of_orient hw.toOrient
  let D := h.plane.net
  refine ⟨loadAt D.E t,?_,?_⟩
  · intro i _ x y z tri hp
    rw [hs tri]; exact h.single hw.toOrient hm hp
  · apply D.test_of_vector (fun i hi => (mem_W.mp hi).1) (D.load_total ht)
      (fun _ _ => rfl)
    intro S hS hmix
    have hh := hw.balanced h.noFour (P.legal G U S) (h.plane.balance S)
    have hl := h.mixed_length hS hmix
    rw [h.plane.identity hw.toOrient hm] at hh
    unfold Net.Enough at hh
    unfold D
    omega

theorem prescribed (hd : Diamond G U σ) (hk : LocalOrders G U σ) (ha : TriangleData P G U σ a) :
    h.plane.net.Prescribed (P.W G U) a := by
  constructor
  · intro i hi; exact (mem_W.mp hi).1
  · intro i hi
    rw [h.plane.degree_eq i h.noLoop,← h.plane.rim_size,(mem_W.mp hi).2]
    rfl
  · intro i hi
    obtain ⟨x,y,z,tri,hp⟩ := face_triangle h.plane hi
    rw [ha i (mem_W.mp hi).1 x y z tri hp]
    have := (hk.triangle tri).1
    omega
  · rintro ⟨x,y⟩ he hl hr
    have e : Edge G U x y := (mem_reps.mp he).1
    have hn := h.noLoop x y e
    have h₁ : (x,y) ∈ P.rim G U {P.left x y} := by simp [e,hn.symm]
    have h₂ : (y,x) ∈ P.rim G U {P.left y x} := by simp [e.flip,hn]
    obtain ⟨u,tu,hu⟩ := face_on_edge h.plane hl h₁
    obtain ⟨v,tv,hv⟩ := face_on_edge h.plane hr h₂
    change a (P.left x y) + a (P.left y x) = 3
    rw [ha _ (h.plane.incident e) _ _ _ tu hu,ha _ (h.plane.incident e.flip) _ _ _ tv hv]
    have := hd tu tv.rev (h.noFour tu tv.rev)
    have := (hk.triangle tv).2.1
    omega

theorem extends_of_pass (hd : Diamond G U σ) (hk : LocalOrders G U σ)
    (ht : h.Pass σ) : Extends G U σ := by
  obtain ⟨a,ha,ht⟩ := ht
  obtain ⟨t,ht',he,hc⟩ := h.plane.net.tails_of_test (h.prescribed hd hk ha) ht
  obtain ⟨w,hw,hm⟩ := h.plane.orient_of_tail ht'
  refine ⟨w,(h.plane.good_iff hw h.noFour).mpr ?_,?_⟩
  · intro S hs
    rw [h.plane.rim_size,h.plane.identity hw hm]
    exact hc S hs
  · have hf : ∀ {x y z}, Tri G U x y z → Facial P G U x y z →
        σ x y z = turn w x y z := by
      rintro x y z tri ⟨i,hi,hp⟩
      have hh := h.single hw hm hp
      rw [he _ (mem_W.mpr ⟨hi,hp.length_eq⟩),ha _ hi _ _ _ tri hp] at hh
      omega
    intro x y z tri
    rcases h.facial x y z tri with h₁|h₂
    · exact hf tri h₁
    have hh := (hk.triangle tri).2.1
    rw [hf tri.rev h₂] at hh
    have := hw.rev tri.1
    have := hw.rev tri.2.1
    have := hw.rev tri.2.2
    unfold turn at *
    omega

theorem equivalence (hd : Diamond G U σ) (hk : LocalOrders G U σ) :
    Extends G U σ ↔ h.Pass σ := ⟨h.of_extends,h.extends_of_pass hd hk⟩
end Terminal
end PW

