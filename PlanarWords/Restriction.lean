module
public import PlanarWords.Sphere

/-! Deleting primal edges contracts the corresponding dual edges.
The relation below defines the classes of faces to be merged without
choosing a deletion order. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U A : Finset V}
  {P : Surface V} {x y : V}

private theorem quotient_labels (good : Vector → Prop) :
    ∃ q : ℕ → ℕ, (∀ z, good z → ∀ i, z (q i) = z i) ∧
      ∀ i j, (∀ z, good z → z i = z j) → q i = q j := by
  let C (i j : ℕ) := ∀ z, good z → z j = z i
  let q (i : ℕ) := Classical.epsilon (C i)
  refine ⟨q,?_,?_⟩
  · intro z hz i
    have hc : C i (q i) := Classical.epsilon_spec (p := C i) ⟨i,fun _ _ => rfl⟩
    exact hc z hz
  · intro i j h
    have he : C i = C j := by
      funext a
      exact propext ⟨fun h₁ z hz => (h₁ z hz).trans (h z hz),
        fun h₂ z hz => (h₂ z hz).trans (h z hz).symm⟩
    unfold q; rw [he]

def Surface.merged (P : Surface V) (q : ℕ → ℕ) : Surface V :=
  ⟨P.faces.image q, fun x y => q (P.left x y)⟩

theorem Plane.contract (p : Plane P G U) (ha : A ⊆ U) :
    ∃ q : ℕ → ℕ, (∀ z : Vector, (∀ x y, Edge G U x y → ¬ Edge G A x y →
      z (P.left x y) = z (P.left y x)) → ∀ i, z (q i) = z i) ∧
      Plane (P.merged q) G A := by
  let stable (z : Vector) := ∀ x y, Edge G U x y → ¬ Edge G A x y →
    z (P.left x y) = z (P.left y x)
  obtain ⟨q,hq,heq⟩ := quotient_labels stable
  have merged : ∀ x y, Edge G U x y → ¬ Edge G A x y →
      q (P.left x y) = q (P.left y x) :=
    fun x y e hn => heq _ _ (fun z hz => hz x y e hn)
  let Q : Surface V := ⟨P.faces.image q, fun x y => q (P.left x y)⟩
  refine ⟨q,hq,show Plane Q G A from ⟨?_,?_,?_,?_,?_⟩⟩
  · intro x y e
    exact mem_image_of_mem q (p.incident (e.up ha))
  · intro S
    let T := P.faces.filter fun i => q i ∈ S
    have hh : Q.rim G A S = P.rim G U T := by
      unfold Surface.rim
      congr 1
      ext e
      obtain ⟨u,v⟩ := e
      simp only [mem_filter,mem_darts,T,Q]
      constructor
      · rintro ⟨e,hl,hr⟩
        exact ⟨e.up ha,⟨p.incident (e.up ha),hl⟩,fun h => hr h.2⟩
      · rintro ⟨e,⟨_,hl⟩,hr⟩
        have hn : q (P.left v u) ∉ S := fun h => hr ⟨p.incident e.flip,h⟩
        refine ⟨?_,hl,hn⟩
        by_contra hb
        rw [merged u v e hb] at hl
        contradiction
    rw [hh]; exact p.balance T
  · intro u z hz y t ey et
    have h : ∀ v, Edge G U u v → z (q (P.left u v)) = z (q (P.left v u)) := by
      intro v e
      by_cases he : Edge G A u v
      · exact hz v he
      rw [merged u v e he]
    exact p.link u (z ∘ q) h y t (ey.up ha) (et.up ha)
  · intro z hz i hi j hj
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hj
    apply p.connected (z ∘ q) _ a ha' b hb'
    intro u v e
    by_cases he : Edge G A u v
    · exact hz u v he
    simp [merged u v e he]
  · intro l hl hb
    obtain ⟨z,hz⟩ := p.winding l (fun e he => (hl e he).up ha) hb
    have h : stable z := by
      intro u v e hn
      have h₁ : (u,v) ∉ l := fun he => hn (hl _ he)
      have h₂ : (v,u) ∉ l := fun he => hn (hl _ he).flip
      have hh := hz u v e
      rw [flux,List.count_eq_zero.mpr h₁,List.count_eq_zero.mpr h₂] at hh
      omega
    refine ⟨z,?_⟩
    intro u v e
    simp only [Q,hq z h]
    exact hz u v (e.up ha)
theorem Plane.restrict (p : Plane P G U) (ha : A ⊆ U) : ∃ Q, Plane Q G A := by
  obtain ⟨q,_,h⟩ := p.contract ha
  exact ⟨_,h⟩
end PW

