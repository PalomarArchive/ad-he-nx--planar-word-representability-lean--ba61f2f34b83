module
public import PlanarWords.Fan
public import PlanarWords.Recognition
/-! The one-bit case in Section 5, counting even nonfacial triangles. -/
@[expose] public section
noncomputable section
namespace PW.Propagation
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : Surface V}
  {x y z t : V} {a b : Triple V}

theorem equal_of_link (h : linked G a b) : component G a = component G b :=
  (component_eq G ((reach_iff _).mpr (.single h))).symm

theorem flip_eq (h : Tri G univ x y z) :
    component G (x,y,z) = component G (y,x,z) :=
  equal_of_link ⟨h,h.rev,.inr rfl⟩

theorem swap_eq (h : Tri G univ x y z) :
    component G (x,y,z) = component G (x,z,y) :=
  (flip_eq h).trans (equal_of_link ⟨h.rev,h.rev.rot,.inl (.inl rfl)⟩)

theorem same_edge (hn : NoFour G univ) (h : Tri G univ x y z) (u : Tri G univ x y t) :
    component G (x,y,z) = component G (x,y,t) :=
  equal_of_link ⟨h,u,.inl (.inr (.inr ⟨rfl,rfl,hn h u⟩))⟩

theorem one_bit (hn : Near P G univ) (p : Plane P G univ) (h : TwoConnected G univ)
    (hk : NoFour G univ) : count G ≤ 1 := by
  classical
  let f (x y : V) : Set (Finset (Triple V)) :=
    {C | ∃ z, Tri G univ x y z ∧ component G (x,y,z) = C}
  have eq (x y z : V) (ht : Tri G univ x y z) : f x y = {component G (x,y,z)} := by
    ext C
    constructor
    · rintro ⟨t,hu,rfl⟩; exact same_edge hk hu ht
    · rintro rfl; exact ⟨_,ht,rfl⟩
  have sym (x y : V) (_ : Edge G univ x y) : f x y = f y x := by
    ext C
    exact ⟨fun ⟨z,t,h⟩ => ⟨z,t.rev,(flip_eq t).symm.trans h⟩,
      fun ⟨z,t,h⟩ => ⟨z,t.rev,(flip_eq t).symm.trans h⟩⟩
  have tri (x y z : V) (ht : Tri G univ x y z) : f x y = f x z := by
    rw [eq x y z ht,eq x z y ht.rev.rot,swap_eq ht]
  apply card_le_one.mpr
  intro C hc D hd
  obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := mem_image.mp hc
  obtain ⟨⟨r,s,t⟩,hu,rfl⟩ := mem_image.mp hd
  have ha : Tri G univ a b c := (mem_filter.mp ht).2
  have hr : Tri G univ r s t := (mem_filter.mp hu).2
  have hh := hn.uniform p h f sym tri ha.1 hr.1
  rw [eq _ _ _ ha,eq _ _ _ hr] at hh
  exact Set.singleton_injective hh

theorem near_decision [DecidableRel G.Adj] (hn : Near P G univ) (p : Plane P G univ)
    (h : TwoConnected G univ) (hk : NoFour G univ) :
    (codes G).card ≤ 2 ∧
    ((codes G).toList.any (fun b => localTest G (decode G b)) = true ↔
      ∃ w : List V, G.WordRepresents w) := by
  constructor
  · rw [code_size]
    have := one_bit hn p h hk
    rcases (show count G = 0 ∨ count G = 1 by omega) with he|he <;> simp [he]
  · rw [← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents]
    simp only [List.any_eq_true,mem_toList,localTest_iff]
    constructor
    · rintro ⟨b,_,hd,ho⟩
      obtain ⟨w,hw,_⟩ := hn.realize p hd ho
      exact (word_iff_good _).mpr ⟨w,hw⟩
    · intro hw
      obtain ⟨d⟩ := p.decompose
      obtain ⟨b,hb,hb'⟩ := (show ∃ b ∈ codes G, d.passes (decode G b) from by
        have := d.recognize_iff.mpr hw
        simpa only [Pieces.recognize,List.any_eq_true,mem_toList,Pieces.fixed_iff] using this)
      exact ⟨b,hb,hb'.1,hb'.2.1⟩
end PW.Propagation
