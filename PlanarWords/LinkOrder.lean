module
public import PlanarWords.Rotation
public import PlanarWords.Shores

/-! Recovering the vertex rotations when a face occurs in only one
sector at each vertex. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V}

def SimpleSectors (P : Surface V) (G : SimpleGraph V) (U : Finset V) :=
  ∀ x y t, Edge G U x y → Edge G U x t → P.left x y = P.left x t → y = t

private theorem orbit_iff (f : Equiv.Perm V) (y t : V) :
    (∃ n : ℕ, (⇑f)^[n] y = f t) ↔ ∃ n : ℕ, (⇑f)^[n] y = t := by
  let S := univ.filter (fun v => ∃ n : ℕ, (⇑f)^[n] y = v)
  have he (v : V) : v ∈ S ↔ ∃ n : ℕ, (⇑f)^[n] y = v := by simp [S]
  have hs : S.image f ⊆ S := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨n,rfl⟩ := (he a).mp ha
    exact (he _).mpr ⟨n+1,Function.iterate_succ_apply' _ _ _⟩
  have hh : S.image f = S :=
    eq_of_subset_of_card_le hs (card_image_of_injective S f.injective).symm.le
  rw [← he,← he t]
  constructor
  · intro hn
    obtain ⟨a,ha,hh'⟩ := mem_image.mp (show f t ∈ S.image f from hh.symm ▸ hn)
    exact f.injective hh' ▸ ha
  · intro ht; exact hs (mem_image_of_mem f ht)

theorem Plane.rotation (p : Plane P G U) (hd : SimpleSectors P G U)
    (hn : ∀ x y, Edge G U x y → P.left x y ≠ P.left y x) : Nonempty (Rotation P G U) := by
  have hh (x y : V) : ∃ t, (Edge G U x t ↔ Edge G U x y) ∧
      (Edge G U x y → P.left x y = P.left t x) ∧ (¬Edge G U x y → t = y) := by
    by_cases h : Edge G U x y
    · let S : Faces := {P.left x y}
      have hy : (y,x) ∈ P.rim G U (P.faces \ S) := by
        simp [S,h.flip,p.incident h.flip,(hn x y h).symm]
      have hx := (p.balance _).exit (P.legal _ _ _) hy
      obtain ⟨⟨t,z⟩,ht,hz⟩ := List.mem_map.mp hx
      change t = x at hz
      subst t
      obtain ⟨e,_,he⟩ := P.mem_rim.mp ht
      have he' : P.left z x ∈ S := by
        by_contra hb
        exact he (mem_sdiff.mpr ⟨p.incident e.flip,hb⟩)
      exact ⟨z,iff_of_true e h,fun _ => (mem_singleton.mp he').symm,fun he => (he h).elim⟩
    · exact ⟨y,Iff.rfl,fun e => (h e).elim,fun _ => rfl⟩
  choose f hf using hh
  have hinj (x : V) : Function.Injective (f x) := by
    intro y t he
    have hh : Edge G U x y ↔ Edge G U x t := by
      rw [← (hf x y).1,← (hf x t).1,he]
    by_cases hy : Edge G U x y
    · exact hd _ _ _ hy (hh.mp hy) (by rw [(hf x y).2.1 hy,(hf x t).2.1 (hh.mp hy),he])
    rw [(hf x y).2.2 hy,(hf x t).2.2 (mt hh.mpr hy)] at he
    exact he
  let N (x : V) : Equiv.Perm V := Equiv.ofBijective (f x)
    (Finite.injective_iff_bijective.mp (hinj x))
  have hp (x y : V) : Edge G U x (N x y) ↔ Edge G U x y := (hf x y).1
  have hv (x y : V) (e : Edge G U x y) : P.left x y = P.left (N x y) x := (hf x y).2.1 e
  refine ⟨⟨N,hp,?_,hv⟩⟩
  intro x y t ey et
  let R (u : V) := ∃ n : ℕ, (⇑(N x))^[n] y = u
  let S (i : ℕ) := ∃ u, Edge G U x u ∧ R u ∧ P.left x u = i
  let z : Vector := fun i => if S i then 1 else 0
  have hz (u : V) (e : Edge G U x u) : z (P.left x u) = (if R u then 1 else 0) := by
    have hs : S (P.left x u) ↔ R u := by
      constructor
      · rintro ⟨v,ev,hv',he⟩; exact hd x v u ev e he ▸ hv'
      · exact fun h => ⟨u,e,h,rfl⟩
    by_cases hr : R u <;> simp [z,hs,hr]
  have link (v : V) (e : Edge G U x v) : z (P.left x v) = z (P.left v x) := by
    obtain ⟨u,rfl⟩ := (N x).surjective v
    have eu := (hp x u).mp e
    rw [← hv x u eu,hz _ e,hz _ eu]
    have h : R (N x u) ↔ R u := orbit_iff _ _ _
    by_cases hr : R u <;> simp [h,hr]
  have hl := p.link x z link y t ey et
  have hy : R y := ⟨0,rfl⟩
  rw [hz _ ey,hz _ et,ite_eq_left hy] at hl
  change R t
  by_contra ht; simp [ht] at hl
end PW

