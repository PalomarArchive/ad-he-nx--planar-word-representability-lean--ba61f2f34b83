module
public import PlanarWords.SplitBlock
public import PlanarWords.Near

/-!
# Capping a triangular cut

Deleting the open side S removes exactly the primal edges whose
two incident faces lie in S. Contracting those dual edges leaves the
three boundary edges and makes the old cut into a single face.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U A B : Finset V}
  {x y z a b : V} {S : Faces} {P : Surface V}

def Removes (P : Surface V) (G : SimpleGraph V) (U A : Finset V) (S : Faces) :=
  ∀ a b, Edge G U a b → (Edge G A a b ↔ ¬ (P.left a b ∈ S ∧ P.left b a ∈ S))

theorem Removes.strict (h : Removes P G U A S) (p : Plane P G U) (ha : A ⊆ U)
    (hs : S ⊆ P.faces) (hr : List.Perm (P.rim G U S) (triangle x y z))
    (hf : ¬Facial P G U x y z) : A ⊂ U := by
  refine ⟨ha,fun hu => hf (sideFace p hs hr ?_)⟩
  intro i j e l r
  exact (h i j e).mp (e.up hu) ⟨l,r⟩

theorem Removes.cap (h : Removes P G U A S) (p : Plane P G U) (ha : A ⊆ U)
    (hr : List.Perm (P.rim G U S) (triangle x y z)) :
    ∃ q, Respects P G U A q ∧ Plane (P.merged q) G A ∧ Facial (P.merged q) G A x y z := by
  obtain ⟨q,hq,pq⟩ := p.contract ha
  have he (i : ℕ) : q i ∈ S ↔ i ∈ S := by
    have hh := hq (fun j => mark j S) (by
      intro a b e hn
      have hh := not_not.mp (mt (h a b e).mpr hn)
      simp [mark,hh.1,hh.2]) i
    simp [mark] at hh
    grind
  let T := (P.merged q).faces.filter (· ∈ S)
  have ht (a b : V) (e : Edge G A a b) :
      (P.merged q).left a b ∈ T ↔ P.left a b ∈ S := by
    rw [mem_filter,and_iff_right (pq.incident e)]
    exact he _
  have eq : (P.merged q).rim G A T = P.rim G U S := by
    unfold Surface.rim
    congr 1
    ext ⟨a,b⟩
    simp only [mem_filter,mem_darts]
    constructor
    · rintro ⟨e,hl,h'⟩
      exact ⟨e.up ha,(ht a b e).mp hl,mt (ht b a e.flip).mpr h'⟩
    · rintro ⟨e,hl,h'⟩
      have f := (h a b e).mpr (fun hb => h' hb.2)
      exact ⟨f,(ht a b f).mpr hl,mt (ht b a f.flip).mp h'⟩
  refine ⟨q,hq,pq,sideFace pq (filter_subset _ _) (eq ▸ hr : List.Perm ((P.merged q).rim G A T)
    (triangle x y z)) ?_⟩
  intro a b e hl hr'
  exact (h a b (e.up ha)).mp e ⟨(ht a b e).mp hl,(ht b a e.flip).mp hr'⟩

theorem triangle_sides (p : Plane P G U) (t : Tri G U x y z)
    (hr : List.Perm (P.rim G U S) (triangle x y z)) :
    ∃ A B, Split G U A B ∧ A ∩ B = {x,y,z} ∧
      Removes P G U A S ∧ Removes P G U B (P.faces \ S) := by
  classical
  let C := ({x,y,z} : Finset V)
  have hc : C ⊆ U := by
    have := t.1.src
    have := t.1.dst
    have := t.2.1.dst
    unfold C; fsets
  have off : ∀ a b, Edge G U a b → a ∉ C → (P.left a b ∈ S ↔ P.left b a ∈ S) := by
    intro a b e ha
    have h₁ : (a,b) ∉ P.rim G U S := by
      intro hh; have := hr.subset hh
      simp [triangle] at this
      unfold C at ha; fsets
    have h₂ : (b,a) ∉ P.rim G U S := by
      intro hh; have := hr.subset hh
      simp [triangle] at this
      unfold C at ha; fsets
    simp [e,e.flip] at h₁ h₂
    exact ⟨h₁,h₂⟩
  let R (a : V) := ∃ b, Edge G U a b ∧ P.left a b ∈ S
  have test (a b : V) (e : Edge G U a b) (ha : a ∉ C) : R a ↔ P.left a b ∈ S := by
    refine ⟨?_,fun h => ⟨b,e,h⟩⟩
    rintro ⟨c,f,hf⟩
    have hh := p.link a (fun i => mark i S) (fun u g => by simp [mark,off a u g ha]) c b f e
    by_contra hb
    simp [mark,hf,hb] at hh
  let L := U.filter fun a => a ∈ C ∨ ¬ R a
  let H := U.filter fun a => a ∈ C ∨ R a
  have both : L ∩ H = C := by
    ext i
    simp only [L,H,mem_inter,mem_filter]
    grind
  have rl : Removes P G U L S ∧ Removes P G U H (P.faces \ S) := by
    suffices h : ∀ a b, Edge G U a b →
        (Edge G L a b ↔ ¬(P.left a b ∈ S ∧ P.left b a ∈ S)) ∧
        (Edge G H a b ↔ ¬(P.left a b ∈ P.faces \ S ∧ P.left b a ∈ P.faces \ S)) from
      ⟨fun a b e => (h a b e).1,fun a b e => (h a b e).2⟩
    intro a b e
    have on : a ∈ C → b ∈ C → (P.left a b ∈ S ↔ P.left b a ∉ S) := by
      intro ha hb
      rcases onTriangle t e ha hb with hm|hm
      · obtain ⟨_,h₁,h₂⟩ := P.mem_rim.mp (hr.symm.subset hm)
        simp [h₁,h₂]
      · obtain ⟨_,h₁,h₂⟩ := P.mem_rim.mp (hr.symm.subset hm)
        simp [h₁,h₂]
    have el : Edge G L a b ↔ a ∈ L ∧ b ∈ L :=
      ⟨fun f => ⟨f.src,f.dst⟩,fun h => ⟨h.1,h.2,e.adj⟩⟩
    have eh : Edge G H a b ↔ a ∈ H ∧ b ∈ H :=
      ⟨fun f => ⟨f.src,f.dst⟩,fun h => ⟨h.1,h.2,e.adj⟩⟩
    rw [el,eh]
    simp only [L,H,mem_filter,mem_sdiff,e.src,e.dst,p.incident e,p.incident e.flip,true_and]
    have := test a b e
    have := test b a e.flip
    have := off a b e
    have := off b a e.flip
    grind
  refine ⟨L,H,⟨filter_subset _ _,filter_subset _ _,?_,?_,?_⟩,both,rl⟩
  · intro a ha; simp [L,H,ha]; tauto
  · intro a b e
    rw [rl.1 a b e,rl.2 a b e,mem_sdiff,mem_sdiff]
    tauto
  · intro a b ha hb ia ib
    exact tri_clique t (both ▸ mem_inter.mpr ⟨ha,hb⟩ : a ∈ C)
      (both ▸ mem_inter.mpr ⟨ia,ib⟩ : b ∈ C)
end PW
