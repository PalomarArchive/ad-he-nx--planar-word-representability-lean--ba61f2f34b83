module
public import PlanarWords.Caps

/-!
# Dissecting a two-connected plane block

The recursive certificate below follows the separating-triangle rule.
Both children inherit their embeddings by face contraction, the common
triangle is a face on each side, and every block remains two-connected.
A block on n ≥ 4 vertices needs at most n − 4 such splits.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U A B : Finset V}
  {x y z : V} {P Q R : Surface V} {S : Faces}

def AllFacial (P : Surface V) (G : SimpleGraph V) (U : Finset V) :=
  ∀ x y z, Tri G U x y z → Facial P G U x y z ∨ Facial P G U y x z

structure TriangleCut (P Q R : Surface V) (G : SimpleGraph V) (U A B : Finset V)
    (x y z : V) (S : Faces) : Prop where
  plane : Plane P G U
  block : TwoConnected G U
  triangle : Tri G U x y z
  separates : ¬Facial P G U x y z ∧ ¬Facial P G U y x z
  shore : S ⊆ P.faces
  rim : List.Perm (P.rim G U S) (PW.triangle x y z)
  split : Split G U A B
  overlap : A ∩ B = {x,y,z}
  left : Removes P G U A S
  right : Removes P G U B (P.faces \ S)
  inheritLeft : ∃ q, Respects P G U A q ∧ Q = P.merged q
  inheritRight : ∃ q, Respects P G U B q ∧ R = P.merged q
  capLeft : Facial Q G A x y z
  capRight : Facial R G B y x z

namespace TriangleCut
variable (c : TriangleCut P Q R G U A B x y z S)
include c

theorem proper : A ⊂ U ∧ B ⊂ U :=
  ⟨c.left.strict c.plane c.split.left c.shore c.rim c.separates.1,
    c.right.strict c.plane c.split.right sdiff_subset (reverse_rim c.plane c.rim) c.separates.2⟩

theorem sizes : A.card + B.card = U.card + 3 ∧ 4 ≤ A.card ∧ 4 ≤ B.card := by
  have he : A ∪ B = U := Subset.antisymm (union_subset c.split.left c.split.right)
    (fun _ hu => mem_union.mpr (c.split.cover hu))
  have hi : (A ∩ B).card = 3 := by
    simp [c.overlap,c.triangle.1.ne,c.triangle.2.1.ne,c.triangle.2.2.ne.symm]
  have h := card_union_add_card_inter A B
  rw [he,hi] at h
  have := card_lt_card c.proper.1
  have := card_lt_card c.proper.2
  omega

theorem children : TwoConnected G A ∧ TwoConnected G B :=
  ⟨c.split.block c.block (by have := c.sizes; omega),
    c.split.flip.block c.block (by have := c.sizes; omega)⟩
end TriangleCut

theorem TwoConnected.cut (h : TwoConnected G U) (p : Plane P G U) (t : Tri G U x y z)
    (hn : ¬Facial P G U x y z ∧ ¬Facial P G U y x z) :
    ∃ Q R A B S, TriangleCut P Q R G U A B x y z S ∧ Plane Q G A ∧ Plane R G B := by
  obtain ⟨S,hs,hr⟩ := p.triangle_shore t
  obtain ⟨A,B,s,he,ha,hb⟩ := triangle_sides p t hr
  obtain ⟨q,hq,pq,ca⟩ := ha.cap p s.left hr
  obtain ⟨r,hR,pr,cb⟩ := hb.cap p s.right (reverse_rim p hr)
  exact ⟨_,_,A,B,S,⟨p,h,t,hn,hs,hr,s,he,ha,hb,⟨q,hq,rfl⟩,⟨r,hR,rfl⟩,ca,cb⟩,pq,pr⟩

inductive Dissection (G : SimpleGraph V) :
    {U : Finset V} → Surface V → Pieces G U → Prop
  | exempt {U : Finset V} {P : Surface V} (p : Plane P G U) (h : TwoConnected G U) (hs : Small G U)
      (hf : AllFacial P G U) : Dissection G P (.small hs.1 hs.2)
  | leaf {U : Finset V} {P : Surface V} (h : TwoConnected G U) (hn : ¬Small G U) (ht : Terminal P G U) :
      Dissection G P (.leaf P ht)
  | cut {U A B : Finset V} {P Q R : Surface V} {x y z : V} {S : Faces} {d : Pieces G A} {e : Pieces G B}
      (c : TriangleCut P Q R G U A B x y z S)
      (left : Dissection G Q d) (right : Dissection G R e) :
      Dissection G P (.join c.split d e)

theorem TwoConnected.dissect (h : TwoConnected G U) (p : Plane P G U) :
    ∃ d : Pieces G U, Dissection G P d := by
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    by_cases hf : AllFacial P G U
    · by_cases sm : Small G U
      · exact ⟨_,.exempt p h sm hf⟩
      have hk := p.noFour_of_facial sm h.path (h.noLoop p) hf
      exact ⟨_,.leaf h sm ⟨p,h.noLoop p,hk,hf⟩⟩
    unfold AllFacial at hf
    push Not at hf
    obtain ⟨x,y,z,t,hf⟩ := hf
    obtain ⟨Q,R,A,B,S,c,pa,pb⟩ := h.cut p t hf
    obtain ⟨d,hd⟩ := ih A c.proper.1 c.children.1 pa
    obtain ⟨e,he⟩ := ih B c.proper.2 c.children.2 pb
    exact ⟨_,.cut c hd he⟩

def Pieces.splits : {U : Finset V} → Pieces G U → ℕ
  | _, .join _ d e => d.splits + e.splits + 1
  | _, .small _ _ => 0
  | _, .leaf _ _ => 0

theorem Dissection.bound {d : Pieces G U} (h : Dissection G P d) :
    d.splits ≤ U.card - 4 := by
  induction h with
  | exempt | leaf => simp [Pieces.splits]
  | cut c _ _ l r =>
    rw [Pieces.splits]
    have := c.sizes
    omega
end PW
