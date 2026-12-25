module
public import PlanarWords.Cycles

/-!
# Combinatorial sphere maps

An oriented dart is labelled by its left face. The local link and dual
are connected, shore boundaries are circulations, and every circulation
has integral face winding numbers. The last condition is the vanishing
of first integral homology, written out on edges. No vertex order, triangle
sign or orientation feasibility condition occurs in the definition.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset List
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {l : Darts V} {x y : V} {S : Faces}

structure Surface (V : Type) where
  faces : Faces
  left : V → V → ℕ

def darts (G : SimpleGraph V) (U : Finset V) :=
  (U ×ˢ U).filter fun e => G.Adj e.1 e.2

omit [DecidableEq V] in
@[simp] theorem mem_darts {e : V × V} : e ∈ darts G U ↔ Edge G U e.1 e.2 :=
  ⟨fun h => ⟨(Finset.mem_product.mp (Finset.mem_filter.mp h).1).1,
    (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2, (Finset.mem_filter.mp h).2⟩,
   fun a => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.src, a.dst⟩, a.adj⟩⟩

namespace Surface
variable (P : Surface V)

def rim (G : SimpleGraph V) (U : Finset V) (S : Faces) : Darts V :=
  ((darts G U).filter fun e => P.left e.1 e.2 ∈ S ∧ P.left e.2 e.1 ∉ S).toList

omit [DecidableEq V] in
@[simp] theorem mem_rim {e : V × V} :
    e ∈ P.rim G U S ↔ Edge G U e.1 e.2 ∧ P.left e.1 e.2 ∈ S ∧ P.left e.2 e.1 ∉ S := by
  simp [rim]

omit [DecidableEq V] in
theorem legal (G : SimpleGraph V) (U : Finset V) (S : Faces) : Legal G U (P.rim G U S) :=
  fun _ he => (P.mem_rim.mp he).1

omit [DecidableEq V] in
theorem nodup (G : SimpleGraph V) (U : Finset V) (S : Faces) :
    (P.rim G U S).Nodup := nodup_toList _

omit [DecidableEq V] in
theorem no_reverse (he : (x,y) ∈ P.rim G U S) : (y,x) ∉ P.rim G U S :=
  fun hf => (P.mem_rim.mp he).2.2 (P.mem_rim.mp hf).2.1
end Surface

def flux (l : Darts V) (x y : V) : ℤ := (l.count (x,y) : ℤ) - l.count (y,x)

structure Plane (P : Surface V) (G : SimpleGraph V) (U : Finset V) : Prop where
  incident : ∀ ⦃x y⦄, Edge G U x y → P.left x y ∈ P.faces
  balance : ∀ S, Balanced (P.rim G U S)
  link : ∀ (x : V) (z : Vector), (∀ y, Edge G U x y → z (P.left x y) = z (P.left y x)) →
    ∀ y t, Edge G U x y → Edge G U x t → z (P.left x y) = z (P.left x t)
  connected : ∀ z : Vector, (∀ x y, Edge G U x y → z (P.left x y) = z (P.left y x)) →
    ∀ i ∈ P.faces, ∀ j ∈ P.faces, z i = z j
  winding : ∀ l, Legal G U l → Balanced l → ∃ z : Vector,
    ∀ x y, Edge G U x y → flux l x y = z (P.left x y) - z (P.left y x)

variable {P : Surface V}

theorem flux_perm {k : Darts V} (hp : l ~ k) (x y : V) : flux l x y = flux k x y := by
  simp [flux,hp.count_eq]

theorem flux_rim (S : Faces) (h : Edge G U x y) :
    flux (P.rim G U S) x y = mark (P.left x y) S - mark (P.left y x) S := by
  have hc : ∀ a b, Edge G U a b → (P.rim G U S).count (a,b) =
      if P.left a b ∈ S ∧ P.left b a ∉ S then 1 else 0 := by
    intro a b e
    split
    · exact count_eq_one_of_mem (P.nodup _ _ _) (P.mem_rim.mpr ⟨e,by assumption⟩)
    · apply count_eq_zero.mpr; rw [P.mem_rim]; simp_all
  rw [flux,hc _ _ h,hc _ _ h.flip]
  unfold mark; split_ifs <;> grind

/-- Two nontrivial shores with the same directed boundary coincide.
Connectedness eliminates the additive constant in the winding numbers. -/
theorem Plane.same_shore {A B : Faces} (p : Plane P G U) (ha : A ⊆ P.faces) (hb : B ⊆ P.faces)
    (he : P.rim G U A ~ P.rim G U B) (hn : (P.rim G U A) ≠ []) : A = B := by
  obtain ⟨⟨x,y⟩,hx⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨ex,h₁,_⟩ := P.mem_rim.mp hx
  have h₂ := (P.mem_rim.mp (he.subset hx)).2.1
  let z : Vector := fun i => mark i A - mark i B
  have hz : ∀ u v, Edge G U u v → z (P.left u v) = z (P.left v u) := by
    intro u v e
    have := flux_perm he u v
    rw [flux_rim A e,flux_rim B e] at this
    unfold z; omega
  ext i
  by_cases hi : i ∈ P.faces
  · have hh := p.connected z hz i hi _ (p.incident ex)
    change P.left x y ∈ A at h₁
    change P.left x y ∈ B at h₂
    simp [z,mark,h₁,h₂] at hh
    split_ifs at hh <;> grind
  · fsets

theorem Plane.nonempty {A : Faces} (p : Plane P G U) (ha : A ⊆ P.faces) (hn : A ≠ ∅)
    (hp : A ≠ P.faces) : P.rim G U A ≠ [] := by
  intro he
  have hz : ∀ x y, Edge G U x y → mark (P.left x y) A = mark (P.left y x) A := by
    intro x y e
    have := flux_rim (P := P) A e
    rw [he] at this
    simp [flux] at this
    omega
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  apply hp
  refine subset_antisymm ha fun j hj => ?_
  have h := p.connected (fun i => mark i A) hz i (ha hi) j hj
  simpa [mark,hi] using h.symm

end PW

