module
public import PlanarWords.Hakimi

/-! Eliminating the prescribed coordinates. The two endpoint values of
the projected function just encode the required total. -/
@[expose] public section
namespace PW
open Finset
variable {β : Type} {W S X Y L M : Faces} {a x y : Vector}

theorem mass_union (x : Vector) (h : Disjoint X Y) :
    mass x (X ∪ Y) = mass x X + mass x Y := sum_union h

theorem mass_eq (h : ∀ i ∈ S, x i = y i) : mass x S = mass y S := sum_congr rfl h

namespace Net
variable (D : Net β)
def T (W : Faces) := D.F \ W
def K (W : Faces) (a : Vector) := D.m - mass a W
def raw (a : Vector) (X L : Faces) := D.g (X ∪ L) - mass a L - 2
def bound (W : Faces) (a : Vector) (X : Faces) : ℤ :=
  if X = ∅ then 0 else if X = D.T W then D.K W a else
    W.powerset.inf' ⟨∅,mem_powerset.mpr (empty_subset _)⟩ (D.raw a X)

def Test (W : Faces) (a : Vector) :=
  PartitionTest (D.T W) (D.K W a) (D.bound W a)

def Mixed (W : Faces) (S : Faces) := S ∩ D.T W ≠ ∅ ∧ S ∩ D.T W ≠ D.T W

theorem attain (hn : X ≠ ∅) (hp : X ≠ D.T W) (a : Vector) :
    ∃ L ⊆ W, D.bound W a X = D.raw a X L := by
  simp only [bound,hn,hp,↓reduceIte]
  obtain ⟨L,hl,he⟩ := W.powerset.exists_mem_eq_inf' ⟨∅,mem_powerset.mpr (empty_subset _)⟩ (D.raw a X)
  exact ⟨L,mem_powerset.mp hl,he⟩

theorem le_raw (hn : X ≠ ∅) (hp : X ≠ D.T W) (a : Vector) (hl : L ⊆ W) :
    D.bound W a X ≤ D.raw a X L := by
  simp only [bound,hn,hp,↓reduceIte]
  exact inf'_le _ (mem_powerset.mpr hl)

theorem crossing (W : Faces) (a : Vector) : CrossSub (D.T W) (D.bound W a) := by
  intro X Y hx hy hi hu
  obtain ⟨L,hl,el⟩ := D.attain (W := W) (X := X) (by fsets) (by fsets) a
  obtain ⟨M,hm,em⟩ := D.attain (W := W) (X := Y) (by fsets) (by fsets) a
  have bi := D.le_raw (W := W) hi.ne_empty (by fsets) a
    (show L ∩ M ⊆ W by fsets)
  have bu := D.le_raw (by intro he; simp at he; simp [he.1] at hi) hu a (show L ∪ M ⊆ W by fsets)
  have hd : Disjoint (D.T W) W := by unfold T; fsets
  have hh : D.g ((X ∪ L) ∩ (Y ∪ M)) + D.g (X ∪ L ∪ (Y ∪ M)) ≤
      D.g (X ∪ L) + D.g (Y ∪ M) := hits_submod _ _ _ _ _
  rw [show (X ∪ L) ∩ (Y ∪ M) = X ∩ Y ∪ (L ∩ M) by fsets,
      show X ∪ L ∪ (Y ∪ M) = X ∪ Y ∪ (L ∪ M) by fsets] at hh
  have ha : mass a (L ∪ M) + mass a (L ∩ M) = mass a L + mass a M := sum_union_inter
  rw [el,em]
  unfold raw at *
  omega

theorem test_of_vector (hw : W ⊆ D.F) (ht : mass x D.F = D.m)
    (ha : ∀ i ∈ W, x i = a i)
    (hm : ∀ S ⊆ D.F, D.Mixed W S → mass x S ≤ D.g S - 2) : D.Test W a := by
  have hd : Disjoint (D.T W) W := by unfold T; fsets
  have he : D.T W ∪ W = D.F := by unfold T; fsets
  have ht' : mass x (D.T W) = D.K W a := by
    have hh := mass_union x hd
    rw [he,ht,mass_eq ha] at hh
    unfold K; omega
  apply necessary (x := x)
  refine ⟨ht',?_⟩
  intro X hx
  change mass x X ≤ _
  by_cases hn : X = ∅
  · simp [hn,mass,bound]
  by_cases hp : X = D.T W
  · rw [hp,ht']; simp [bound,← hp,hn]
  obtain ⟨L,hl,el⟩ := D.attain hn hp a
  have hh := hm (X ∪ L) (by rw [← he]; fsets) (by
    unfold Mixed
    rw [show (X ∪ L) ∩ D.T W = X by fsets]
    exact ⟨hn,hp⟩)
  rw [mass_union x (by fsets : Disjoint X L),
    mass_eq (show ∀ i ∈ L, x i = a i from fun i hi => ha i (hl hi))] at hh
  rw [el,raw]; omega

theorem vector_of_test (hw : W ⊆ D.F) (hz : D.T W = ∅ → D.K W a = 0)
    (h : D.Test W a) :
    ∃ x, mass x D.F = D.m ∧ (∀ i ∈ W, x i = a i) ∧
      ∀ S ⊆ D.F, D.Mixed W S → mass x S ≤ D.g S - 2 := by
  have hf : D.bound W a (D.T W) = D.K W a := by
    by_cases he : D.T W = ∅
    · simp [bound,he,hz he]
    simp [bound,he]
  have hb : Bounds (D.T W) (D.K W a) (D.bound W a) :=
    ⟨by simp [bound],hf,h.1,h.2,D.crossing W a⟩
  obtain ⟨y,ht,hy⟩ := integral hb
  let x : Vector := fun i => if i ∈ W then a i else y i
  have ha : ∀ i ∈ W, x i = a i := by intro i hi; simp [x,hi]
  have ht' : ∀ X ⊆ D.T W, mass x X = mass y X := by
    intro X hx
    apply mass_eq
    intro i hi
    simp [x,(mem_sdiff.mp (hx hi)).2]
  refine ⟨x,?_,ha,?_⟩
  · have hh := mass_union x (show Disjoint (D.T W) W by unfold T; fsets)
    rw [show D.T W ∪ W = D.F by unfold T; fsets,ht' (D.T W) (by rfl),mass_eq ha] at hh
    change mass y _ = _ at ht
    unfold K at ht; omega
  intro S hs hm
  let X := S ∩ D.T W
  let L := S ∩ W
  have dx : X ⊆ D.T W := inter_subset_right
  have dl : L ⊆ W := inter_subset_right
  have he : X ∪ L = S := by unfold X L T; fsets
  have hd : Disjoint X L := by unfold X L T; fsets
  have hu : mass y X ≤ D.raw a X L := (hy X dx).trans (D.le_raw hm.1 hm.2 a dl)
  rw [raw,he] at hu
  have hh := mass_union x hd
  rw [he,ht' _ dx,mass_eq (show ∀ i ∈ L, x i = a i from fun i hi => ha i (dl hi))] at hh
  omega
end Net
end PW

