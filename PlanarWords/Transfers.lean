module
public import PlanarWords.Gap
/-!
# Two-unit transfers instead of flow variables

For each ordered terminal pair we ask for a second orientation whose
outdegrees agree with the base orientation except for a transfer of two.
Subtracting the two orientations gives the usual signed flow. The cut
conditions for all these outdegree realizations follow by Hakimi's theorem.
-/
@[expose] public section
namespace PW.Net
open Finset
variable {β : Type} (D : Net β) {W : Faces} {a x : Vector}

abbrev Scenario := Option (ℕ × ℕ)
def casesFor (W : Faces) : Finset Scenario :=
  insert none (((D.T W) ×ˢ (D.T W)).image some)

@[simp] theorem base_mem (W : Faces) : none ∈ D.casesFor W := by simp [casesFor]
@[simp] theorem transfer_mem (s t : ℕ) :
    some (s,t) ∈ D.casesFor W ↔ s ∈ D.T W ∧ t ∈ D.T W := by simp [casesFor]

def move : Scenario → Vector
  | none => fun _ => 0
  | some (s,t) => fun i => 2 * (mark i {s} - mark i {t})

theorem mass_move (s t : ℕ) (S : Faces) :
    mass (move (some (s,t))) S = 2 * (mark s S - mark t S) := by
  simp only [mass,move,← mul_sum,sum_sub_distrib,mark_sum]

theorem move_total {q : Scenario} (hq : q ∈ D.casesFor W) : mass (move q) D.F = 0 := by
  rcases q with _|⟨s,t⟩
  · simp [mass,move]
  obtain ⟨hs,ht⟩ := D.transfer_mem _ _ |>.mp hq
  rw [mass_move]
  simp [mark,(mem_sdiff.mp hs).1,(mem_sdiff.mp ht).1]

theorem move_bound {q : Scenario} (hq : q ∈ D.casesFor W) (S : Faces) :
    mass (move q) S ≤ 0 ∨ (D.Mixed W S ∧ mass (move q) S ≤ 2) := by
  rcases q with _|⟨s,t⟩
  · simp [mass,move]
  obtain ⟨hs,ht⟩ := D.transfer_mem _ _ |>.mp hq
  rw [mass_move]
  by_cases h : s ∈ S
  · by_cases g : t ∈ S
    · simp [mark,h,g]
    refine Or.inr ⟨⟨nonempty_iff_ne_empty.mp ⟨s,mem_inter.mpr ⟨h,hs⟩⟩,?_⟩,by simp [mark,h,g]⟩
    intro he
    exact g (mem_inter.mp (show t ∈ S ∩ D.T W by rw [he]; exact ht)).1
  · left; simp [mark,h]; split <;> omega

theorem transfer (h : D.Prescribed W a) (hf : mass x D.F = D.m)
    (ha : ∀ i ∈ W, x i = a i)
    (hm : ∀ S ⊆ D.F, D.Mixed W S → mass x S ≤ D.g S - 2)
    {q : Scenario} (hq : q ∈ D.casesFor W) :
    ∃ t, D.tails t ∧ ∀ i ∈ D.F, loadAt D.E t i = x i + move q i := by
  let y : Vector := fun i => x i + move q i
  have he (S : Faces) : mass y S = mass x S + mass (move q) S := sum_add_distrib
  have hy : mass y D.F = D.m := by rw [he,hf,D.move_total hq,add_zero]
  have hb (S : Faces) (hs : S ⊆ D.F) : mass y S ≤ D.g S := by
    rw [he]
    rcases D.move_bound hq S with hh|⟨hh,h'⟩
    · have := (D.allCuts h hf ha hm hs).1; omega
    · have := hm _ hs hh; omega
  obtain ⟨t,ht,ht'⟩ := hakimi D.left D.right hy hb
  refine ⟨t,ht,?_⟩
  intro i hi
  have := ht' {i} (singleton_subset_iff.mpr hi)
  simpa [mass,y] using this.symm

theorem simultaneous (h : D.Prescribed W a) (ht : D.Test W a) :
    ∃ (x : Vector) (t : Scenario → β → ℕ), (∀ i ∈ W, x i = a i) ∧
      ∀ q ∈ D.casesFor W, D.tails (t q) ∧
        ∀ i ∈ D.F, loadAt D.E (t q) i = x i + move q i := by
  obtain ⟨x,hf,ha,hm⟩ := D.vector_of_test h.subset (D.zeroTotal h) ht
  have all (q : Scenario) : ∃ t : β → ℕ, q ∈ D.casesFor W →
      D.tails t ∧ ∀ i ∈ D.F, loadAt D.E t i = x i + move q i := by
    by_cases hq : q ∈ D.casesFor W
    · obtain ⟨t,hh⟩ := D.transfer h hf ha hm hq
      exact ⟨t,fun _ => hh⟩
    · exact ⟨D.L,fun hh => False.elim (hq hh)⟩
  choose t ht' using all
  exact ⟨x,t,ha,ht'⟩

theorem witness {S : Faces} (h : D.Mixed W S) :
    ∃ s ∈ D.T W, ∃ t ∈ D.T W, mass (move (some (s,t))) S = 2 := by
  obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr h.1
  obtain ⟨t,ht,hh⟩ := exists_of_ssubset (show S ∩ D.T W ⊂ D.T W from
    ⟨inter_subset_right,fun hh => h.2 (Subset.antisymm inter_subset_right hh)⟩)
  have hn : t ∉ S := fun h' => hh (mem_inter.mpr ⟨h',ht⟩)
  refine ⟨s,(mem_inter.mp hs).2,t,ht,?_⟩
  rw [mass_move]; simp [mark,(mem_inter.mp hs).1,hn]
end PW.Net

