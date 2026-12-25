module
public import PlanarWords.Words
/-! Transitive closure on a finite set by a bounded number of expansions. -/
@[expose] public section
noncomputable section
namespace PW
open Finset Relation
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] (R : α → α → Prop)

def spread (S : Finset α) := S ∪ univ.filter (fun y => ∃ x ∈ S, R x y)

def layers (x : α) : ℕ → Finset α
  | 0 => {x}
  | n+1 => spread R (layers x n)

def reach (x : α) := layers R x (Fintype.card α)

@[simp] theorem spread_iff {S : Finset α} {y : α} :
    y ∈ spread R S ↔ y ∈ S ∨ ∃ x ∈ S, R x y := by simp [spread]

theorem spread_increase (S : Finset α) : S ⊆ spread R S := subset_union_left

theorem layers_grow (x : α) (n : ℕ) :
    n < (layers R x n).card ∨ spread R (layers R x n) = layers R x n := by
  induction n with
  | zero => left; simp [layers]
  | succ n ih =>
    rw [layers]
    by_cases h : spread R (layers R x n) = layers R x n
    · right; rw [h]; exact h
    · have hh := card_lt_card (show layers R x n ⊂ spread R (layers R x n) from
        ⟨spread_increase _ _,fun hs => h (Subset.antisymm hs (spread_increase _ _))⟩)
      have := ih.resolve_right h; left; omega

theorem reach_closed (x : α) : spread R (reach R x) = reach R x :=
  (layers_grow R x (Fintype.card α)).resolve_left (not_lt.mpr (card_le_univ _))

theorem mem_layers_self (x : α) (n : ℕ) : x ∈ layers R x n := by
  induction n with
  | zero => simp [layers]
  | succ n ih => exact spread_increase R _ ih

theorem reach_iff {x y : α} : y ∈ reach R x ↔ ReflTransGen R x y := by
  constructor
  · unfold reach
    generalize Fintype.card α = k
    induction k generalizing y with
    | zero => simp only [layers,mem_singleton]; rintro rfl; exact .refl
    | succ k ih =>
      rw [layers,spread_iff]
      rintro (h|⟨z,h,e⟩)
      · exact ih h
      · exact (ih h).tail e
  · intro h
    induction h with
    | refl => exact mem_layers_self R _ _
    | tail _ e ih =>
      rw [← reach_closed R]
      exact (spread_iff R).mpr (.inr ⟨_,ih,e⟩)

theorem reach_eq (sym : ∀ a b, R a b → R b a) {x y : α} (hy : y ∈ reach R x) :
    reach R x = reach R y := by
  have hh := (reach_iff R).mp hy
  have rev : ReflTransGen R y x := by
    clear hy
    induction hh with
    | refl => exact .refl
    | tail _ e ih => exact .head (sym _ _ e) ih
  ext z; rw [reach_iff,reach_iff]
  exact ⟨fun h => rev.trans h,fun h => hh.trans h⟩
end PW

