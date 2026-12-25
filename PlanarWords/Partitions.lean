module
public import PlanarWords.Real

/-! Explicit partitions. A list orders the nonempty disjoint blocks;
the order is immaterial. The second sum can be taken on complements
after subtracting K once per block. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
inductive Parts : Faces → List Faces → Prop
  | nil : Parts ∅ []
  | cons {S B : Faces} {l : List Faces} : B.Nonempty → Disjoint B S →
      Parts S l → Parts (B ∪ S) (B :: l)

def amount (f : Faces → ℤ) (l : List Faces) := (l.map f).sum
def Checks (T : Faces) (K : ℤ) (f : Faces → ℤ) (l : List Faces) :=
  K ≤ amount f l ∧ -K ≤ amount (dual T K f) l

theorem checks_formula (T : Faces) (K : ℤ) (f : Faces → ℤ) (l : List Faces) :
    Checks T K f l ↔ K ≤ (l.map f).sum ∧
      ((l.length : ℤ) - 1) * K ≤ (l.map fun X => f (T \ X)).sum := by
  have hh : amount (dual T K f) l = (l.map fun X => f (T \ X)).sum - l.length * K := by
    induction l with
    | nil => simp [amount]
    | cons B l ih =>
      change dual T K f B + amount (dual T K f) l = _
      rw [ih]
      simp only [dual,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  rw [Checks,hh,sub_mul,one_mul]; unfold amount; omega

variable {S T X : Faces} {l : List Faces} {f : Faces → ℤ} {c K : ℤ}

theorem Parts.cost (h : Parts S l) (f : Faces → ℤ) : Cost f S (amount f l) := by
  induction h with
  | nil => exact .nil
  | cons hn hd _ ih => exact .cons hn hd ih

theorem Cost.parts (h : Cost f S c) : ∃ l, Parts S l ∧ amount f l = c := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons B S c hn hd _ ih =>
    obtain ⟨l,hl,rfl⟩ := ih
    exact ⟨B::l,.cons hn hd hl,rfl⟩

theorem test_lists : PartitionTest T K f ↔ ∀ l, Parts T l → Checks T K f l := by
  constructor
  · intro h l hl; exact ⟨h.1 _ (hl.cost _),h.2 _ (hl.cost _)⟩
  · intro h
    constructor <;> intro c hc <;> obtain ⟨l,hl,rfl⟩ := hc.parts
    · exact (h _ hl).1
    · exact (h _ hl).2

theorem Parts.count (h : Parts S l) : l.length ≤ S.card := by
  induction h with
  | nil => simp
  | cons hn hd _ ih =>
    rw [List.length_cons,card_union_of_disjoint hd]
    have := card_pos.mpr hn; omega

theorem Parts.block (h : Parts S l) (hx : X ∈ l) :
    X.Nonempty ∧ X ⊆ S ∧ X.card + l.length ≤ S.card + 1 := by
  induction h with
  | nil => simp at hx
  | @cons S B l hn hd h ih =>
    rw [List.length_cons,card_union_of_disjoint hd]
    rcases List.mem_cons.mp hx with rfl|hx
    · have := h.count
      exact ⟨hn,subset_union_left,by omega⟩
    obtain ⟨hp,hs,hh⟩ := ih hx
    have := card_pos.mpr hn
    exact ⟨hp,hs.trans subset_union_right,by omega⟩

theorem Parts.singleton (T : Faces) :
    Parts T (T.toList.map fun i => {i}) := by
  suffices hh : ∀ l : List ℕ, l.Nodup → Parts l.toFinset (l.map fun i => {i}) by
    simpa using hh T.toList T.nodup_toList
  intro l hn
  induction l with
  | nil => simpa using Parts.nil
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    simpa using Parts.cons (singleton_nonempty i) (by simp [hi]) (ih hl)

theorem sum_singletons (T : Faces) (f : Faces → ℤ) :
    amount f (T.toList.map fun i => {i}) = ∑ i ∈ T, f {i} := by
  simp [amount,List.map_map,Function.comp_def,Finset.sum_map_toList]

theorem amount_lower (h : Parts S l) (hb : ∀ X ∈ l, 2 * (X.card : ℤ) ≤ f X) :
    2 * (S.card : ℤ) ≤ amount f l := by
  induction h with
  | nil => simp [amount]
  | @cons S B l hn hd _ ih =>
    have := hb B (by simp)
    specialize ih fun X hx => hb X (List.mem_cons_of_mem _ hx)
    rw [card_union_of_disjoint hd]
    change _ ≤ f B + amount f l
    omega

private theorem co_lower (h : Parts S l)
    (hb : ∀ X ∈ l, -2 * (X.card : ℤ) + (if 2 ≤ X.card then 1 else 0) ≤ f X) :
    -2 * (S.card : ℤ) + (if l.length < S.card then 1 else 0) ≤ amount f l := by
  induction h with
  | nil => simp [amount]
  | @cons S B l hn hd h ih =>
    have hb' := hb B (by simp)
    specialize ih fun X hx => hb X (List.mem_cons_of_mem _ hx)
    have := h.count
    have := card_pos.mpr hn
    rw [card_union_of_disjoint hd,List.length_cons]
    change _ ≤ f B + amount f l
    split_ifs at * <;> omega

/-- All smaller partitions follow from a pointwise bound on complements. -/
theorem shorter (hK : K = 2*(T.card : ℤ)-1)
    (hf : ∀ X ⊆ T, X ≠ ∅ → X ≠ T →
      K - 2*X.card + (if 2 ≤ X.card then 1 else 0) ≤ f (T \ X))
    (h : Parts T l) (h2 : 2 ≤ l.length) (ht : l.length < T.card) : Checks T K f l := by
  have co : -K ≤ amount (dual T K f) l := by
    have hb : ∀ X ∈ l, -2 * (X.card : ℤ) + (if 2 ≤ X.card then 1 else 0) ≤ dual T K f X := by
      intro X hx
      obtain ⟨hn,hs,hc⟩ := h.block hx
      have hh := hf X hs hn.ne_empty (by rintro rfl; omega)
      unfold dual; omega
    have := co_lower h hb
    simp only [ht,↓reduceIte] at this
    omega
  refine ⟨?_,co⟩
  by_cases hh : 3 ≤ l.length
  · have hb : ∀ X ∈ l, 2 * (X.card : ℤ) ≤ f X := by
      intro X hx
      obtain ⟨hn,hs,hc⟩ := h.block hx
      have he := card_sdiff_of_subset hs
      have := card_pos.mpr hn
      have hi := hf (T \ X) sdiff_subset (by intro eq; rw [eq,card_empty] at he; omega)
        (by intro eq; rw [eq] at he; omega)
      rw [show T \ (T \ X) = X by fsets] at hi
      split_ifs at hi <;> omega
    have := amount_lower h hb; omega
  · match l with
    | [] => simp at h2
    | [_] => simp at h2
    | [A,B] =>
      cases h with
      | cons _ hd h =>
        cases h with
        | cons _ _ h =>
          cases h
          simp only [union_empty] at *
          simp only [amount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,dual,
            show (A ∪ B) \ A = B by fsets,show (A ∪ B) \ B = A by fsets] at co ⊢
          omega
    | _::_::_::_ => simp at hh
end PW

