module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Sublists

/-!
# Word-Representable Graphs and Permutation Representations

Foundational theory of word-representable simple graphs, $k$-uniform word representations,
permutation representations, the representation number $\mathcal{R}(G)$, and the permutation
representation number $\mathcal{R}^p(G)$ on arbitrary (finite or infinite) `SimpleGraph` carriers.

## Main declarations

- **Subword filtering and alternation**: `List.FilterAB`, `List.filterAB_iff_eq_filter`,
  `List.FilterAB.unique`, `List.AlternatesIn`, `List.alternatesIn_iff_filter`,
  `List.AlternatesIn.symm`, `List.alternatesIn_comm`, `List.AlternatesIn.map_of_injective`,
  `List.instDecidableAlternatesIn`.
- **Uniform and permutation words**: `List.IsKUniform`, `List.isKUniform_iff_count`,
  `List.IsPermWord`, `List.isPermWord_iff`, `List.IsPermWord.isKUniform_one`,
  `List.IsPermWord.perm_toList`, `List.IsPermWord.sublist_or_sublist_rev`,
  `List.IsPermWord.not_sublist_rev_of_sublist`, `List.alternatesIn_flatten_iff`,
  `List.alternatesIn_flatten_ofFn_iff`.
- **Graph word-representability and invariants**: `SimpleGraph.WordRepresents`,
  `SimpleGraph.IsKWordRepresentable`, `SimpleGraph.IsWordRepresentable`,
  `SimpleGraph.IsPermKRepresentable`, `SimpleGraph.IsPermRepresentable`,
  `SimpleGraph.repNumENat`, `SimpleGraph.repNum`, `SimpleGraph.permRepNumENat`,
  `SimpleGraph.permRepNum`.
- **Monotonicity, complete graphs, isomorphism invariance, and benchmarks**:
  `SimpleGraph.IsKWordRepresentable.mono`, `SimpleGraph.IsPermKRepresentable.mono`,
  `SimpleGraph.IsPermKRepresentable.isKWordRepresentable`,
  `SimpleGraph.IsPermRepresentable.isWordRepresentable`,
  `SimpleGraph.repNumENat_le_permRepNumENat`,
  `SimpleGraph.IsPermRepresentable.repNum_le_permRepNum`,
  `SimpleGraph.isPermKRepresentable_top_one`, `SimpleGraph.permRepNum_top`,
  `SimpleGraph.repNum_top`, `SimpleGraph.isPermKRepresentable_one_iff_eq_top`,
  `SimpleGraph.Iso.wordRepresents_iff`, `SimpleGraph.Iso.isKWordRepresentable_iff`,
  `SimpleGraph.Iso.isPermKRepresentable_iff`, `SimpleGraph.Iso.repNumENat_eq`,
  `SimpleGraph.Iso.permRepNumENat_eq`, `SimpleGraph.Iso.repNum_eq`,
  `SimpleGraph.Iso.permRepNum_eq`, `SimpleGraph.permRepNum_bot_fin_two`,
  `SimpleGraph.permRepNum_top_fin_three`.
-/

@[expose] public section

namespace List

/-! ### 1. Two-Letter Subword Filtering and Alternation -/

section AlternatesIn

variable {α : Type*}

/-- `List.FilterAB a b w u` holds when `u` is obtained from `w` by retaining precisely the
entries equal to `a` or `b` in their original relative order. -/
inductive FilterAB (a b : α) : List α → List α → Prop
  | nil : FilterAB a b [] []
  | cons_ab {x : α} {w u : List α} (hx : x = a ∨ x = b) (h : FilterAB a b w u) :
      FilterAB a b (x :: w) (x :: u)
  | cons_other {x : α} {w u : List α} (hx : x ≠ a ∧ x ≠ b) (h : FilterAB a b w u) :
      FilterAB a b (x :: w) u

@[simp]
theorem filterAB_nil_iff {a b : α} {u : List α} : FilterAB a b [] u ↔ u = [] :=
  ⟨by rintro ⟨⟩; rfl, by rintro rfl; exact .nil⟩

/-- Inversion lemma for `List.FilterAB` at a head element equal to `a` or `b`. -/
theorem filterAB_cons_of_mem {a b x : α} {w u : List α} (hx : x = a ∨ x = b) :
    FilterAB a b (x :: w) u ↔ ∃ u', u = x :: u' ∧ FilterAB a b w u' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨u', rfl, h⟩; exact .cons_ab hx h⟩
  cases h with
  | cons_ab _ h' => exact ⟨_, rfl, h'⟩
  | cons_other hx' _ => exact absurd hx (not_or.mpr hx')

@[simp]
theorem filterAB_cons_left {a b : α} {w u : List α} :
    FilterAB a b (a :: w) u ↔ ∃ u', u = a :: u' ∧ FilterAB a b w u' :=
  filterAB_cons_of_mem (Or.inl rfl)

@[simp]
theorem filterAB_cons_right {a b : α} {w u : List α} :
    FilterAB a b (b :: w) u ↔ ∃ u', u = b :: u' ∧ FilterAB a b w u' :=
  filterAB_cons_of_mem (Or.inr rfl)

/-- Inversion lemma for `List.FilterAB` at a head element distinct from both `a` and `b`. -/
theorem filterAB_cons_of_ne {a b x : α} {w u : List α} (ha : x ≠ a) (hb : x ≠ b) :
    FilterAB a b (x :: w) u ↔ FilterAB a b w u := by
  refine ⟨fun h ↦ ?_, .cons_other ⟨ha, hb⟩⟩
  cases h with
  | cons_ab hx _ => exact absurd hx (not_or.mpr ⟨ha, hb⟩)
  | cons_other _ h' => exact h'

/-- The filtered subword `u` satisfying `List.FilterAB a b w u` is uniquely determined by
`a`, `b`, and `w`. -/
theorem FilterAB.unique {a b : α} {w u₁ u₂ : List α}
    (h₁ : FilterAB a b w u₁) (h₂ : FilterAB a b w u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | nil =>
    cases h₂
    rfl
  | cons_ab hx _ ih =>
    cases h₂ with
    | cons_ab _ h₂ => rw [ih h₂]
    | cons_other hx' _ => exact absurd hx (not_or.mpr hx')
  | cons_other hx _ ih =>
    cases h₂ with
    | cons_ab hx' _ => exact absurd hx' (not_or.mpr hx)
    | cons_other _ h₂ => exact ih h₂

/-- Every word admits a filtered subword for any pair of letters `a` and `b`. -/
theorem FilterAB.exists (a b : α) (w : List α) : ∃ u, FilterAB a b w u := by
  classical
  induction w with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hx : x = a ∨ x = b
    · exact ⟨x :: u, .cons_ab hx hu⟩
    · exact ⟨u, .cons_other (not_or.mp hx) hu⟩

/-- When `α` has decidable equality, `List.FilterAB a b w u` is equivalent to `u` being the
filtered list `w.filter (fun x ↦ decide (x = a ∨ x = b))`. -/
theorem filterAB_iff_eq_filter [DecidableEq α] {a b : α} {w u : List α} :
    FilterAB a b w u ↔ u = w.filter (fun x ↦ decide (x = a ∨ x = b)) := by
  induction w generalizing u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : x = a ∨ x = b
    · simp only [hx, decide_true, ↓reduceIte, filterAB_cons_of_mem hx, ih]
      exact ⟨by rintro ⟨u', rfl, rfl⟩; rfl, by rintro rfl; exact ⟨_, rfl, rfl⟩⟩
    · obtain ⟨ha, hb⟩ := not_or.mp hx
      simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, filterAB_cons_of_ne ha hb, ih]

/-- Any filtered subword `u` of `w` is a sublist of `w`. -/
theorem FilterAB.sublist {a b : α} {w u : List α} (h : FilterAB a b w u) : u <+ w := by
  induction h with
  | nil => exact .slnil
  | cons_ab _ _ ih => exact ih.cons_cons _
  | cons_other _ _ ih => exact sublist_cons_of_sublist _ ih

/-- Membership characterization for `List.FilterAB`. -/
theorem FilterAB.mem_iff {a b x : α} {w u : List α} (h : FilterAB a b w u) :
    x ∈ u ↔ (x = a ∨ x = b) ∧ x ∈ w := by
  induction h with
  | nil => simp
  | @cons_ab y w' u' hy _ ih =>
    simp only [mem_cons, ih]
    grind
  | @cons_other y w' u' hy _ ih =>
    simp only [mem_cons, ih]
    grind

/-- `List.FilterAB` is compatible with list concatenation. -/
theorem FilterAB.append {a b : α} {w₁ u₁ w₂ u₂ : List α}
    (h₁ : FilterAB a b w₁ u₁) (h₂ : FilterAB a b w₂ u₂) :
    FilterAB a b (w₁ ++ w₂) (u₁ ++ u₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons_ab hx _ ih => exact .cons_ab hx ih
  | cons_other hx _ ih => exact .cons_other hx ih

/-- `List.FilterAB` is symmetric in `a` and `b`. -/
theorem FilterAB.symm {a b : α} {w u : List α} (h : FilterAB a b w u) :
    FilterAB b a w u := by
  induction h with
  | nil => exact .nil
  | cons_ab hx _ ih => exact .cons_ab hx.symm ih
  | cons_other hx _ ih => exact .cons_other ⟨hx.2, hx.1⟩ ih

/-- Injective maps preserve `List.FilterAB`. -/
theorem FilterAB.map_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    {a b : α} {w u : List α} (h : FilterAB a b w u) :
    FilterAB (f a) (f b) (w.map f) (u.map f) := by
  induction h with
  | nil => exact .nil
  | cons_ab hx _ ih =>
    exact .cons_ab (hx.elim (fun h ↦ Or.inl (congrArg f h)) (fun h ↦ Or.inr (congrArg f h))) ih
  | cons_other hx _ ih =>
    exact .cons_other ⟨fun h ↦ hx.1 (hf h), fun h ↦ hx.2 (hf h)⟩ ih

/-- `List.AlternatesIn a b w` holds when the subword of `w` formed by all occurrences of `a`
and `b` has length at least `2` and strictly alternates between `a` and `b`. -/
def AlternatesIn (a b : α) (w : List α) : Prop :=
  ∃ u : List α, List.FilterAB a b w u ∧ 2 ≤ u.length ∧ u.IsChain (· ≠ ·)

/-- Definitional expansion of `List.AlternatesIn`. -/
theorem alternatesIn_def (a b : α) (w : List α) :
    w.AlternatesIn a b = (∃ u : List α, List.FilterAB a b w u ∧ 2 ≤ u.length ∧ u.IsChain (· ≠ ·)) :=
  rfl

@[simp, grind =]
theorem alternatesIn_iff_filter [DecidableEq α] {a b : α} {w : List α} :
    w.AlternatesIn a b ↔
      2 ≤ (w.filter (fun x ↦ decide (x = a ∨ x = b))).length ∧
        (w.filter (fun x ↦ decide (x = a ∨ x = b))).IsChain (· ≠ ·) := by
  refine ⟨fun ⟨u, hu, hlen, hch⟩ ↦ ?_, fun ⟨hlen, hch⟩ ↦ ?_⟩
  · have heq := filterAB_iff_eq_filter.mp hu
    rw [← heq]
    exact ⟨hlen, hch⟩
  · exact ⟨_, filterAB_iff_eq_filter.mpr rfl, hlen, hch⟩

instance instDecidableAlternatesIn [DecidableEq α] (a b : α) (w : List α) :
    Decidable (w.AlternatesIn a b) :=
  decidable_of_iff _ alternatesIn_iff_filter.symm

@[simp]
theorem alternatesIn_nil (a b : α) : ¬ ([] : List α).AlternatesIn a b := by
  rintro ⟨u, hu, hlen, -⟩
  rw [filterAB_nil_iff.mp hu] at hlen
  simp at hlen

@[simp]
theorem alternatesIn_singleton (a b x : α) : ¬ [x].AlternatesIn a b := by
  rintro ⟨u, hu, hlen, -⟩
  have hsub := hu.sublist.length_le
  simp at hsub
  omega

@[simp]
theorem alternatesIn_self (a : α) (w : List α) : ¬ w.AlternatesIn a a := by
  rintro ⟨u, hu, hlen, hch⟩
  match u, hu, hlen, hch with
  | x :: y :: rest, hu, _, hch =>
    have hx : x = a := by
      have := (hu.mem_iff (x := x)).mp (by simp)
      tauto
    have hy : y = a := by
      have := (hu.mem_iff (x := y)).mp (by simp)
      tauto
    exact (List.isChain_cons_cons.mp hch).1 (hx.trans hy.symm)

/-- If `a` and `b` alternate in `w`, then `a ≠ b`. -/
theorem AlternatesIn.ne {a b : α} {w : List α} (h : w.AlternatesIn a b) : a ≠ b := by
  rintro rfl
  exact alternatesIn_self a w h

/-- If `a` and `b` alternate in `w`, then `a` occurs in `w`. -/
theorem AlternatesIn.mem_left {a b : α} {w : List α} (h : w.AlternatesIn a b) : a ∈ w := by
  obtain ⟨u, hu, hlen, hch⟩ := h
  match u, hu, hlen, hch with
  | x :: y :: rest, hu, _, hch =>
    have hxy : x ≠ y := (List.isChain_cons_cons.mp hch).1
    have hx := (hu.mem_iff (x := x)).mp (by simp)
    have hy := (hu.mem_iff (x := y)).mp (by simp)
    rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl
    · exact absurd rfl hxy
    · exact hx.2
    · exact hy.2
    · exact absurd rfl hxy

/-- Symmetry of `List.AlternatesIn` in its two letter arguments. -/
theorem AlternatesIn.symm {a b : α} {w : List α} (h : w.AlternatesIn a b) :
    w.AlternatesIn b a := by
  obtain ⟨u, hu, hlen, hch⟩ := h
  exact ⟨u, hu.symm, hlen, hch⟩

/-- Commutativity of `List.AlternatesIn` in its two letter arguments. -/
theorem alternatesIn_comm (a b : α) (w : List α) :
    w.AlternatesIn a b ↔ w.AlternatesIn b a :=
  ⟨AlternatesIn.symm, AlternatesIn.symm⟩

/-- If `a` and `b` alternate in `w`, then `b` occurs in `w`. -/
theorem AlternatesIn.mem_right {a b : α} {w : List α} (h : w.AlternatesIn a b) : b ∈ w :=
  h.symm.mem_left

/-- Injective maps preserve `List.AlternatesIn`. -/
theorem AlternatesIn.map_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    {a b : α} {w : List α} (h : w.AlternatesIn a b) :
    (w.map f).AlternatesIn (f a) (f b) := by
  obtain ⟨u, hu, hlen, hch⟩ := h
  refine ⟨u.map f, hu.map_of_injective hf, by simpa using hlen, ?_⟩
  exact List.isChain_map_of_isChain f (fun _ _ hxy hfx ↦ hxy (hf hfx)) hch

/-- Injective maps preserve and reflect `List.AlternatesIn`. -/
theorem alternatesIn_map_iff_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    (a b : α) (w : List α) :
    (w.map f).AlternatesIn (f a) (f b) ↔ w.AlternatesIn a b := by
  refine ⟨fun h ↦ ?_, AlternatesIn.map_of_injective hf⟩
  obtain ⟨u, hu⟩ := FilterAB.exists a b w
  obtain ⟨u', hu', hlen', hch'⟩ := h
  have heq : u' = u.map f := hu'.unique (hu.map_of_injective hf)
  subst heq
  refine ⟨u, hu, by simpa using hlen', ?_⟩
  exact List.isChain_of_isChain_map f (fun _ _ hxy h ↦ hxy (congrArg f h)) hch'

end AlternatesIn

/-! ### 2. `k`-Uniform Words and Permutation Words -/

section UniformAndPerm

variable {V : Type*}

/-- A word `w : List V` is **`k`-uniform** if every element `v : V` occurs at precisely `k`
positions in `w`, witnessed by an index embedding `Fin k ↪ Fin w.length`. -/
def IsKUniform (k : ℕ) (w : List V) : Prop :=
  ∀ v : V, ∃ f : Fin k ↪ Fin w.length, ∀ i : Fin w.length, w[i] = v ↔ i ∈ Set.range f

/-- Definitional expansion of `List.IsKUniform`. -/
theorem isKUniform_def (k : ℕ) (w : List V) :
    w.IsKUniform k =
      ∀ v : V, ∃ f : Fin k ↪ Fin w.length, ∀ i : Fin w.length, w[i] = v ↔ i ∈ Set.range f :=
  rfl

private lemma card_filter_getElem_eq_count [DecidableEq V] (w : List V) (v : V) :
    (Finset.univ.filter (fun i : Fin w.length ↦ w[i] = v)).card = w.count v := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    let emb : Fin xs.length ↪ Fin (xs.length + 1) :=
      ⟨Fin.succ, Fin.succ_injective xs.length⟩
    let S' : Finset (Fin xs.length) :=
      Finset.univ.filter (fun i : Fin xs.length ↦ xs[i] = v)
    change (Finset.univ.filter (fun i : Fin (xs.length + 1) ↦ (x :: xs)[i] = v)).card = _
    by_cases hxv : x = v
    · have hS : Finset.univ.filter (fun i : Fin (xs.length + 1) ↦ (x :: xs)[i] = v) =
          insert 0 (S'.map emb) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hxv]
        · intro j
          simp [S', emb]
      have hnot : (0 : Fin (xs.length + 1)) ∉ S'.map emb := by
        simp [emb]
      rw [hS, Finset.card_insert_of_notMem hnot, Finset.card_map, ih, List.count_cons]
      simp [hxv]
    · have hS : Finset.univ.filter (fun i : Fin (xs.length + 1) ↦ (x :: xs)[i] = v) =
          S'.map emb := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hxv, emb, Fin.succ_ne_zero]
        · intro j
          simp [S', emb]
      rw [hS, Finset.card_map, ih, List.count_cons]
      simp [hxv]

@[simp, grind =]
theorem isKUniform_iff_count [DecidableEq V] {k : ℕ} {w : List V} :
    w.IsKUniform k ↔ ∀ v : V, w.count v = k := by
  refine forall_congr' fun v ↦ ?_
  let S : Finset (Fin w.length) := Finset.univ.filter (fun i : Fin w.length ↦ w[i] = v)
  have hS : S.card = w.count v := card_filter_getElem_eq_count w v
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hcnt ↦ ?_⟩
  · have hmap : S = Finset.univ.map f := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hf i,
        Finset.mem_map, Set.mem_range]
    rw [← hS, hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hcard : Fintype.card S = k := (Fintype.card_coe S).trans (hS.trans hcnt)
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨⟨fun j ↦ (e j).1, fun j₁ j₂ h ↦ e.injective (Subtype.ext h)⟩, fun i ↦ ?_⟩
    simp only [Set.mem_range]
    refine ⟨fun hi ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact ⟨e.symm ⟨i, hiS⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)⟩
    · have hmem := (Finset.mem_filter.mp (e j).2).2
      exact hj ▸ hmem

/-- In a `k`-uniform word with `1 ≤ k`, every element of `V` appears at least once. -/
theorem IsKUniform.mem {k : ℕ} {w : List V} (hw : w.IsKUniform k) (hk : 1 ≤ k) (v : V) :
    v ∈ w := by
  obtain ⟨f, hf⟩ := hw v
  let j₀ : Fin k := ⟨0, by omega⟩
  have h := (hf (f j₀)).mpr ⟨j₀, rfl⟩
  exact h ▸ List.getElem_mem _

/-- Bijections on the alphabet preserve `List.IsKUniform`. -/
theorem IsKUniform.map_equiv {W : Type*} (e : V ≃ W) {k : ℕ} {w : List V}
    (hw : w.IsKUniform k) : (w.map e).IsKUniform k := by
  classical
  rw [isKUniform_iff_count] at hw ⊢
  intro y
  rw [← e.apply_symm_apply y, List.count_map_of_injective _ e e.injective]
  exact hw (e.symm y)

/-- A word `w : List V` is a **permutation word** over `V` if it has no duplicate letters and
contains every element of `V`. -/
def IsPermWord (w : List V) : Prop :=
  w.Nodup ∧ ∀ v : V, v ∈ w

/-- Definitional expansion of `List.IsPermWord`. -/
theorem isPermWord_def (w : List V) :
    w.IsPermWord = (w.Nodup ∧ ∀ v : V, v ∈ w) :=
  rfl

@[simp, grind =]
theorem isPermWord_iff {w : List V} :
    w.IsPermWord ↔ w.Nodup ∧ ∀ v : V, v ∈ w :=
  Iff.rfl

/-- Every permutation word is `1`-uniform. -/
theorem IsPermWord.isKUniform_one {w : List V} (hw : w.IsPermWord) : w.IsKUniform 1 := by
  intro v
  obtain ⟨i₀, hi₀, hget⟩ := List.mem_iff_getElem.mp (hw.2 v)
  let f : Fin 1 ↪ Fin w.length :=
    ⟨fun _ ↦ ⟨i₀, hi₀⟩, fun a b _ ↦ Subsingleton.elim a b⟩
  refine ⟨f, fun i ↦ ?_⟩
  refine ⟨fun hi ↦ ⟨0, Fin.ext (hw.1.getElem_inj_iff.mp (hi.trans hget.symm)).symm⟩, ?_⟩
  rintro ⟨j, rfl⟩
  exact hget

/-- A word is `1`-uniform if and only if it is a permutation word. -/
theorem isKUniform_one_iff_isPermWord {w : List V} : w.IsKUniform 1 ↔ w.IsPermWord := by
  refine ⟨fun hw ↦ ⟨?_, hw.mem le_rfl⟩, IsPermWord.isKUniform_one⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  obtain ⟨f, hf⟩ := hw w[i.1]
  obtain ⟨a, ha⟩ := (hf i).mp rfl
  obtain ⟨b, hb⟩ := (hf j).mp hij.symm
  rw [← ha, ← hb, Subsingleton.elim a b]

/-- Over a finite type, permutation words are precisely permutations of `Finset.univ.toList`. -/
theorem IsPermWord.perm_toList [Fintype V] {w : List V} :
    w.IsPermWord ↔ w.Perm (Finset.univ.toList) := by
  classical
  refine ⟨fun hw ↦ ?_, fun hp ↦ ?_⟩
  · have huniv : w.toFinset = Finset.univ := Finset.ext fun v ↦ by simp [hw.2 v]
    exact huniv ▸ (List.toFinset_toList hw.1).symm
  · refine ⟨hp.nodup_iff.mpr (Finset.nodup_toList _), fun v ↦ ?_⟩
    exact hp.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))

/-- Every permutation word over a finite type has length equal to `Fintype.card V`. -/
theorem IsPermWord.length_eq_card [Fintype V] {w : List V} (hw : w.IsPermWord) :
    w.length = Fintype.card V := by
  rw [(IsPermWord.perm_toList.mp hw).length_eq, Finset.length_toList, Finset.card_univ]

/-- The existence of a permutation word over `V` implies `Finite V`. -/
theorem IsPermWord.finite {w : List V} (hw : w.IsPermWord) : Finite V := by
  refine Finite.of_surjective (fun i : Fin w.length ↦ w[i]) fun v ↦ ?_
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (hw.2 v)
  exact ⟨⟨i, hi⟩, hget⟩

/-- Bijections on the alphabet preserve `List.IsPermWord`. -/
theorem IsPermWord.map_equiv {W : Type*} (e : V ≃ W) {w : List V} (hw : w.IsPermWord) :
    (w.map e).IsPermWord :=
  ⟨hw.1.map e.injective, fun y ↦ List.mem_map.mpr ⟨e.symm y, hw.2 _, e.apply_symm_apply y⟩⟩

private lemma sublist_or_sublist_rev_of_mem {w : List V} {a b : V}
    (ha : a ∈ w) (hb : b ∈ w) (hab : a ≠ b) :
    [a, b].Sublist w ∨ [b, a].Sublist w := by
  induction w with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left hab.symm
      exact Or.inl ((List.singleton_sublist.mpr hb').cons_cons x)
    · by_cases hxb : x = b
      · subst hxb
        have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left hab
        exact Or.inr ((List.singleton_sublist.mpr ha').cons_cons x)
      · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        exact (ih ha' hb').imp (List.sublist_cons_of_sublist x) (List.sublist_cons_of_sublist x)

/-- In any permutation word `w`, every pair of distinct elements `a ≠ b` appears as a subword
in either the order `[a, b]` or the reverse order `[b, a]`. -/
theorem IsPermWord.sublist_or_sublist_rev {w : List V} (hw : w.IsPermWord) {a b : V}
    (hab : a ≠ b) :
    [a, b].Sublist w ∨ [b, a].Sublist w :=
  sublist_or_sublist_rev_of_mem (hw.2 a) (hw.2 b) hab

/-- In a permutation word `w`, `[a, b]` and `[b, a]` cannot both occur as subwords. -/
theorem IsPermWord.not_sublist_rev_of_sublist {w : List V} (hw : w.IsPermWord) {a b : V}
    (h : [a, b].Sublist w) :
    ¬ [b, a].Sublist w := by
  intro hrev
  obtain ⟨hnodup, -⟩ := hw
  revert h hrev
  induction w with
  | nil =>
    intro h
    cases h
  | cons x xs ih =>
    intro h hrev
    rw [List.nodup_cons] at hnodup
    obtain ⟨hx, hxs⟩ := hnodup
    cases h with
    | cons _ h' =>
      cases hrev with
      | cons _ hrev' => exact ih hxs h' hrev'
      | cons_cons _ _ => exact hx (h'.subset (by simp))
    | cons_cons _ h' =>
      cases hrev with
      | cons _ hrev' => exact hx (hrev'.subset (by simp))
      | cons_cons _ hrev' => exact hx (hrev'.subset (by simp))

private lemma IsPermWord.filterAB_eq_of_sublist {w : List V} (hw : w.IsPermWord) {a b : V}
    (hab : a ≠ b) (hsub : [a, b].Sublist w) :
    FilterAB a b w [a, b] := by
  obtain ⟨u, hu⟩ := FilterAB.exists a b w
  have hunodup : u.Nodup := hw.1.sublist hu.sublist
  have hau : a ∈ u := (hu.mem_iff).mpr ⟨Or.inl rfl, hw.2 a⟩
  have hbu : b ∈ u := (hu.mem_iff).mpr ⟨Or.inr rfl, hw.2 b⟩
  match u, hu, hunodup, hau, hbu with
  | [], _, _, hau, _ => simp at hau
  | [x], _, _, hau, hbu =>
    simp only [List.mem_singleton] at hau hbu
    exact absurd (hau.trans hbu.symm) hab
  | [x, y], hu, hunodup, _, _ =>
    have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hunodup).1 (h ▸ List.mem_cons_self)
    have hx := (hu.mem_iff (x := x)).mp (by simp)
    have hy := (hu.mem_iff (x := y)).mp (by simp)
    rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl
    · exact absurd rfl hxy
    · exact hu
    · exact absurd hu.sublist (hw.not_sublist_rev_of_sublist hsub)
    · exact absurd rfl hxy
  | x :: y :: z :: rest, hu, hunodup, _, _ =>
    exfalso
    rw [List.nodup_cons, List.nodup_cons] at hunodup
    have hxy : x ≠ y := fun h ↦ hunodup.1 (h ▸ List.mem_cons_self)
    have hxz : x ≠ z := fun h ↦ hunodup.1 (h ▸ List.mem_cons_of_mem y List.mem_cons_self)
    have hyz : y ≠ z := fun h ↦ hunodup.2.1 (h ▸ List.mem_cons_self)
    have hx := ((hu.mem_iff (x := x)).mp (by simp)).1
    have hy := ((hu.mem_iff (x := y)).mp (by simp)).1
    have hz := ((hu.mem_iff (x := z)).mp (by simp)).1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      contradiction

/-- Any two distinct elements alternate in every permutation word. -/
theorem IsPermWord.alternatesIn {w : List V} (hw : w.IsPermWord) {a b : V} (hab : a ≠ b) :
    w.AlternatesIn a b := by
  rcases hw.sublist_or_sublist_rev hab with h | h
  · exact ⟨[a, b], hw.filterAB_eq_of_sublist hab h, le_rfl, List.isChain_pair.mpr hab⟩
  · exact AlternatesIn.symm
      ⟨[b, a], hw.filterAB_eq_of_sublist hab.symm h, le_rfl, List.isChain_pair.mpr hab.symm⟩

/-- Concatenating `k` permutation words produces a `k`-uniform word. -/
theorem isKUniform_flatten_of_isPermWord {L : List (List V)} (hL : ∀ w ∈ L, w.IsPermWord) :
    L.flatten.IsKUniform L.length := by
  classical
  rw [isKUniform_iff_count]
  intro v
  induction L with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatten_cons, List.count_append, List.length_cons]
    have hw : w.IsPermWord := hL w List.mem_cons_self
    have hws : ∀ w' ∈ ws, w'.IsPermWord := fun w' hw' ↦ hL w' (List.mem_cons_of_mem w hw')
    rw [List.count_eq_one_of_mem hw.1 (hw.2 v), ih hws, Nat.add_comm]

private lemma filterAB_flatten_replicate_pair {a b : V} (hab : a ≠ b) {L : List (List V)}
    (hws : ∀ w ∈ L, w.IsPermWord) (hsub : ∀ w ∈ L, [a, b].Sublist w) :
    FilterAB a b L.flatten (List.replicate L.length [a, b]).flatten := by
  induction L with
  | nil => exact .nil
  | cons w ws ih =>
    simp only [List.flatten_cons, List.length_cons, List.replicate_succ]
    have hw : w.IsPermWord := hws w List.mem_cons_self
    have hw_sub : [a, b].Sublist w := hsub w List.mem_cons_self
    exact (hw.filterAB_eq_of_sublist hab hw_sub).append
      (ih (fun w' hw' ↦ hws w' (List.mem_cons_of_mem w hw'))
        (fun w' hw' ↦ hsub w' (List.mem_cons_of_mem w hw')))

private lemma isChain_flatten_replicate_pair {a b : V} (hab : a ≠ b) (n : ℕ) :
    (List.replicate n [a, b]).flatten.IsChain (· ≠ ·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    cases n with
    | zero => simpa using List.isChain_pair.mpr hab
    | succ m =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr ⟨hab.symm, ih⟩⟩

private lemma exists_adjacent_disagree {α : Type*} (P : α → Prop) :
    ∀ L : List α, ¬ (∀ x ∈ L, P x) → ¬ (∀ x ∈ L, ¬ P x) →
      ∃ L₁ x y L₂, L = L₁ ++ x :: y :: L₂ ∧ (P x ↔ ¬ P y)
  | [], h1, _ => absurd (by simp) h1
  | [x], h1, h2 => by
    exfalso
    by_cases hp : P x
    · exact h1 fun y hy ↦ (List.mem_singleton.mp hy).symm ▸ hp
    · exact h2 fun y hy hpy ↦ hp (List.mem_singleton.mp hy ▸ hpy)
  | x :: y :: rest, h1, h2 => by
    by_cases hxy : P x ↔ ¬ P y
    · exact ⟨[], x, y, rest, rfl, hxy⟩
    · have heq : P x ↔ P y := by tauto
      have h1' : ¬ (∀ z ∈ y :: rest, P z) := by
        intro hall
        apply h1
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact heq.mpr (hall y List.mem_cons_self)
        · exact hall z hz'
      have h2' : ¬ (∀ z ∈ y :: rest, ¬ P z) := by
        intro hall
        apply h2
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact fun hx ↦ hall y List.mem_cons_self (heq.mp hx)
        · exact hall z hz'
      obtain ⟨L₁, a, b, L₂, heqL, hab⟩ := exists_adjacent_disagree P (y :: rest) h1' h2'
      exact ⟨x :: L₁, a, b, L₂, by rw [heqL, List.cons_append], hab⟩

/-- In the concatenation of a nonempty list `L` of permutation words, two distinct letters `a ≠ b`
alternate if and only if `[a, b]` is a subword of every block or `[b, a]` is a subword of every
block. -/
theorem alternatesIn_flatten_iff {L : List (List V)} (hL : L ≠ [])
    (hws : ∀ w ∈ L, w.IsPermWord) {a b : V} (hab : a ≠ b) :
    L.flatten.AlternatesIn a b ↔
      (∀ w ∈ L, [a, b].Sublist w) ∨ (∀ w ∈ L, [b, a].Sublist w) := by
  refine ⟨fun halt ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    obtain ⟨h1, h2⟩ := not_or.mp hnot
    push Not at h2
    have h2' : ¬ (∀ w ∈ L, ¬ [a, b].Sublist w) := by
      intro hall
      obtain ⟨w, hwL, hw_not⟩ := h2
      rcases (hws w hwL).sublist_or_sublist_rev hab with hsub | hrev
      · exact hall w hwL hsub
      · exact hw_not hrev
    obtain ⟨L₁, w₁, w₂, L₂, rfl, hdis⟩ :=
      exists_adjacent_disagree (fun w ↦ [a, b].Sublist w) L h1 h2'
    have hw₁ : w₁.IsPermWord := hws w₁ (by simp)
    have hw₂ : w₂.IsPermWord := hws w₂ (by simp)
    obtain ⟨u₁, hu₁⟩ := FilterAB.exists a b L₁.flatten
    obtain ⟨u₂, hu₂⟩ := FilterAB.exists a b L₂.flatten
    obtain ⟨u, hu, _, hch⟩ := halt
    by_cases hsub₁ : [a, b].Sublist w₁
    · have hnot₂ : ¬ [a, b].Sublist w₂ := hdis.mp hsub₁
      have hsub₂ : [b, a].Sublist w₂ :=
        (hw₂.sublist_or_sublist_rev hab).resolve_left hnot₂
      have hf₁ := hw₁.filterAB_eq_of_sublist hab hsub₁
      have hf₂ := (hw₂.filterAB_eq_of_sublist hab.symm hsub₂).symm
      have htot : FilterAB a b (L₁ ++ w₁ :: w₂ :: L₂).flatten
          ((u₁ ++ [a]) ++ b :: b :: (a :: u₂)) := by
        simpa [List.flatten_append, List.append_assoc] using
          hu₁.append (hf₁.append (hf₂.append hu₂))
      rw [hu.unique htot] at hch
      exact (List.isChain_append_cons_cons.mp hch).2.1 rfl
    · have hsub₁' : [b, a].Sublist w₁ :=
        (hw₁.sublist_or_sublist_rev hab).resolve_left hsub₁
      have hsub₂ : [a, b].Sublist w₂ := by
        by_contra hnot₂
        exact hsub₁ (hdis.mpr hnot₂)
      have hf₁ := (hw₁.filterAB_eq_of_sublist hab.symm hsub₁').symm
      have hf₂ := hw₂.filterAB_eq_of_sublist hab hsub₂
      have htot : FilterAB a b (L₁ ++ w₁ :: w₂ :: L₂).flatten
          ((u₁ ++ [b]) ++ a :: a :: (b :: u₂)) := by
        simpa [List.flatten_append, List.append_assoc] using
          hu₁.append (hf₁.append (hf₂.append hu₂))
      rw [hu.unique htot] at hch
      exact (List.isChain_append_cons_cons.mp hch).2.1 rfl
  · rcases h with hsub | hsub
    · refine ⟨(List.replicate L.length [a, b]).flatten,
        filterAB_flatten_replicate_pair hab hws hsub, ?_, isChain_flatten_replicate_pair hab _⟩
      cases L with
      | nil => exact absurd rfl hL
      | cons w ws => simp
    · refine AlternatesIn.symm
        ⟨(List.replicate L.length [b, a]).flatten,
          filterAB_flatten_replicate_pair hab.symm hws hsub, ?_,
          isChain_flatten_replicate_pair hab.symm _⟩
      cases L with
      | nil => exact absurd rfl hL
      | cons w ws => simp

/-- In the concatenation of `k ≥ 1` permutation words `ws : Fin k → List V`, two distinct letters
`a ≠ b` alternate if and only if `[a, b]` is a subword of every `ws i` or `[b, a]` is a subword
of every `ws i`. -/
theorem alternatesIn_flatten_ofFn_iff {k : ℕ} (hk : 1 ≤ k) {ws : Fin k → List V}
    (hws : ∀ i, (ws i).IsPermWord) {a b : V} (hab : a ≠ b) :
    (List.ofFn ws).flatten.AlternatesIn a b ↔
      (∀ i, [a, b].Sublist (ws i)) ∨ (∀ i, [b, a].Sublist (ws i)) := by
  have hne : List.ofFn ws ≠ [] := by
    rw [← List.length_pos_iff, List.length_ofFn]
    omega
  rw [alternatesIn_flatten_iff hne (List.forall_mem_ofFn_iff.mpr hws) hab]
  simp only [List.forall_mem_ofFn_iff]

end UniformAndPerm

end List

namespace SimpleGraph

/-! ### 3. Word-Representable Graphs and Representation Invariants -/

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- A word `w : List V` **represents** a simple graph `G` if every vertex of `V` appears in `w`
and two distinct vertices `a ≠ b` are adjacent in `G` if and only if they alternate in `w`. -/
def WordRepresents (w : List V) : Prop :=
  (∀ v : V, v ∈ w) ∧ ∀ a b : V, a ≠ b → (G.Adj a b ↔ w.AlternatesIn a b)

/-- Definitional expansion of `SimpleGraph.WordRepresents`. -/
theorem wordRepresents_def (w : List V) :
    G.WordRepresents w =
      ((∀ v : V, v ∈ w) ∧ ∀ a b : V, a ≠ b → (G.Adj a b ↔ w.AlternatesIn a b)) :=
  rfl

@[simp, grind =]
theorem wordRepresents_iff {w : List V} :
    G.WordRepresents w ↔
      (∀ v : V, v ∈ w) ∧ ∀ a b : V, a ≠ b → (G.Adj a b ↔ w.AlternatesIn a b) :=
  Iff.rfl

/-- Since neither `G.Adj a a` nor `w.AlternatesIn a a` ever holds, `G.WordRepresents w` is
equivalent to requiring `G.Adj a b ↔ w.AlternatesIn a b` for all pairs `(a, b)`. -/
theorem wordRepresents_iff_forall_adj {w : List V} :
    G.WordRepresents w ↔ (∀ v : V, v ∈ w) ∧ ∀ a b : V, G.Adj a b ↔ w.AlternatesIn a b := by
  refine and_congr_right fun _ ↦ ⟨fun h a b ↦ ?_, fun h a b _ ↦ h a b⟩
  by_cases hab : a = b
  · subst hab
    simp
  · exact h a b hab

/-- A simple graph `G` is **`k`-word-representable** if `1 ≤ k` and `G` is represented by some
`k`-uniform word over `V`. -/
def IsKWordRepresentable (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ w : List V, w.IsKUniform k ∧ G.WordRepresents w

/-- Definitional expansion of `SimpleGraph.IsKWordRepresentable`. -/
theorem isKWordRepresentable_def (k : ℕ) :
    G.IsKWordRepresentable k = (1 ≤ k ∧ ∃ w : List V, w.IsKUniform k ∧ G.WordRepresents w) :=
  rfl

@[simp, grind =]
theorem isKWordRepresentable_iff {k : ℕ} :
    G.IsKWordRepresentable k ↔ 1 ≤ k ∧ ∃ w : List V, w.IsKUniform k ∧ G.WordRepresents w :=
  Iff.rfl

/-- A simple graph `G` is **word-representable** if it is `k`-word-representable for some
`k : ℕ`. -/
def IsWordRepresentable : Prop :=
  ∃ k : ℕ, G.IsKWordRepresentable k

/-- Definitional expansion of `SimpleGraph.IsWordRepresentable`. -/
theorem isWordRepresentable_def :
    G.IsWordRepresentable = (∃ k : ℕ, G.IsKWordRepresentable k) :=
  rfl

@[simp, grind =]
theorem isWordRepresentable_iff :
    G.IsWordRepresentable ↔ ∃ k : ℕ, G.IsKWordRepresentable k :=
  Iff.rfl

/-- A simple graph `G` is **permutation `k`-representable** if `1 ≤ k` and `G` is represented by
the concatenation of `k` permutation words over `V`. -/
def IsPermKRepresentable (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ ws : Fin k → List V, (∀ i, (ws i).IsPermWord) ∧ G.WordRepresents (List.ofFn ws).flatten

/-- Definitional expansion of `SimpleGraph.IsPermKRepresentable`. -/
theorem isPermKRepresentable_def (k : ℕ) :
    G.IsPermKRepresentable k =
      (1 ≤ k ∧ ∃ ws : Fin k → List V,
        (∀ i, (ws i).IsPermWord) ∧ G.WordRepresents (List.ofFn ws).flatten) :=
  rfl

@[simp, grind =]
theorem isPermKRepresentable_iff {k : ℕ} :
    G.IsPermKRepresentable k ↔
      1 ≤ k ∧ ∃ ws : Fin k → List V,
        (∀ i, (ws i).IsPermWord) ∧ G.WordRepresents (List.ofFn ws).flatten :=
  Iff.rfl

/-- A simple graph `G` is **permutation-representable** if it is permutation `k`-representable
for some `k : ℕ`. -/
def IsPermRepresentable : Prop :=
  ∃ k : ℕ, G.IsPermKRepresentable k

/-- Definitional expansion of `SimpleGraph.IsPermRepresentable`. -/
theorem isPermRepresentable_def :
    G.IsPermRepresentable = (∃ k : ℕ, G.IsPermKRepresentable k) :=
  rfl

@[simp, grind =]
theorem isPermRepresentable_iff :
    G.IsPermRepresentable ↔ ∃ k : ℕ, G.IsPermKRepresentable k :=
  Iff.rfl

/-- The extended-natural **representation number** $\mathcal{R}(G) \in \mathbb{N}_\infty$: the
infimum of `k` such that `G` is `k`-word-representable (equal to `⊤` if `G` is not
word-representable). -/
noncomputable def repNumENat : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsKWordRepresentable k), (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.repNumENat`. -/
theorem repNumENat_def :
    G.repNumENat = ⨅ (k : ℕ) (_ : G.IsKWordRepresentable k), (k : ℕ∞) :=
  rfl

/-- The natural-valued **representation number** $\mathcal{R}(G) \in \mathbb{N}$, defined as
`G.repNumENat.toNat` (taking the default value `0` when `G` is not word-representable). -/
noncomputable def repNum : ℕ :=
  G.repNumENat.toNat

/-- Definitional expansion of `SimpleGraph.repNum`. -/
theorem repNum_def : G.repNum = G.repNumENat.toNat :=
  rfl

/-- The extended-natural **permutation representation number**
$\mathcal{R}^p(G) \in \mathbb{N}_\infty$: the infimum of `k` such that `G` is permutation
`k`-representable (equal to `⊤` if `G` is not permutation-representable). -/
noncomputable def permRepNumENat : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsPermKRepresentable k), (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.permRepNumENat`. -/
theorem permRepNumENat_def :
    G.permRepNumENat = ⨅ (k : ℕ) (_ : G.IsPermKRepresentable k), (k : ℕ∞) :=
  rfl

/-- The natural-valued **permutation representation number** $\mathcal{R}^p(G) \in \mathbb{N}$,
defined as `G.permRepNumENat.toNat` (taking the default value `0` when `G` is not
permutation-representable). -/
noncomputable def permRepNum : ℕ :=
  G.permRepNumENat.toNat

/-- Definitional expansion of `SimpleGraph.permRepNum`. -/
theorem permRepNum_def : G.permRepNum = G.permRepNumENat.toNat :=
  rfl

end Definitions

/-! ### 4. Monotonicity and Comparison Between Representations -/

section MonotonicityAndComparison

variable {V : Type*} {G : SimpleGraph V}

private lemma dedup_filter {α : Type*} [DecidableEq α] (p : α → Bool) (w : List α) :
    (w.filter p).dedup = w.dedup.filter p := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases hx : x ∈ xs
    · rw [List.dedup_cons_of_mem hx]
      split
      · rename_i hp
        rw [List.dedup_cons_of_mem (List.mem_filter.mpr ⟨hx, hp⟩), ih]
      · exact ih
    · rw [List.dedup_cons_of_notMem hx]
      split
      · rename_i hp
        rw [List.dedup_cons_of_notMem (fun h ↦ hx (List.mem_filter.mp h).1),
          List.filter_cons_of_pos hp, ih]
      · rename_i hp
        rw [List.filter_cons_of_neg hp, ih]

private lemma isChain_left_of_append {α : Type*} {R : α → α → Prop} {u v : List α}
    (h : (u ++ v).IsChain R) : u.IsChain R := by
  revert h
  induction u using List.twoStepInduction with
  | nil => intro _; exact .nil
  | singleton x => intro _; exact .singleton x
  | cons_cons x y rest _ ih2 =>
    intro h
    simp only [List.cons_append] at h
    exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h).1,
      ih2 y (List.isChain_cons_cons.mp h).2⟩

private lemma isChain_append_dedup_of_two_mem {α : Type*} [DecidableEq α] {a b : α}
    (u : List α) (hlen : 2 ≤ u.length) (hch : u.IsChain (· ≠ ·))
    (hab : ∀ x ∈ u, x = a ∨ x = b) :
    (u ++ u.dedup).IsChain (· ≠ ·) := by
  revert hlen hch hab
  induction u using List.twoStepInduction with
  | nil => intro hlen; simp at hlen
  | singleton _ => intro hlen; simp at hlen
  | cons_cons x y rest _ ih2 =>
    intro hlen hch hab
    obtain ⟨hxy, hy⟩ := List.isChain_cons_cons.mp hch
    have hxab : x = a ∨ x = b := hab x List.mem_cons_self
    have hyab : y = a ∨ y = b := hab y (List.mem_cons_of_mem x List.mem_cons_self)
    cases rest with
    | nil =>
      have hx_not : x ∉ [y] := by simpa using hxy
      rw [List.dedup_cons_of_notMem hx_not]
      exact List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr ⟨hxy.symm,
        List.isChain_pair.mpr hxy⟩⟩
    | cons z rest' =>
      obtain ⟨hyz, hz⟩ := List.isChain_cons_cons.mp hy
      have hzab : z = a ∨ z = b :=
        hab z (List.mem_cons_of_mem x (List.mem_cons_of_mem y List.mem_cons_self))
      have hzx : z = x := by
        rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl <;>
          rcases hzab with rfl | rfl <;> simp_all
      have hx_mem : x ∈ y :: z :: rest' :=
        List.mem_cons_of_mem y (hzx ▸ List.mem_cons_self)
      rw [List.dedup_cons_of_mem hx_mem]
      have hih := ih2 y (by simp) hy (fun w hw ↦ hab w (List.mem_cons_of_mem x hw))
      simp only [List.cons_append] at hih ⊢
      exact List.isChain_cons_cons.mpr ⟨hxy, hih⟩

private lemma two_le_length_of_mem_of_ne {α : Type*} {u : List α} {a b : α}
    (ha : a ∈ u) (hb : b ∈ u) (hab : a ≠ b) : 2 ≤ u.length := by
  cases u with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    | cons y ys => simp

private lemma IsKWordRepresentable.succ {k : ℕ} (h : G.IsKWordRepresentable k) :
    G.IsKWordRepresentable (k + 1) := by
  classical
  obtain ⟨hk, w, hw, hrep⟩ := h
  refine ⟨by omega, w ++ w.dedup, ?_, ?_⟩
  · rw [List.isKUniform_iff_count] at hw ⊢
    intro v
    have hmem : v ∈ w := List.count_pos_iff.mp (by rw [hw v]; omega)
    rw [List.count_append, hw v, List.count_eq_one_of_mem (List.nodup_dedup w)
      (List.mem_dedup.mpr hmem)]
  · refine ⟨fun v ↦ List.mem_append_left _ (hrep.1 v), fun a b hab ↦ ?_⟩
    rw [hrep.2 a b hab, List.alternatesIn_iff_filter, List.alternatesIn_iff_filter]
    set p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
    have hfilt : (w ++ w.dedup).filter p = w.filter p ++ (w.filter p).dedup := by
      rw [List.filter_append, dedup_filter]
    rw [hfilt]
    refine ⟨fun ⟨hlen, hch⟩ ↦ ⟨hlen.trans (by rw [List.length_append]; exact Nat.le_add_right _ _),
        isChain_append_dedup_of_two_mem (w.filter p) hlen hch
          (fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2)⟩,
      fun ⟨_, hch⟩ ↦ ⟨?_, isChain_left_of_append (u := w.filter p)
        (v := (w.filter p).dedup) hch⟩⟩
    refine two_le_length_of_mem_of_ne ?_ ?_ hab
    · exact List.mem_filter.mpr ⟨hrep.1 a, decide_eq_true (Or.inl rfl)⟩
    · exact List.mem_filter.mpr ⟨hrep.1 b, decide_eq_true (Or.inr rfl)⟩

/-- Every `k`-word-representable graph is `k'`-word-representable for all `k' ≥ k`. -/
theorem IsKWordRepresentable.mono {k k' : ℕ} (h : G.IsKWordRepresentable k) (hle : k ≤ k') :
    G.IsKWordRepresentable k' := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

private lemma IsPermKRepresentable.succ {k : ℕ} (h : G.IsPermKRepresentable k) :
    G.IsPermKRepresentable (k + 1) := by
  obtain ⟨hk, ws, hws, hrep⟩ := h
  let i₀ : Fin k := ⟨0, by omega⟩
  let ws' : Fin (k + 1) → List V := Fin.cons (ws i₀) ws
  have hws' : ∀ j, (ws' j).IsPermWord := Fin.cases (hws i₀) hws
  have hof : List.ofFn ws' = ws i₀ :: List.ofFn ws := List.ofFn_succ (f := ws')
  refine ⟨by omega, ws', hws', ?_⟩
  rw [hof]
  refine ⟨fun v ↦ by simp [(hws i₀).2 v], fun a b hab ↦ ?_⟩
  rw [hrep.2 a b hab]
  have hne₁ : ws i₀ :: List.ofFn ws ≠ [] := List.cons_ne_nil _ _
  have hne₂ : List.ofFn ws ≠ [] := by
    rw [← List.length_pos_iff, List.length_ofFn]
    omega
  rw [List.alternatesIn_flatten_iff hne₁ (List.forall_mem_cons.mpr
        ⟨hws i₀, List.forall_mem_ofFn_iff.mpr hws⟩) hab,
      List.alternatesIn_flatten_iff hne₂ (List.forall_mem_ofFn_iff.mpr hws) hab]
  simp only [List.forall_mem_cons, List.forall_mem_ofFn_iff]
  exact or_congr (and_iff_right_of_imp fun h ↦ h i₀).symm
    (and_iff_right_of_imp fun h ↦ h i₀).symm

/-- Every permutation `k`-representable graph is permutation `k'`-representable for all
`k' ≥ k`. -/
theorem IsPermKRepresentable.mono {k k' : ℕ} (h : G.IsPermKRepresentable k) (hle : k ≤ k') :
    G.IsPermKRepresentable k' := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Every permutation `k`-representable graph is `k`-word-representable. -/
theorem IsPermKRepresentable.isKWordRepresentable {k : ℕ} (h : G.IsPermKRepresentable k) :
    G.IsKWordRepresentable k := by
  obtain ⟨hk, ws, hws, hrep⟩ := h
  refine ⟨hk, (List.ofFn ws).flatten, ?_, hrep⟩
  simpa using List.isKUniform_flatten_of_isPermWord (List.forall_mem_ofFn_iff.mpr hws)

/-- Every permutation-representable graph is word-representable. -/
theorem IsPermRepresentable.isWordRepresentable (h : G.IsPermRepresentable) :
    G.IsWordRepresentable :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.isKWordRepresentable⟩

/-- The extended-natural representation number never exceeds the extended-natural permutation
representation number: $\mathcal{R}(G) \le \mathcal{R}^p(G)$. -/
theorem repNumENat_le_permRepNumENat (G : SimpleGraph V) :
    G.repNumENat ≤ G.permRepNumENat :=
  le_iInf₂ fun k hk ↦ iInf₂_le k hk.isKWordRepresentable

end MonotonicityAndComparison

/-! ### 5. APIs for Representation Numbers and Permutation Representation Numbers -/

section InvariantAPIs

variable {V : Type*} {G : SimpleGraph V}

/-- Any `k`-word-representation upper-bounds `G.repNumENat` by `k`. -/
theorem repNumENat_le {k : ℕ} (hk : G.IsKWordRepresentable k) : G.repNumENat ≤ k :=
  iInf₂_le k hk

/-- For any word-representable graph, `G.repNumENat ≠ ⊤`. -/
theorem IsWordRepresentable.repNumENat_ne_top (h : G.IsWordRepresentable) :
    G.repNumENat ≠ ⊤ := by
  obtain ⟨k, hk⟩ := h
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) (repNumENat_le hk)

/-- For any word-representable graph, `(G.repNum : ℕ∞) = G.repNumENat`. -/
theorem IsWordRepresentable.coe_repNum (h : G.IsWordRepresentable) :
    (G.repNum : ℕ∞) = G.repNumENat :=
  ENat.natCast_toNat h.repNumENat_ne_top

/-- Every word-representable graph admits a `G.repNum`-uniform word representation. -/
theorem IsWordRepresentable.exists_isKWordRepresentable_repNum (h : G.IsWordRepresentable) :
    G.IsKWordRepresentable G.repNum := by
  let S : Set ℕ := { k : ℕ | G.IsKWordRepresentable k }
  have hmem : sInf S ∈ S := Nat.sInf_mem h
  have heq : G.repNumENat = ((sInf S : ℕ) : ℕ∞) := le_antisymm
    (repNumENat_le hmem)
    (le_iInf₂ fun _ hk ↦ ENat.natCast_le_natCast.mpr (Nat.sInf_le hk))
  have hnat : G.repNum = sInf S := by
    rw [repNum_def, heq, ENat.toNat_natCast]
  rwa [hnat]

/-- Every word-representable graph has `1 ≤ G.repNum`. -/
theorem IsWordRepresentable.one_le_repNum (h : G.IsWordRepresentable) : 1 ≤ G.repNum :=
  h.exists_isKWordRepresentable_repNum.1

/-- For a word-representable graph, `G.repNum ≤ k` holds if and only if `G` is
`k`-word-representable. -/
theorem IsWordRepresentable.repNum_le_iff (h : G.IsWordRepresentable) {k : ℕ} :
    G.repNum ≤ k ↔ G.IsKWordRepresentable k := by
  refine ⟨fun hle ↦ h.exists_isKWordRepresentable_repNum.mono hle, fun hk ↦ ?_⟩
  rw [← ENat.natCast_le_natCast, h.coe_repNum]
  exact repNumENat_le hk

/-- Any permutation `k`-representation upper-bounds `G.permRepNumENat` by `k`. -/
theorem permRepNumENat_le {k : ℕ} (hk : G.IsPermKRepresentable k) : G.permRepNumENat ≤ k :=
  iInf₂_le k hk

/-- For any permutation-representable graph, `G.permRepNumENat ≠ ⊤`. -/
theorem IsPermRepresentable.permRepNumENat_ne_top (h : G.IsPermRepresentable) :
    G.permRepNumENat ≠ ⊤ := by
  obtain ⟨k, hk⟩ := h
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) (permRepNumENat_le hk)

/-- For any permutation-representable graph, `(G.permRepNum : ℕ∞) = G.permRepNumENat`. -/
theorem IsPermRepresentable.coe_permRepNum (h : G.IsPermRepresentable) :
    (G.permRepNum : ℕ∞) = G.permRepNumENat :=
  ENat.natCast_toNat h.permRepNumENat_ne_top

/-- Every permutation-representable graph admits a permutation `G.permRepNum`-representation. -/
theorem IsPermRepresentable.exists_isPermKRepresentable_permRepNum
    (h : G.IsPermRepresentable) :
    G.IsPermKRepresentable G.permRepNum := by
  let S : Set ℕ := { k : ℕ | G.IsPermKRepresentable k }
  have hmem : sInf S ∈ S := Nat.sInf_mem h
  have heq : G.permRepNumENat = ((sInf S : ℕ) : ℕ∞) := le_antisymm
    (permRepNumENat_le hmem)
    (le_iInf₂ fun _ hk ↦ ENat.natCast_le_natCast.mpr (Nat.sInf_le hk))
  have hnat : G.permRepNum = sInf S := by
    rw [permRepNum_def, heq, ENat.toNat_natCast]
  rwa [hnat]

/-- Every permutation-representable graph has `1 ≤ G.permRepNum`. -/
theorem IsPermRepresentable.one_le_permRepNum (h : G.IsPermRepresentable) :
    1 ≤ G.permRepNum :=
  h.exists_isPermKRepresentable_permRepNum.1

/-- For a permutation-representable graph, `G.permRepNum ≤ k` holds if and only if `G` is
permutation `k`-representable. -/
theorem IsPermRepresentable.permRepNum_le_iff (h : G.IsPermRepresentable) {k : ℕ} :
    G.permRepNum ≤ k ↔ G.IsPermKRepresentable k := by
  refine ⟨fun hle ↦ h.exists_isPermKRepresentable_permRepNum.mono hle, fun hk ↦ ?_⟩
  rw [← ENat.natCast_le_natCast, h.coe_permRepNum]
  exact permRepNumENat_le hk

/-- For any permutation-representable graph, $\mathcal{R}(G) \le \mathcal{R}^p(G)$. -/
theorem IsPermRepresentable.repNum_le_permRepNum (h : G.IsPermRepresentable) :
    G.repNum ≤ G.permRepNum := by
  rw [← ENat.natCast_le_natCast, h.isWordRepresentable.coe_repNum, h.coe_permRepNum]
  exact G.repNumENat_le_permRepNumENat

end InvariantAPIs

/-! ### 6. Complete Graphs, `1`-Representability, and Isomorphism Invariance -/

section CompleteAndIso

variable {V W : Type*}

/-- Every finite complete graph `⊤` is permutation `1`-representable. -/
theorem isPermKRepresentable_top_one [Finite V] :
    (⊤ : SimpleGraph V).IsPermKRepresentable 1 := by
  obtain ⟨w, hnodup, hmem⟩ := Finite.exists_univ_list V
  have hw : w.IsPermWord := ⟨hnodup, hmem⟩
  refine ⟨le_rfl, fun _ ↦ w, fun _ ↦ hw, ?_⟩
  have hflat : (List.ofFn (fun _ : Fin 1 ↦ w)).flatten = w := by simp
  rw [hflat]
  refine ⟨hmem, fun a b hab ↦ ?_⟩
  rw [top_adj]
  exact ⟨fun _ ↦ hw.alternatesIn hab, fun _ ↦ hab⟩

/-- Every finite complete graph `⊤` has permutation representation number `1`. -/
theorem permRepNum_top [Finite V] : (⊤ : SimpleGraph V).permRepNum = 1 := by
  have h1 : (⊤ : SimpleGraph V).IsPermKRepresentable 1 := isPermKRepresentable_top_one
  have hrep : (⊤ : SimpleGraph V).IsPermRepresentable := ⟨1, h1⟩
  exact le_antisymm (hrep.permRepNum_le_iff.mpr h1) hrep.one_le_permRepNum

/-- Every finite complete graph `⊤` has representation number `1`. -/
theorem repNum_top [Finite V] : (⊤ : SimpleGraph V).repNum = 1 := by
  have h1 : (⊤ : SimpleGraph V).IsKWordRepresentable 1 :=
    isPermKRepresentable_top_one.isKWordRepresentable
  have hrep : (⊤ : SimpleGraph V).IsWordRepresentable := ⟨1, h1⟩
  exact le_antisymm (hrep.repNum_le_iff.mpr h1) hrep.one_le_repNum

/-- A simple graph `G` is permutation `1`-representable if and only if its vertex type is finite
and `G = ⊤`. -/
theorem isPermKRepresentable_one_iff_finite_and_eq_top (G : SimpleGraph V) :
    G.IsPermKRepresentable 1 ↔ Finite V ∧ G = ⊤ := by
  refine ⟨fun ⟨_, ws, hws, hrep⟩ ↦ ?_, fun ⟨_, htop⟩ ↦ htop ▸ isPermKRepresentable_top_one⟩
  have hw : (ws 0).IsPermWord := hws 0
  have hflat : (List.ofFn ws).flatten = ws 0 := by simp [List.ofFn_succ]
  rw [hflat] at hrep
  refine ⟨hw.finite, SimpleGraph.ext <| funext₂ fun a b ↦ propext ?_⟩
  by_cases hab : a = b
  · subst hab
    simp
  · rw [top_adj]
    exact ⟨fun _ ↦ hab, fun _ ↦ (hrep.2 a b hab).mpr (hw.alternatesIn hab)⟩

/-- Over a finite vertex type, `G` is permutation `1`-representable if and only if `G = ⊤`. -/
theorem isPermKRepresentable_one_iff_eq_top [Finite V] (G : SimpleGraph V) :
    G.IsPermKRepresentable 1 ↔ G = ⊤ := by
  rw [isPermKRepresentable_one_iff_finite_and_eq_top]
  exact and_iff_right ‹Finite V›

/-- `1`-word-representability and permutation `1`-representability coincide for every graph. -/
theorem isKWordRepresentable_one_iff_isPermKRepresentable_one (G : SimpleGraph V) :
    G.IsKWordRepresentable 1 ↔ G.IsPermKRepresentable 1 := by
  refine ⟨fun ⟨_, w, hw, hrep⟩ ↦ ?_, IsPermKRepresentable.isKWordRepresentable⟩
  refine ⟨le_rfl, fun _ ↦ w, fun _ ↦ List.isKUniform_one_iff_isPermWord.mp hw, ?_⟩
  simpa using hrep

/-- Over a finite vertex type, `G` is `1`-word-representable if and only if `G = ⊤`. -/
theorem isKWordRepresentable_one_iff_eq_top [Finite V] (G : SimpleGraph V) :
    G.IsKWordRepresentable 1 ↔ G = ⊤ :=
  (isKWordRepresentable_one_iff_isPermKRepresentable_one G).trans
    (isPermKRepresentable_one_iff_eq_top G)

/-- Graph isomorphisms preserve word representations along `w.map e`. -/
theorem Iso.wordRepresents_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : List V) :
    H.WordRepresents (w.map e) ↔ G.WordRepresents w := by
  refine ⟨fun ⟨hmem, hadj⟩ ↦ ⟨fun v ↦ ?_, fun a b hab ↦ ?_⟩,
    fun ⟨hmem, hadj⟩ ↦ ⟨fun y ↦ ?_, fun a' b' hab' ↦ ?_⟩⟩
  · exact (List.mem_map_of_injective e.injective).mp (hmem (e v))
  · have h := hadj (e a) (e b) (e.injective.ne hab)
    rwa [e.map_adj_iff, List.alternatesIn_map_iff_of_injective e.injective] at h
  · exact List.mem_map.mpr ⟨e.symm y, hmem _, e.apply_symm_apply y⟩
  · have h := hadj (e.symm a') (e.symm b') (e.symm.injective.ne hab')
    rw [e.symm.map_adj_iff, ← List.alternatesIn_map_iff_of_injective e.injective] at h
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h

private lemma isKWordRepresentable_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : G.IsKWordRepresentable k) :
    H.IsKWordRepresentable k := by
  obtain ⟨hk, w, hw, hrep⟩ := h
  exact ⟨hk, w.map e, hw.map_equiv e.toEquiv, (e.wordRepresents_iff w).mpr hrep⟩

/-- Graph isomorphisms preserve `k`-word-representability. -/
theorem Iso.isKWordRepresentable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) :
    G.IsKWordRepresentable k ↔ H.IsKWordRepresentable k :=
  ⟨isKWordRepresentable_of_iso e, isKWordRepresentable_of_iso e.symm⟩

private lemma flatten_map_map {α β : Type*} (f : α → β) :
    ∀ L : List (List α), (L.map (List.map f)).flatten = L.flatten.map f
  | [] => rfl
  | w :: ws => by
    rw [List.map_cons, List.flatten_cons, flatten_map_map f ws, ← List.map_append]
    rfl

private lemma isPermKRepresentable_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : G.IsPermKRepresentable k) :
    H.IsPermKRepresentable k := by
  obtain ⟨hk, ws, hws, hrep⟩ := h
  refine ⟨hk, fun i ↦ (ws i).map e, fun i ↦ (hws i).map_equiv e.toEquiv, ?_⟩
  have hflat : (List.ofFn (fun i ↦ (ws i).map e)).flatten = (List.ofFn ws).flatten.map e := by
    rw [List.ofFn_comp' ws (List.map e), flatten_map_map]
  rw [hflat]
  exact (e.wordRepresents_iff _).mpr hrep

/-- Graph isomorphisms preserve permutation `k`-representability. -/
theorem Iso.isPermKRepresentable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) :
    G.IsPermKRepresentable k ↔ H.IsPermKRepresentable k :=
  ⟨isPermKRepresentable_of_iso e, isPermKRepresentable_of_iso e.symm⟩

/-- Graph isomorphisms preserve the extended-natural representation number `repNumENat`. -/
theorem Iso.repNumENat_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.repNumENat = H.repNumENat :=
  le_antisymm
    (le_iInf₂ fun k hk ↦ iInf₂_le k ((e.isKWordRepresentable_iff k).mpr hk))
    (le_iInf₂ fun k hk ↦ iInf₂_le k ((e.isKWordRepresentable_iff k).mp hk))

/-- Graph isomorphisms preserve the extended-natural permutation representation number
`permRepNumENat`. -/
theorem Iso.permRepNumENat_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.permRepNumENat = H.permRepNumENat :=
  le_antisymm
    (le_iInf₂ fun k hk ↦ iInf₂_le k ((e.isPermKRepresentable_iff k).mpr hk))
    (le_iInf₂ fun k hk ↦ iInf₂_le k ((e.isPermKRepresentable_iff k).mp hk))

/-- Graph isomorphisms preserve the representation number `repNum`. -/
theorem Iso.repNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.repNum = H.repNum := by
  simp only [repNum_def, e.repNumENat_eq]

/-- Graph isomorphisms preserve the permutation representation number `permRepNum`. -/
theorem Iso.permRepNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.permRepNum = H.permRepNum := by
  simp only [permRepNum_def, e.permRepNumENat_eq]

end CompleteAndIso

/-! ### 7. Concrete Benchmarks on Small Graphs -/

section Benchmarks

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- The edgeless graph on two vertices `⊥ : SimpleGraph (Fin 2)` is permutation `2`-representable,
witnessed by the concatenation `[0, 1] ++ [1, 0] = [0, 1, 1, 0]`. -/
theorem isPermKRepresentable_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsPermKRepresentable 2 := by
  let ws : Fin 2 → List (Fin 2)
    | ⟨0, _⟩ => [0, 1]
    | ⟨1, _⟩ => [1, 0]
  have hflat : (List.ofFn ws).flatten = [0, 1, 1, 0] := by
    simp [ws, List.ofFn_succ]
  refine ⟨by omega, ws, ?_, ?_⟩
  · refine forall_fin_two ?_ ?_
    · rw [List.isPermWord_iff]
      decide
    · rw [List.isPermWord_iff]
      decide
  · rw [hflat]
    refine ⟨forall_fin_two (by decide) (by decide), ?_⟩
    refine forall_fin_two (forall_fin_two (fun h ↦ absurd rfl h) (fun _ ↦ by decide))
      (forall_fin_two (fun _ ↦ by decide) (fun h ↦ absurd rfl h))

/-- The edgeless graph on two vertices has permutation representation number `2`. -/
theorem permRepNum_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).permRepNum = 2 := by
  have h2 : (⊥ : SimpleGraph (Fin 2)).IsPermKRepresentable 2 := isPermKRepresentable_bot_fin_two
  have hrep : (⊥ : SimpleGraph (Fin 2)).IsPermRepresentable := ⟨2, h2⟩
  have hne1 : (⊥ : SimpleGraph (Fin 2)).permRepNum ≠ 1 := by
    intro h1
    have htop := (isPermKRepresentable_one_iff_eq_top (⊥ : SimpleGraph (Fin 2))).mp
      (hrep.permRepNum_le_iff.mp h1.le)
    have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := by
      rw [htop, top_adj]
      decide
    exact hadj
  have hle : (⊥ : SimpleGraph (Fin 2)).permRepNum ≤ 2 := hrep.permRepNum_le_iff.mpr h2
  have hge : 1 ≤ (⊥ : SimpleGraph (Fin 2)).permRepNum := hrep.one_le_permRepNum
  omega

/-- The edgeless graph on two vertices has representation number `2`. -/
theorem repNum_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).repNum = 2 := by
  have h2 : (⊥ : SimpleGraph (Fin 2)).IsKWordRepresentable 2 :=
    isPermKRepresentable_bot_fin_two.isKWordRepresentable
  have hrep : (⊥ : SimpleGraph (Fin 2)).IsWordRepresentable := ⟨2, h2⟩
  have hne1 : (⊥ : SimpleGraph (Fin 2)).repNum ≠ 1 := by
    intro h1
    have htop := (isKWordRepresentable_one_iff_eq_top (⊥ : SimpleGraph (Fin 2))).mp
      (hrep.repNum_le_iff.mp h1.le)
    have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := by
      rw [htop, top_adj]
      decide
    exact hadj
  have hle : (⊥ : SimpleGraph (Fin 2)).repNum ≤ 2 := hrep.repNum_le_iff.mpr h2
  have hge : 1 ≤ (⊥ : SimpleGraph (Fin 2)).repNum := hrep.one_le_repNum
  omega

/-- The complete graph on three vertices has permutation representation number `1`. -/
theorem permRepNum_top_fin_three : (⊤ : SimpleGraph (Fin 3)).permRepNum = 1 :=
  permRepNum_top

/-- The complete graph on three vertices has representation number `1`. -/
theorem repNum_top_fin_three : (⊤ : SimpleGraph (Fin 3)).repNum = 1 :=
  repNum_top

end Benchmarks

end SimpleGraph
