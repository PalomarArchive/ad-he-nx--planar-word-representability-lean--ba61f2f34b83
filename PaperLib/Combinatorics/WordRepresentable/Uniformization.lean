module

public import PaperLib.Combinatorics.WordRepresentable.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Rotate

/-!
# Uniformization, Cyclic-Shift Invariance, and Hereditary Closure of Word Representations

This module extends `PaperLib.Combinatorics.WordRepresentable.Basic` with:

1. **Symmetry, filtering, and uniform cyclic-shift invariance** for `List.AlternatesIn` and
   `List.IsKUniform` (`List.alternatesIn_reverse_iff`, `List.alternatesIn_filter_iff`,
   `List.isKUniform_nil`, `List.isKUniform_reverse_iff`, `List.isKUniform_rotate_iff`,
   `List.isKUniform_append_comm`, `List.alternatesIn_append_comm_of_isKUniform`,
   `List.alternatesIn_rotate_iff_of_isKUniform`).
2. **Word-representability closure properties and finiteness**: reversal and cyclic-rotation
   invariance of `SimpleGraph.WordRepresents`, automatic finiteness of the vertex type
   (`SimpleGraph.WordRepresents.finite`, `SimpleGraph.IsKWordRepresentable.finite`,
   `SimpleGraph.IsWordRepresentable.finite`), hereditary closure under graph embeddings and induced
   subgraph containment (`SimpleGraph.IsKWordRepresentable.of_embedding`,
   `SimpleGraph.IsKWordRepresentable.of_embedding`, `SimpleGraph.IsWordRepresentable.of_embedding`,
   `SimpleGraph.IsWordRepresentable.of_isIndContained`),
   isomorphism invariance (`SimpleGraph.Iso.isWordRepresentable_iff`), and word-representability of
   `⊥` and `⊤` on finite vertex types.
3. **Kitaev–Pyatkin uniformization**: every simple graph admitting a `SimpleGraph.WordRepresents`
   witness admits a `k`-uniform word representation with `k ≥ 1`
   (`SimpleGraph.exists_isKUniform_wordRepresents`,
   `SimpleGraph.isWordRepresentable_iff_exists_wordRepresents`).

## Main declarations

- `List.alternatesIn_reverse_iff`, `List.alternatesIn_filter_iff`, `List.isKUniform_nil`,
  `List.isKUniform_reverse_iff`, `List.isKUniform_rotate_iff`, `List.isKUniform_append_comm`,
  `List.alternatesIn_append_comm_of_isKUniform`, `List.alternatesIn_rotate_iff_of_isKUniform`
- `SimpleGraph.wordRepresents_reverse_iff`, `SimpleGraph.wordRepresents_append_comm_of_isKUniform`,
  `SimpleGraph.wordRepresents_rotate_iff_of_isKUniform`, `SimpleGraph.WordRepresents.finite`,
  `SimpleGraph.IsKWordRepresentable.finite`, `SimpleGraph.IsWordRepresentable.finite`,
  `SimpleGraph.IsKWordRepresentable.of_embedding`, `SimpleGraph.IsWordRepresentable.of_embedding`,
  `SimpleGraph.IsWordRepresentable.of_isIndContained`, `SimpleGraph.Iso.isWordRepresentable_iff`,
  `SimpleGraph.isWordRepresentable_bot`, `SimpleGraph.isWordRepresentable_top`
- `SimpleGraph.exists_isKUniform_wordRepresents`,
  `SimpleGraph.isWordRepresentable_iff_exists_wordRepresents`
-/

public section

namespace List

section AlternatesAndUniform

variable {α : Type*}

private lemma isChain_reverse_ne_iff (u : List α) :
    u.reverse.IsChain (· ≠ ·) ↔ u.IsChain (· ≠ ·) := by
  rw [List.isChain_reverse]
  have hsymm : (fun x y : α ↦ y ≠ x) = (· ≠ ·) :=
    funext fun x ↦ funext fun y ↦ propext ne_comm
  rw [hsymm]

/-- Reversing a word preserves `List.AlternatesIn`. -/
@[simp]
theorem alternatesIn_reverse_iff (a b : α) (w : List α) :
    w.reverse.AlternatesIn a b ↔ w.AlternatesIn a b := by
  classical
  simp only [List.alternatesIn_iff_filter, List.filter_reverse, List.length_reverse,
    isChain_reverse_ne_iff]

/-- Filtering a word by a predicate `p` that holds on both `a` and `b` preserves
`List.AlternatesIn`. -/
theorem alternatesIn_filter_iff (w : List α) (p : α → Bool) {a b : α}
    (ha : p a = true) (hb : p b = true) :
    (w.filter p).AlternatesIn a b ↔ w.AlternatesIn a b := by
  classical
  have hfilt : ((w.filter p).filter fun x ↦ decide (x = a ∨ x = b)) =
      (w.filter fun x ↦ decide (x = a ∨ x = b)) := by
    rw [List.filter_filter]
    refine congrArg (fun q ↦ w.filter q) (funext fun x ↦ ?_)
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · by_cases hxb : x = b
      · subst hxb; simp [hb]
      · simp [hxa, hxb]
  simp only [List.alternatesIn_iff_filter, hfilt]

/-- The empty word is `0`-uniform. -/
@[simp]
theorem isKUniform_nil : ([] : List α).IsKUniform 0 := by
  classical
  simp [List.isKUniform_iff_count]

/-- Reversing a word preserves `List.IsKUniform`. -/
@[simp]
theorem isKUniform_reverse_iff (k : ℕ) (w : List α) :
    w.reverse.IsKUniform k ↔ w.IsKUniform k := by
  classical
  simp only [List.isKUniform_iff_count, List.count_reverse]

/-- Rotating a word preserves `List.IsKUniform`. -/
@[simp]
theorem isKUniform_rotate_iff (k n : ℕ) (w : List α) :
    (w.rotate n).IsKUniform k ↔ w.IsKUniform k := by
  classical
  simp only [List.isKUniform_iff_count, (List.rotate_perm w n).count_eq]

/-- Swapping the factors of a concatenation preserves `List.IsKUniform`. -/
theorem isKUniform_append_comm (u v : List α) (k : ℕ) :
    (u ++ v).IsKUniform k ↔ (v ++ u).IsKUniform k := by
  classical
  simp only [List.isKUniform_iff_count, List.perm_append_comm.count_eq]

private lemma two_mul_count_sub_of_isChain [DecidableEq α] {a b : α} (hab : a ≠ b)
    {c : List α} (hne : c ≠ []) (hmem : ∀ x ∈ c, x = a ∨ x = b) (hc : c.IsChain (· ≠ ·)) :
    2 * ((c.count a : ℤ) - (c.count b : ℤ)) =
      (if c.head hne = a then (1 : ℤ) else -1) + (if c.getLast hne = a then 1 else -1) := by
  induction c using List.twoStepInduction with
  | nil => exact absurd rfl hne
  | singleton x => rcases hmem x List.mem_cons_self with rfl | rfl <;> simp [hab, hab.symm]
  | cons_cons x y xs _ ih =>
    have hxy : x ≠ y := hc.rel
    have hx : x = a ∨ x = b := hmem x List.mem_cons_self
    have hy : y = a ∨ y = b := hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih' := ih y (List.cons_ne_nil y xs)
      (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)) hc.tail
    rw [List.head_cons] at ih'
    rw [List.head_cons, List.getLast_cons_cons]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · simp [hab, hab.symm] at ih' ⊢; omega
    · simp [hab, hab.symm] at ih' ⊢; omega
    · exact absurd rfl hxy

private lemma alternatesIn_append_comm_mp {u v : List α} {k : ℕ}
    (hk : (u ++ v).IsKUniform k) {a b : α} (h : (u ++ v).AlternatesIn a b) :
    (v ++ u).AlternatesIn a b := by
  classical
  have hab : a ≠ b := h.ne
  rw [List.alternatesIn_iff_filter] at h ⊢
  obtain ⟨hlen, hchain⟩ := h
  set p : α → Bool := fun x ↦ decide (x = a ∨ x = b)
  change 2 ≤ ((u ++ v).filter p).length at hlen
  change ((u ++ v).filter p).IsChain (· ≠ ·) at hchain
  change 2 ≤ ((v ++ u).filter p).length ∧ ((v ++ u).filter p).IsChain (· ≠ ·)
  refine ⟨?_, ?_⟩
  · have hlen_eq : ((v ++ u).filter p).length = ((u ++ v).filter p).length := by
      rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
        Nat.add_comm]
    omega
  · rw [List.filter_append] at hchain ⊢
    by_cases hu : u.filter p = []
    · simpa [hu] using hchain
    · by_cases hv : v.filter p = []
      · simpa [hv] using hchain
      · obtain ⟨hu_ch, hv_ch, huv_rel⟩ := List.isChain_append.1 hchain
        have huv : (u.filter p).getLast hu ≠ (v.filter p).head hv :=
          huv_rel _ (List.getLast?_eq_some_getLast hu) _ (List.head?_eq_some_head hv)
        have hu_mem : ∀ x ∈ u.filter p, x = a ∨ x = b := fun x hx ↦ by
          simpa [p] using (List.mem_filter.1 hx).2
        have hv_mem : ∀ x ∈ v.filter p, x = a ∨ x = b := fun x hx ↦ by
          simpa [p] using (List.mem_filter.1 hx).2
        have hcntZ : ((u.filter p).count a : ℤ) + ((v.filter p).count a : ℤ) =
            ((u.filter p).count b : ℤ) + ((v.filter p).count b : ℤ) := by
          have h1 : (u.filter p).count a + (v.filter p).count a = (u ++ v).count a := by
            rw [← List.count_append, ← List.filter_append, List.count_filter]
            simp [p]
          have h2 : (u.filter p).count b + (v.filter p).count b = (u ++ v).count b := by
            rw [← List.count_append, ← List.filter_append, List.count_filter]
            simp [p]
          have heq : (u ++ v).count a = (u ++ v).count b := by
            rw [List.isKUniform_iff_count.1 hk a, List.isKUniform_iff_count.1 hk b]
          exact_mod_cast h1.trans (heq.trans h2.symm)
        have hiu := two_mul_count_sub_of_isChain hab hu hu_mem hu_ch
        have hiv := two_mul_count_sub_of_isChain hab hv hv_mem hv_ch
        have hvu : (v.filter p).getLast hv ≠ (u.filter p).head hu := by
          rcases hu_mem _ (List.getLast_mem hu) with h1 | h1 <;>
            rcases hv_mem _ (List.head_mem hv) with h2 | h2 <;>
            rcases hv_mem _ (List.getLast_mem hv) with h3 | h3 <;>
            rcases hu_mem _ (List.head_mem hu) with h4 | h4 <;>
            simp only [h1, h2, h3, h4] at huv ⊢ <;>
            first
            | exact hab
            | exact hab.symm
            | (exfalso; rw [h1, h4] at hiu; rw [h2, h3] at hiv
               split_ifs at hiu hiv <;>
                 first | contradiction | exact absurd (Eq.symm ‹_›) hab | omega)
        exact hv_ch.append hu_ch fun x hx y hy ↦ by
          rw [List.getLast?_eq_some_getLast hv, Option.mem_some_iff] at hx
          rw [List.head?_eq_some_head hu, Option.mem_some_iff] at hy
          exact hx ▸ hy ▸ hvu

/-- Swapping the two factors of a `k`-uniform concatenation preserves `List.AlternatesIn`. -/
theorem alternatesIn_append_comm_of_isKUniform {u v : List α} {k : ℕ}
    (hk : (u ++ v).IsKUniform k) (a b : α) :
    (v ++ u).AlternatesIn a b ↔ (u ++ v).AlternatesIn a b :=
  ⟨alternatesIn_append_comm_mp ((isKUniform_append_comm u v k).1 hk),
    alternatesIn_append_comm_mp hk⟩

/-- Cyclic rotation preserves `List.AlternatesIn` in a `k`-uniform word. -/
theorem alternatesIn_rotate_iff_of_isKUniform {w : List α} {k : ℕ}
    (hk : w.IsKUniform k) (n : ℕ) (a b : α) :
    (w.rotate n).AlternatesIn a b ↔ w.AlternatesIn a b := by
  have hcomm := alternatesIn_append_comm_of_isKUniform (u := w.take (n % w.length))
    (v := w.drop (n % w.length)) (by rw [List.take_append_drop]; exact hk) a b
  rw [List.take_append_drop] at hcomm
  rw [List.rotate_eq_drop_append_take_mod]
  exact hcomm

end AlternatesAndUniform

end List

namespace SimpleGraph

section HereditaryAndBenchmarks

variable {V W : Type*}

/-- Reversing a word preserves graph representation. -/
theorem wordRepresents_reverse_iff (G : SimpleGraph V) (w : List V) :
    G.WordRepresents w.reverse ↔ G.WordRepresents w := by
  simp only [SimpleGraph.wordRepresents_iff, List.mem_reverse, List.alternatesIn_reverse_iff]

/-- Word-representability is witnessed equivalently by reversing any representing word. -/
theorem WordRepresents.reverse {G : SimpleGraph V} {w : List V} (h : G.WordRepresents w) :
    G.WordRepresents w.reverse :=
  (wordRepresents_reverse_iff G w).2 h

/-- Swapping the factors of a `k`-uniform concatenation preserves graph representation. -/
theorem wordRepresents_append_comm_of_isKUniform (G : SimpleGraph V) {u v : List V} {k : ℕ}
    (hk : (u ++ v).IsKUniform k) :
    G.WordRepresents (v ++ u) ↔ G.WordRepresents (u ++ v) := by
  simp only [SimpleGraph.wordRepresents_iff, List.perm_append_comm.mem_iff,
    List.alternatesIn_append_comm_of_isKUniform hk]

/-- Cyclic rotation preserves graph representation for `k`-uniform words. -/
theorem wordRepresents_rotate_iff_of_isKUniform (G : SimpleGraph V) {w : List V} {k : ℕ}
    (hk : w.IsKUniform k) (n : ℕ) :
    G.WordRepresents (w.rotate n) ↔ G.WordRepresents w := by
  simp only [SimpleGraph.wordRepresents_iff, (List.rotate_perm w n).mem_iff,
    List.alternatesIn_rotate_iff_of_isKUniform hk]

/-- A graph admitting a representing word has a finite vertex type. -/
theorem WordRepresents.finite {G : SimpleGraph V} {w : List V} (h : G.WordRepresents w) :
    Finite V := by
  refine Finite.of_surjective (fun i : Fin w.length ↦ w[i]) fun v ↦ ?_
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (h.1 v)
  exact ⟨⟨i, hi⟩, hget⟩

/-- Every `k`-word-representable graph has a finite vertex type. -/
theorem IsKWordRepresentable.finite {G : SimpleGraph V} {k : ℕ}
    (h : G.IsKWordRepresentable k) : Finite V :=
  let ⟨_, _, _, hw⟩ := h
  hw.finite

/-- Every word-representable graph has a finite vertex type. -/
theorem IsWordRepresentable.finite {G : SimpleGraph V} (h : G.IsWordRepresentable) :
    Finite V :=
  let ⟨_, hk⟩ := h
  hk.finite

private lemma pmap_choose_map_eq {f : W ↪ V} :
    ∀ (l : List V) (hl : ∀ x ∈ l, x ∈ Set.range f),
      (l.pmap (fun x (hx : x ∈ Set.range f) ↦ hx.choose) hl).map f = l
  | [], _ => rfl
  | x :: xs, hl => by
    rw [List.pmap_cons, List.map_cons, (hl x List.mem_cons_self).choose_spec,
      pmap_choose_map_eq xs fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)]

private noncomputable def pullbackWord {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (w : List V) : List W := by
  classical
  let w₀ : List V := w.filter fun x ↦ decide (x ∈ Set.range f)
  exact List.pmap (P := fun x ↦ x ∈ Set.range f)
    (fun _ hx ↦ hx.choose) w₀ (fun _ hx ↦ of_decide_eq_true (List.mem_filter.1 hx).2)

private lemma pullbackWord_map {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (w : List V) :
    (pullbackWord f w).map f =
      @List.filter V (fun x ↦ @decide (x ∈ Set.range f) (Classical.propDecidable _)) w := by
  dsimp only [pullbackWord]
  exact pmap_choose_map_eq _ _

private lemma wordRepresents_pullbackWord {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {w : List V} (hw : G.WordRepresents w) :
    H.WordRepresents (pullbackWord f w) := by
  classical
  let p : V → Bool := fun x ↦ decide (x ∈ Set.range f)
  have hp_eq : (pullbackWord f w).map f = w.filter p := by
    convert pullbackWord_map f w
  have hp_mem : ∀ y : W, p (f y) = true := fun y ↦ decide_eq_true ⟨y, rfl⟩
  refine ⟨fun y ↦ ?_, fun a b hab ↦ ?_⟩
  · have hfy : f y ∈ (pullbackWord f w).map f := by
      rw [hp_eq]
      exact List.mem_filter.2 ⟨hw.1 (f y), hp_mem y⟩
    exact (List.mem_map_of_injective f.injective).1 hfy
  · rw [← f.map_rel_iff, hw.2 (f a) (f b) (f.injective.ne hab),
      ← List.alternatesIn_filter_iff w p (hp_mem a) (hp_mem b), ← hp_eq,
      List.alternatesIn_map_iff_of_injective f.injective]

/-- `k`-word-representability is hereditary under graph embeddings on arbitrary vertex types. -/
theorem IsKWordRepresentable.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {k : ℕ} (hG : G.IsKWordRepresentable k) : H.IsKWordRepresentable k := by
  classical
  obtain ⟨hk, w, hunif, hrep⟩ := hG
  refine ⟨hk, pullbackWord f w, ?_, wordRepresents_pullbackWord f hrep⟩
  let p : V → Bool := fun x ↦ decide (x ∈ Set.range f)
  have hp_eq : (pullbackWord f w).map f = w.filter p := by
    convert pullbackWord_map f w
  rw [List.isKUniform_iff_count] at hunif ⊢
  intro y
  have h1 : (pullbackWord f w).count y = ((pullbackWord f w).map f).count (f y) :=
    (List.count_map_of_injective (pullbackWord f w) f f.injective y).symm
  have h2 : (w.filter p).count (f y) = w.count (f y) :=
    List.count_filter (by simp [p])
  rw [h1, hp_eq, h2, hunif (f y)]

/-- Word-representability is hereditary under graph embeddings on arbitrary vertex types. -/
theorem IsWordRepresentable.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (hG : G.IsWordRepresentable) : H.IsWordRepresentable :=
  let ⟨k, hk⟩ := hG
  ⟨k, hk.of_embedding f⟩

/-- Word-representability is hereditary under induced subgraph containment. -/
theorem IsWordRepresentable.of_isIndContained {G : SimpleGraph V} {H : SimpleGraph W}
    (hHG : H ⊴ G) (hG : G.IsWordRepresentable) : H.IsWordRepresentable :=
  let ⟨f⟩ := hHG
  hG.of_embedding f

/-- Graph isomorphism preserves word-representability. -/
theorem Iso.isWordRepresentable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsWordRepresentable ↔ H.IsWordRepresentable :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

private lemma filter_pair_of_nodup_sublist {α : Type*} [DecidableEq α] {u : List α}
    (hnodup : u.Nodup) {x y : α} (hxy : x ≠ y)
    (hsub : [x, y].Sublist u) :
    (u.filter fun z ↦ decide (z = x ∨ z = y)) = [x, y] := by
  let p : α → Bool := fun z ↦ decide (z = x ∨ z = y)
  have hsub_f : [x, y].Sublist (u.filter p) := by
    have hp_sub : [x, y].filter p = [x, y] := by simp [p]
    rw [← hp_sub]
    exact hsub.filter p
  have hnodup_f : (u.filter p).Nodup := hnodup.filter p
  have hmem_f : ∀ z ∈ u.filter p, z = x ∨ z = y := fun z hz ↦
    of_decide_eq_true (List.mem_filter.1 hz).2
  have hlen_le : (u.filter p).length ≤ 2 := by
    have hfin : (u.filter p).toFinset ⊆ ({x, y} : Finset α) := fun z hz ↦ by
      rw [List.mem_toFinset] at hz
      rcases hmem_f z hz with rfl | rfl <;> simp
    have hcard := Finset.card_le_card hfin
    rw [List.toFinset_card_of_nodup hnodup_f,
      Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton] at hcard
    exact hcard
  exact (hsub_f.eq_of_length_le hlen_le).symm

/-- Every edgeless simple graph on a finite vertex type is word-representable. -/
theorem isWordRepresentable_bot [Finite V] : (⊥ : SimpleGraph V).IsWordRepresentable := by
  classical
  rcases isEmpty_or_nonempty V with hempty | _
  · refine ⟨1, le_rfl, [], ?_, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩
    rw [List.isKUniform_iff_count]
    intro a
    exact isEmptyElim a
  · obtain ⟨u, hu_nodup, hu_mem⟩ := Finite.exists_univ_list V
    have hperm : u.IsPermWord := List.isPermWord_iff.2 ⟨hu_nodup, hu_mem⟩
    refine ⟨2, by omega, u ++ u.reverse, ?_, fun v ↦ List.mem_append_left _ (hu_mem v), ?_⟩
    · rw [List.isKUniform_iff_count]
      intro v
      rw [List.count_append, List.count_reverse, List.count_eq_one_of_mem hu_nodup (hu_mem v)]
    · intro a b hab
      simp only [bot_adj, false_iff]
      rintro ⟨u', hu', hlen, hch⟩
      let p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
      have hfilt : u' = (u ++ u.reverse).filter p := List.filterAB_iff_eq_filter.1 hu'
      rcases hperm.sublist_or_sublist_rev hab with hsub | hsub
      · have hf : u.filter p = [a, b] := filter_pair_of_nodup_sublist hu_nodup hab hsub
        have hch' : [b, b].IsChain (· ≠ ·) := by
          rw [hfilt, List.filter_append, List.filter_reverse, hf, List.reverse_cons,
            List.reverse_singleton, List.cons_append, List.singleton_append] at hch
          exact hch.infix ⟨[a], [a], rfl⟩
        exact hch'.rel rfl
      · have hf : u.filter p = [b, a] := by
          have hp_symm : p = fun x ↦ decide (x = b ∨ x = a) :=
            funext fun x ↦ decide_eq_decide.2 or_comm
          rw [hp_symm]
          exact filter_pair_of_nodup_sublist hu_nodup hab.symm hsub
        have hch' : [a, a].IsChain (· ≠ ·) := by
          rw [hfilt, List.filter_append, List.filter_reverse, hf, List.reverse_cons,
            List.reverse_singleton, List.cons_append, List.singleton_append] at hch
          exact hch.infix ⟨[b], [b], rfl⟩
        exact hch'.rel rfl

/-- Every finite complete graph is word-representable (`1`-word-representable). -/
theorem isWordRepresentable_top [Finite V] : (⊤ : SimpleGraph V).IsWordRepresentable :=
  ⟨1, isPermKRepresentable_top_one.isKWordRepresentable⟩

end HereditaryAndBenchmarks

section KitaevPyatkin

private lemma two_mul_count_sub_of_isChain_pair {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) {c : List α} (hne : c ≠ []) (hmem : ∀ x ∈ c, x = a ∨ x = b)
    (hc : c.IsChain (· ≠ ·)) :
    2 * ((c.count a : ℤ) - (c.count b : ℤ)) =
      (if c.head hne = a then (1 : ℤ) else -1) + (if c.getLast hne = a then 1 else -1) := by
  induction c using List.twoStepInduction with
  | nil => exact absurd rfl hne
  | singleton x => rcases hmem x List.mem_cons_self with rfl | rfl <;> simp [hab, hab.symm]
  | cons_cons x y xs _ ih =>
    have hxy : x ≠ y := hc.rel
    have hx : x = a ∨ x = b := hmem x List.mem_cons_self
    have hy : y = a ∨ y = b := hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih' := ih y (List.cons_ne_nil y xs)
      (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)) hc.tail
    rw [List.head_cons] at ih'
    rw [List.head_cons, List.getLast_cons_cons]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · simp [hab, hab.symm] at ih' ⊢; omega
    · simp [hab, hab.symm] at ih' ⊢; omega
    · exact absurd rfl hxy

private lemma head?_filter_pair {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) :
    (l.filter fun x ↦ decide (x = a ∨ x = b)).head? =
      some (if l.idxOf a < l.idxOf b then a else b) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases eq_or_ne x a with rfl | hxa
    · have hpos : 0 < (x :: xs).idxOf b := by
        rw [List.idxOf_cons]
        split_ifs with h
        · exact absurd (beq_iff_eq.1 h) hab
        · exact Nat.succ_pos _
      simp [List.idxOf_cons_self, hpos]
    · rcases eq_or_ne x b with rfl | hxb
      · simp [List.idxOf_cons_self]
      · have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left hxa.symm
        have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left hxb.symm
        rw [List.filter_cons_of_neg (by simp [hxa, hxb]), ih ha' hb',
          List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb]
        simp

private lemma alternatesIn_append_singleton_of_max {V : Type*} [DecidableEq V]
    {w' : List V} {m : ℕ} (hpos : ∀ v : V, 1 ≤ w'.count v)
    {v₀ b : V} (hbv₀ : v₀ ≠ b) (hv₀_lt : w'.count v₀ < m)
    (hv₀_max : ∀ v : V, w'.count v < m → w'.reverse.idxOf v ≤ w'.reverse.idxOf v₀) :
    (w' ++ [v₀]).AlternatesIn v₀ b ↔ w'.AlternatesIn v₀ b := by
  have hv₀_w : v₀ ∈ w' := List.count_pos_iff.1 (hpos v₀)
  have hb_w : b ∈ w' := List.count_pos_iff.1 (hpos b)
  let p : V → Bool := fun x ↦ decide (x = v₀ ∨ x = b)
  have hfilt_v₀ : [v₀].filter p = [v₀] := List.filter_cons_of_pos (by simp [p])
  rw [List.alternatesIn_iff_filter, List.alternatesIn_iff_filter, List.filter_append, hfilt_v₀]
  have hlen_w : 2 ≤ (w'.filter p).length := by
    have ha_f : v₀ ∈ w'.filter p := List.mem_filter.2 ⟨hv₀_w, by simp [p]⟩
    have hb_f : b ∈ w'.filter p := List.mem_filter.2 ⟨hb_w, by simp [p]⟩
    rcases hf : w'.filter p with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · rw [hf] at ha_f; simp at ha_f
    · rw [hf] at ha_f hb_f
      simp only [List.mem_singleton] at ha_f hb_f
      exact absurd (ha_f.trans hb_f.symm) hbv₀
    · simp
  refine ⟨fun ⟨_, hch⟩ ↦ ⟨hlen_w, hch.left_of_append⟩, fun ⟨hlen, hch⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [List.length_append]
    omega
  · by_cases hblt : w'.count b < m
    · have hle_idx := hv₀_max b hblt
      have hne_idx : w'.reverse.idxOf b ≠ w'.reverse.idxOf v₀ :=
        (List.idxOf_inj (List.mem_reverse.2 hb_w)).ne.2 hbv₀.symm
      have hnot_lt : ¬ (w'.reverse.idxOf v₀ < w'.reverse.idxOf b) := by omega
      have hrev : (w'.filter p).reverse = w'.reverse.filter p := by rw [List.filter_reverse]
      have hlast : (w'.filter p).getLast? = some b := by
        rw [← List.head?_reverse, hrev,
          head?_filter_pair hbv₀ (List.mem_reverse.2 hv₀_w) (List.mem_reverse.2 hb_w),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt)]
      exact hch.append (List.isChain_singleton v₀) fun x hx y hy ↦ by
        rw [hlast, Option.mem_some_iff] at hx
        rw [List.head?_cons, Option.mem_some_iff] at hy
        exact hx ▸ hy ▸ hbv₀.symm
    · have hb_ge : m ≤ w'.count b := Nat.not_lt.1 hblt
      have hcnt : (w'.filter p).count v₀ < (w'.filter p).count b := by
        rw [List.count_filter, List.count_filter]
        · omega
        · simp [p]
        · simp [p]
      have hne : w'.filter p ≠ [] := by
        rintro hnil
        rw [hnil] at hcnt
        simp at hcnt
      have hw_mem : ∀ x ∈ w'.filter p, x = v₀ ∨ x = b := fun x hx ↦ by
        simpa [p] using (List.mem_filter.1 hx).2
      have htwo := two_mul_count_sub_of_isChain_pair hbv₀ hne hw_mem hch
      have hlast_ne : (w'.filter p).getLast hne ≠ v₀ := by
        rcases hw_mem _ (List.getLast_mem hne) with h1 | h1 <;>
          rcases hw_mem _ (List.head_mem hne) with h2 | h2
        · simp [h1, h2] at htwo; omega
        · simp [h1, h2, hbv₀.symm] at htwo; omega
        · rw [h1]; exact hbv₀.symm
        · rw [h1]; exact hbv₀.symm
      exact hch.append (List.isChain_singleton v₀) fun x hx y hy ↦ by
        rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hx
        rw [List.head?_cons, Option.mem_some_iff] at hy
        exact hx ▸ hy ▸ hlast_ne

private lemma wordRepresents_append_singleton_of_max_rev_idxOf {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w' : List V} {m : ℕ} (hrep : G.WordRepresents w')
    (hpos : ∀ v : V, 1 ≤ w'.count v)
    {v₀ : V} (hv₀_lt : w'.count v₀ < m)
    (hv₀_max : ∀ v : V, w'.count v < m → w'.reverse.idxOf v ≤ w'.reverse.idxOf v₀) :
    G.WordRepresents (w' ++ [v₀]) := by
  refine ⟨fun v ↦ List.mem_append_left _ (hrep.1 v), fun a b hab ↦ ?_⟩
  by_cases hav : a = v₀
  · subst hav
    rw [hrep.2 a b hab]
    exact (alternatesIn_append_singleton_of_max hpos hab hv₀_lt hv₀_max).symm
  · by_cases hbv : b = v₀
    · subst hbv
      rw [hrep.2 a b hab, List.alternatesIn_comm a b (w' ++ [b]), List.alternatesIn_comm a b w']
      exact (alternatesIn_append_singleton_of_max hpos (Ne.symm hab) hv₀_lt hv₀_max).symm
    · let p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
      have hpv : p v₀ = false := by simp [p, Ne.symm hav, Ne.symm hbv]
      have hfilt : (w' ++ [v₀]).filter p = w'.filter p := by
        rw [List.filter_append, List.filter_cons_of_neg (by simp [hpv]), List.filter_nil,
          List.append_nil]
      rw [hrep.2 a b hab, List.alternatesIn_iff_filter, List.alternatesIn_iff_filter]
      change ((w'.filter p).length ≥ 2 ∧ _) ↔ _
      rw [hfilt]

private noncomputable def completeToUniform {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (w' : List V) (hrep : G.WordRepresents w')
    (hpos : ∀ v : V, 1 ≤ w'.count v) (hle : ∀ v : V, w'.count v ≤ m) :
    { w : List V // w.IsKUniform m ∧ G.WordRepresents w } :=
  let S : Finset V := Finset.univ.filter fun v : V ↦ w'.count v < m
  if hS : S.Nonempty then
    let v₀ := (Finset.exists_max_image S (fun v : V ↦ w'.reverse.idxOf v) hS).choose
    have hv₀_spec := (Finset.exists_max_image S (fun v : V ↦ w'.reverse.idxOf v) hS).choose_spec
    have hv₀_lt : w'.count v₀ < m := (Finset.mem_filter.1 hv₀_spec.1).2
    have hv₀_max : ∀ v : V, w'.count v < m → w'.reverse.idxOf v ≤ w'.reverse.idxOf v₀ :=
      fun v hv ↦ hv₀_spec.2 v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
    have hrep' : G.WordRepresents (w' ++ [v₀]) :=
      wordRepresents_append_singleton_of_max_rev_idxOf hrep hpos hv₀_lt hv₀_max
    have hpos' : ∀ v : V, 1 ≤ (w' ++ [v₀]).count v := fun v ↦ by
      rw [List.count_append]
      exact le_trans (hpos v) (Nat.le_add_right _ _)
    have hle' : ∀ v : V, (w' ++ [v₀]).count v ≤ m := fun v ↦ by
      rw [List.count_append, List.count_singleton]
      split_ifs with h
      · have hveq : v = v₀ := (beq_iff_eq.1 h).symm
        subst hveq
        omega
      · exact hle v
    have hdec : ∑ v : V, (m - (w' ++ [v₀]).count v) < ∑ v : V, (m - w'.count v) := by
      refine Finset.sum_lt_sum (fun v _ ↦ Nat.sub_le_sub_left (by
        rw [List.count_append]; exact Nat.le_add_right _ _) m) ⟨v₀, Finset.mem_univ v₀, ?_⟩
      rw [List.count_append, List.count_singleton, beq_self_eq_true]
      simp only [↓reduceIte]
      omega
    completeToUniform G m (w' ++ [v₀]) hrep' hpos' hle'
  else
    ⟨w', List.isKUniform_iff_count.2 fun v ↦ by
      have hnot : v ∉ S := fun hv ↦ hS ⟨v, hv⟩
      have hge : ¬ (w'.count v < m) := fun hlt ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ v, hlt⟩)
      have hv_le := hle v
      omega, hrep⟩
termination_by ∑ v : V, (m - w'.count v)
decreasing_by
  simpa only [List.count_append, List.count_singleton] using hdec

/-- **Kitaev–Pyatkin uniformization**: every simple graph admitting a word representation `w`
admits a `k`-uniform word representation with `k ≥ 1`. -/
theorem exists_isKUniform_wordRepresents {V : Type*} {G : SimpleGraph V}
    {w : List V} (hrep : G.WordRepresents w) :
    ∃ k ≥ 1, G.IsKWordRepresentable k := by
  classical
  have hfin : Finite V := hrep.finite
  cases nonempty_fintype V
  rcases isEmpty_or_nonempty V with _ | _
  · refine ⟨1, le_rfl, le_rfl, [], ?_, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩
    rw [List.isKUniform_iff_count]
    intro a
    exact isEmptyElim a
  · let m : ℕ := w.length + 1
    have hpos : ∀ v : V, 1 ≤ w.count v := fun v ↦ List.count_pos_iff.2 (hrep.1 v)
    have hle : ∀ v : V, w.count v ≤ m := fun v ↦
      le_trans List.count_le_length (Nat.le_succ _)
    obtain ⟨w_uni, huni, hrep_uni⟩ := completeToUniform G m w hrep hpos hle
    exact ⟨m, by omega, by omega, w_uni, huni, hrep_uni⟩

/-- A simple graph `G` is word-representable if and only if there exists a word `w` representing
`G`. -/
theorem isWordRepresentable_iff_exists_wordRepresents {V : Type*} (G : SimpleGraph V) :
    G.IsWordRepresentable ↔ ∃ w : List V, G.WordRepresents w :=
  ⟨fun ⟨_, _, w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨_, hw⟩ ↦
    let ⟨k, _, hk⟩ := exists_isKUniform_wordRepresents hw
    ⟨k, hk⟩⟩

end KitaevPyatkin

end SimpleGraph
