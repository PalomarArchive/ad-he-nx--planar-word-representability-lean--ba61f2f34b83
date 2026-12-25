module

public import PaperLib.Combinatorics.WordRepresentable.Basic
public import PaperLib.Combinatorics.WordRepresentable.Orientation
public import PaperLib.Combinatorics.WordRepresentable.Uniformization
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.GetD

/-!
# Semi-Transitive Orientation Characterization of Word-Representable Graphs

This module proves the Halldórsson–Kitaev–Pyatkin characterization theorem identifying finite
word-representable graphs with finite semi-transitively orientable graphs, together with the
first-occurrence semi-transitive orientation associated to a `k`-uniform word representation and
concrete consequences for line graphs of complete bipartite graphs and cycles:

1. **First-occurrence orientation (`Digraph.firstOccurrenceOrientation`)**:
   orienting `u → v` whenever `G.Adj u v` and `w.idxOf u < w.idxOf v` yields an acyclic
   orientation of `G` whenever `G.WordRepresents w`, and a semi-transitive orientation whenever
   `w` is `k`-uniform with `1 ≤ k`
   (`SimpleGraph.WordRepresents.isSemiTransitiveOrientationOf_firstOccurrenceOrientation`).
2. **Characterization theorem (`SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable`)**:
   for every finite simple graph `G`,
   `G.IsWordRepresentable ↔ G.SemiTransitivelyOrientable`.
   - Forward (`IsWordRepresentable → SemiTransitivelyOrientable`): from
     `exists_isKUniform_wordRepresents` and the first-occurrence orientation.
   - Backward (`SemiTransitivelyOrientable → IsWordRepresentable`): from a semi-transitive
     orientation `D`, every non-edge `{u, v}` is separated by a `2`-uniform word preserving all
     `D`-arcs in `a b a b` order—via two topological sorts of `D` when `u, v` are incomparable
     under reachability, or a topological sort of a doubled-vertex DAG `V × Bool` forcing `u₂ < v₁`
     (acyclic by `Digraph.IsShortcutFree.adj_of_arrowWalk`) when `u` reaches `v`.
3. **Corollaries and benchmarks**: word-representability of line graphs of finite complete
   bipartite graphs `(completeBipartiteGraph α β).lineGraph` and word-representability of every
   `cycleGraph n`.

## Main declarations

* `Digraph.firstOccurrenceOrientation`, `Digraph.firstOccurrenceOrientation_def`,
  `Digraph.firstOccurrenceOrientation_adj`, `Digraph.firstOccurrenceOrientation_isAcyclic`,
  `Digraph.firstOccurrenceOrientation_isOrientationOf`
* `SimpleGraph.WordRepresents.isOrientationOf_firstOccurrenceOrientation`,
  `SimpleGraph.WordRepresents.isSemiTransitiveOrientationOf_firstOccurrenceOrientation`
* `SimpleGraph.IsWordRepresentable.semiTransitivelyOrientable`,
  `SimpleGraph.SemiTransitivelyOrientable.isWordRepresentable`,
  `SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable`
* `SimpleGraph.completeBipartiteGraph_lineGraph_isWordRepresentable`,
  `SimpleGraph.cycleGraph_isWordRepresentable`
-/

public section

open Function Relation

section Helpers

private lemma idxOf_classical_eq {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    @List.idxOf α (@instBEqOfDecidableEq α (Classical.decEq α)) a w = w.idxOf a := by
  rw [Subsingleton.elim (Classical.decEq α) ‹DecidableEq α›]

end Helpers

namespace Digraph

section FirstOccurrence

variable {V : Type*}

/-- The *first-occurrence orientation* of a simple graph `G` induced by a word `w : List V`,
orienting `u → v` whenever `G.Adj u v` and `u` first appears strictly before `v` in `w`. -/
@[expose] def firstOccurrenceOrientation (G : SimpleGraph V) (w : List V) : Digraph V where
  Adj u v := by classical exact G.Adj u v ∧ w.idxOf u < w.idxOf v

/-- Definitional unfolding of `Digraph.firstOccurrenceOrientation`. -/
lemma firstOccurrenceOrientation_def (G : SimpleGraph V) (w : List V) :
    firstOccurrenceOrientation G w =
      ⟨fun u v ↦ by classical exact G.Adj u v ∧ w.idxOf u < w.idxOf v⟩ := rfl

/-- Adjacency characterization for `Digraph.firstOccurrenceOrientation`. -/
@[simp, grind =]
theorem firstOccurrenceOrientation_adj [DecidableEq V] (G : SimpleGraph V) (w : List V)
    (u v : V) :
    (firstOccurrenceOrientation G w).Adj u v ↔ G.Adj u v ∧ w.idxOf u < w.idxOf v := by
  rw [firstOccurrenceOrientation_def]
  exact and_congr_right fun _ ↦ by rw [idxOf_classical_eq, idxOf_classical_eq]

/-- Every first-occurrence orientation is acyclic, since `w.idxOf` strictly increases along arcs. -/
theorem firstOccurrenceOrientation_isAcyclic (G : SimpleGraph V) (w : List V) :
    (firstOccurrenceOrientation G w).IsAcyclic := by
  classical
  have hmono : ∀ {u v : V},
      TransGen (firstOccurrenceOrientation G w).Adj u v → w.idxOf u < w.idxOf v := by
    intro u v ht
    induction ht with
    | single hadj => exact ((firstOccurrenceOrientation_adj G w _ _).mp hadj).2
    | tail _ hxy ih =>
      exact ih.trans ((firstOccurrenceOrientation_adj G w _ _).mp hxy).2
  exact fun v hv ↦ Nat.lt_irrefl _ (hmono hv)

/-- If every adjacent pair of `G` appears in `w`, then `firstOccurrenceOrientation G w` is an
orientation of `G`. -/
theorem firstOccurrenceOrientation_isOrientationOf {G : SimpleGraph V} {w : List V}
    (hmem : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ w ∧ v ∈ w) :
    (firstOccurrenceOrientation G w).IsOrientationOf G := by
  classical
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · rw [firstOccurrenceOrientation_adj] at huv hvu
    exact Nat.lt_asymm huv.2 hvu.2
  · ext u v
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, firstOccurrenceOrientation_adj]
    refine ⟨fun ⟨_, hor⟩ ↦ hor.elim And.left fun h ↦ h.1.symm, fun huv ↦ ⟨G.ne_of_adj huv, ?_⟩⟩
    obtain ⟨huw, hvw⟩ := hmem huv
    have hne_idx : w.idxOf u ≠ w.idxOf v :=
      (List.idxOf_inj huw).ne.mpr (G.ne_of_adj huv)
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · exact .inl ⟨huv, hlt⟩
    · exact .inr ⟨huv.symm, hgt⟩

end FirstOccurrence

end Digraph

namespace SimpleGraph

section WordRepToOrientation

private def occIndices {α : Type*} [DecidableEq α] (x : α) : ℕ → List α → List ℕ
  | _, [] => []
  | i, y :: ys => if y = x then i :: occIndices x (i + 1) ys else occIndices x (i + 1) ys

private lemma length_occIndices {α : Type*} [DecidableEq α] (x : α) (i : ℕ) (w : List α) :
    (occIndices x i w).length = w.count x := by
  induction w generalizing i with
  | nil => simp [occIndices]
  | cons y ys ih =>
    dsimp [occIndices]
    split_ifs with hy
    · subst hy; simp [List.count_cons_self, ih (i + 1)]
    · rw [List.count_cons_of_ne hy, ih (i + 1)]

private lemma mem_occIndices_bounds {α : Type*} [DecidableEq α] (x : α) {i : ℕ} {w : List α}
    {p : ℕ} (hp : p ∈ occIndices x i w) : i ≤ p ∧ p < i + w.length := by
  induction w generalizing i with
  | nil => simp [occIndices] at hp
  | cons y ys ih =>
    dsimp [occIndices] at hp
    split_ifs at hp with hy
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨le_rfl, by simp⟩
      · have := ih hp'; simp only [List.length_cons]; omega
    · have := ih hp; simp only [List.length_cons]; omega

private lemma head?_occIndices_eq {α : Type*} [DecidableEq α] (x : α) {i : ℕ} {w : List α}
    (hx : x ∈ w) :
    (occIndices x i w).head? = some (i + w.idxOf x) := by
  induction w generalizing i with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      simp [occIndices, List.idxOf_cons_self]
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hyx)
      rw [occIndices, ite_eq_right_iff.mpr fun h ↦ absurd h hyx, ih hx',
        List.idxOf_cons_ne _ hyx]
      congr 1
      omega

private lemma head?_filter_pair_eq_left {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    {w : List α} (hx : x ∈ w) (hy : w.idxOf x < w.idxOf y) :
    (w.filter fun z ↦ decide (z = x ∨ z = y)).head? = some x := by
  induction w with
  | nil => simp at hx
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx; simp
    · by_cases hzy : z = y
      · subst hzy
        have hpos : 0 < (z :: zs).idxOf x := by
          rw [List.idxOf_cons_ne _ hxy.symm]
          exact Nat.succ_pos _
        rw [List.idxOf_cons_self] at hy; omega
      · have hx' : x ∈ zs := (List.mem_cons.mp hx).resolve_left (Ne.symm hzx)
        have hy' : zs.idxOf x < zs.idxOf y := by
          rw [List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy] at hy
          omega
        rw [List.filter_cons_of_neg (by simp [hzx, hzy])]
        exact ih hx' hy'

private def Interleaves : List ℕ → List ℕ → Prop
  | [], [] => True
  | [_], [] => True
  | a :: as, b :: bs => a < b ∧ Interleaves (b :: bs) as
  | _, _ => False
termination_by px py => px.length + py.length

private lemma interleaves_iff_getElem :
    ∀ (px py : List ℕ) (hlen : px.length = py.length),
      (Interleaves px py ↔
        (∀ (m : ℕ) (hm : m < px.length), px[m] < py[m]'(hlen ▸ hm)) ∧
        (∀ (m : ℕ) (hm : m + 1 < px.length),
          py[m]'(hlen ▸ Nat.lt_of_succ_lt hm) < px[m + 1]))
  | [], [], _ => by
    rw [Interleaves]
    refine ⟨fun _ ↦ ⟨fun _ hm ↦ ?_, fun _ hm ↦ ?_⟩, fun _ ↦ trivial⟩
    · simp only [List.length_nil] at hm; omega
    · simp only [List.length_nil] at hm; omega
  | [a], [b], _ => by
    rw [Interleaves, Interleaves]
    constructor
    · rintro ⟨hab, _⟩
      refine ⟨fun m hm ↦ ?_, fun _ hm ↦ ?_⟩
      · simp only [List.length_singleton] at hm
        obtain rfl : m = 0 := by omega
        simpa using hab
      · simp only [List.length_singleton] at hm; omega
    · rintro ⟨h1, _⟩
      exact ⟨by simpa using h1 0 (by simp), trivial⟩
  | a₁ :: a₂ :: as, b₁ :: b₂ :: bs, hlen => by
    have hlen' : (a₂ :: as).length = (b₂ :: bs).length := by simp_all
    have ih := interleaves_iff_getElem (a₂ :: as) (b₂ :: bs) hlen'
    rw [Interleaves, Interleaves]
    constructor
    · rintro ⟨hab, hb_lt, hrest⟩
      rw [ih] at hrest
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · cases m with
        | zero => exact hab
        | succ m' => exact hrest.1 m' (by simp_all)
      · cases m with
        | zero => exact hb_lt
        | succ m' => exact hrest.2 m' (by simp_all)
    · rintro ⟨h1, h2⟩
      refine ⟨h1 0 (by simp), h2 0 (by simp), ih.mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩⟩
      · exact h1 (m + 1) (by simp_all)
      · exact h2 (m + 1) (by simp_all)
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | [_], _ :: _ :: _, hlen => by simp at hlen
  | _ :: _ :: _, [_], hlen => by simp at hlen

private lemma interleaves_of_alternates {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    {w : List α} :
    ∀ {i : ℕ},
      (w.filter fun z ↦ decide (z = x ∨ z = y)).IsChain (· ≠ ·) →
      ((w.filter fun z ↦ decide (z = x ∨ z = y)) = [] ∨
        (w.filter fun z ↦ decide (z = x ∨ z = y)).head? = some x) →
      (w.count x = w.count y ∨ w.count x = w.count y + 1) →
      Interleaves (occIndices x i w) (occIndices y i w) := by
  induction w generalizing x y with
  | nil => intro i _ _ _; simp [occIndices, Interleaves]
  | cons z zs ih =>
    intro i hch hhead hcnt
    let p : α → Bool := fun z ↦ decide (z = x ∨ z = y)
    change ((z :: zs).filter p).IsChain (· ≠ ·) at hch
    change (z :: zs).filter p = [] ∨ ((z :: zs).filter p).head? = some x at hhead
    by_cases hzx : z = x
    · subst hzx
      have hpz : p z = true := by simp [p]
      rw [List.filter_cons_of_pos hpz] at hch
      have hch_zs : (zs.filter p).IsChain (· ≠ ·) := hch.tail
      have hcnt_zs : zs.count y = zs.count z ∨ zs.count y = zs.count z + 1 := by
        rw [List.count_cons_self, List.count_cons_of_ne hxy] at hcnt
        omega
      have hfilt_eq : (zs.filter fun w ↦ decide (w = y ∨ w = z)) = zs.filter p :=
        congrArg (zs.filter ·) (funext fun w ↦ decide_eq_decide.mpr or_comm)
      have hhead_zs : (zs.filter fun w ↦ decide (w = y ∨ w = z)) = [] ∨
          (zs.filter fun w ↦ decide (w = y ∨ w = z)).head? = some y := by
        rw [hfilt_eq]
        rcases hzs : zs.filter p with _ | ⟨u, us⟩
        · exact .inl rfl
        · right
          rw [hzs] at hch
          have hzu : z ≠ u := hch.rel
          have hu_mem : u ∈ zs.filter p := hzs ▸ List.mem_cons_self
          have hu_eq : u = z ∨ u = y := by simpa [p] using (List.mem_filter.mp hu_mem).2
          have huy : u = y := hu_eq.resolve_left hzu.symm
          simp [huy]
      have hch_zs' : (zs.filter fun w ↦ decide (w = y ∨ w = z)).IsChain (· ≠ ·) := by
        rwa [hfilt_eq]
      have ih_zs := ih hxy.symm (i := i + 1) hch_zs' hhead_zs hcnt_zs
      have hx_eq : occIndices z i (z :: zs) = i :: occIndices z (i + 1) zs := by
        simp [occIndices]
      rw [hx_eq, occIndices, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      cases hpy : occIndices y (i + 1) zs with
      | nil =>
        have hcy : zs.count y = 0 := by rw [← length_occIndices y (i + 1) zs, hpy]; rfl
        have hcx : zs.count z = 0 := by omega
        have hpx : occIndices z (i + 1) zs = [] :=
          List.length_eq_zero_iff.mp ((length_occIndices z (i + 1) zs).trans hcx)
        rw [hpx, Interleaves]
        trivial
      | cons b bs =>
        have hb_gt : i < b := by
          have := (mem_occIndices_bounds y (hpy ▸ List.mem_cons_self)).1
          omega
        rw [hpy] at ih_zs
        rw [Interleaves]
        exact ⟨hb_gt, ih_zs⟩
    · by_cases hzy : z = y
      · subst hzy
        have hpz : p z = true := by simp [p]
        rw [List.filter_cons_of_pos hpz] at hhead
        rcases hhead with hnil | hsome
        · simp at hnil
        · simp only [List.head?_cons, Option.some.injEq] at hsome
          exact absurd hsome hxy.symm
      · have hpz : p z = false := by simp [p, hzx, hzy]
        rw [List.filter_cons_of_neg (by simp [hpz])] at hch hhead
        rw [occIndices, ite_eq_right_iff.mpr fun h ↦ absurd h hzx,
          occIndices, ite_eq_right_iff.mpr fun h ↦ absurd h hzy]
        rw [List.count_cons_of_ne hzx, List.count_cons_of_ne hzy] at hcnt
        exact ih hxy hch hhead hcnt

private lemma alternatesIn_of_interleaves {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    {w : List α} :
    ∀ {i : ℕ},
      Interleaves (occIndices x i w) (occIndices y i w) →
      occIndices x i w ≠ [] →
      occIndices y i w ≠ [] →
      w.AlternatesIn x y := by
  induction w generalizing x y with
  | nil => intro i _ hx _; simp [occIndices] at hx
  | cons z zs ih =>
    intro i hinter hxne hyne
    rw [List.alternatesIn_iff_filter]
    by_cases hzx : z = x
    · subst hzx
      have hx_eq : occIndices z i (z :: zs) = i :: occIndices z (i + 1) zs := by
        simp [occIndices]
      have hy_eq : occIndices y i (z :: zs) = occIndices y (i + 1) zs := by
        rw [occIndices, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      rw [hx_eq, hy_eq] at hinter
      rw [hx_eq] at hxne
      rw [hy_eq] at hyne
      cases hpy : occIndices y (i + 1) zs with
      | nil => exact absurd hpy hyne
      | cons b bs =>
        rw [hpy] at hinter
        cases hpx : occIndices z (i + 1) zs with
        | nil =>
          have hcz : zs.count z = 0 := by rw [← length_occIndices z (i + 1) zs, hpx]; rfl
          have hz_not : z ∉ zs := List.count_eq_zero.mp hcz
          let q : α → Bool := fun u ↦ decide (u = z ∨ u = y)
          have hfz : zs.filter q = zs.filter fun u ↦ decide (u = y) := by
            refine List.filter_congr fun u hu ↦ ?_
            have huz : u ≠ z := fun h ↦ hz_not (h ▸ hu)
            simp [q, huz]
          have hc_eq : zs.count y = (zs.filter q).length := by
            rw [hfz, ← List.countP_eq_length_filter]
            have hcnt_y : ∀ l : List α, l.count y = l.countP (fun u ↦ decide (u = y)) := by
              intro l
              induction l with
              | nil => simp
              | cons a as iha =>
                rw [List.count_cons, List.countP_cons, iha]
                by_cases hay : a = y
                · subst hay; simp
                · simp [hay]
            exact hcnt_y zs
          have hcy : zs.count y = 1 := by
            rw [Interleaves] at hinter
            have h2 := hinter.2
            rw [hpx] at h2
            cases bs with
            | nil => rw [← length_occIndices y (i + 1) zs, hpy]; rfl
            | cons _ _ => simp [Interleaves] at h2
          have hlen1 : (zs.filter q).length = 1 := by omega
          obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hlen1
          have huy : u = y := by
            have hum : u ∈ zs.filter q := hu ▸ List.mem_cons_self
            rcases (by simpa [q] using (List.mem_filter.mp hum).2 : u = z ∨ u = y) with
              rfl | rfl
            · exact absurd (List.mem_filter.mp hum).1 hz_not
            · rfl
          change 2 ≤ ((z :: zs).filter q).length ∧ ((z :: zs).filter q).IsChain (· ≠ ·)
          rw [List.filter_cons_of_pos (by simp [q]), hu, huy]
          exact ⟨by simp, List.isChain_pair.mpr hxy⟩
        | cons a as =>
          rw [Interleaves] at hinter
          have ih_zs := ih hxy.symm (i := i + 1) (hpy ▸ hpx ▸ hinter.2)
            (by simp [hpy]) (by simp [hpx])
          rw [List.alternatesIn_iff_filter] at ih_zs
          let q : α → Bool := fun u ↦ decide (u = z ∨ u = y)
          have hfilt_eq : (zs.filter fun u ↦ decide (u = y ∨ u = z)) = zs.filter q :=
            congrArg (zs.filter ·) (funext fun u ↦ decide_eq_decide.mpr or_comm)
          have hlen_zs : 2 ≤ (zs.filter q).length := by rw [← hfilt_eq]; exact ih_zs.1
          have hch_zs : (zs.filter q).IsChain (· ≠ ·) := hfilt_eq ▸ ih_zs.2
          have hy_mem : y ∈ zs :=
            List.count_pos_iff.mp (by rw [← length_occIndices y (i + 1) zs, hpy]; simp)
          have hz_mem : z ∈ zs :=
            List.count_pos_iff.mp (by rw [← length_occIndices z (i + 1) zs, hpx]; simp)
          have hb_eq : b = i + 1 + zs.idxOf y := by
            have hh := head?_occIndices_eq y (i := i + 1) hy_mem
            rw [hpy] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
            exact hh
          have ha_eq : a = i + 1 + zs.idxOf z := by
            have hh := head?_occIndices_eq z (i := i + 1) hz_mem
            rw [hpx] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
            exact hh
          have hba : b < a := by
            have h2 := hinter.2
            rw [hpx, Interleaves] at h2
            exact h2.1
          have hidx_lt : zs.idxOf y < zs.idxOf z := by omega
          have hhead_y : (zs.filter q).head? = some y := by
            have h := head?_filter_pair_eq_left hxy.symm hy_mem hidx_lt
            rwa [hfilt_eq] at h
          change 2 ≤ ((z :: zs).filter q).length ∧ ((z :: zs).filter q).IsChain (· ≠ ·)
          rw [List.filter_cons_of_pos (by simp [q])]
          refine ⟨by rw [List.length_cons]; omega, ?_⟩
          rcases hfz : zs.filter q with _ | ⟨u, us⟩
          · rw [hfz] at hhead_y; simp at hhead_y
          · rw [hfz, List.head?_cons, Option.some.injEq] at hhead_y
            subst hhead_y
            rw [hfz] at hch_zs
            exact List.isChain_cons_cons.mpr ⟨hxy, hch_zs⟩
    · by_cases hzy : z = y
      · subst hzy
        have hx_eq : occIndices x i (z :: zs) = occIndices x (i + 1) zs := by
          rw [occIndices, ite_eq_right_iff.mpr fun h ↦ absurd h hzx]
        have hy_eq : occIndices z i (z :: zs) = i :: occIndices z (i + 1) zs := by
          simp [occIndices]
        rw [hx_eq, hy_eq] at hinter
        rw [hx_eq] at hxne
        rw [hy_eq] at hyne
        cases hpx : occIndices x (i + 1) zs with
        | nil => exact absurd hpx hxne
        | cons a as =>
          rw [hpx, Interleaves] at hinter
          have ha_gt : i < a := by
            have := (mem_occIndices_bounds x (hpx ▸ List.mem_cons_self)).1
            omega
          have ha_lt : a < i := hinter.1
          omega
      · have hx_eq : occIndices x i (z :: zs) = occIndices x (i + 1) zs := by
          rw [occIndices, ite_eq_right_iff.mpr fun h ↦ absurd h hzx]
        have hy_eq : occIndices y i (z :: zs) = occIndices y (i + 1) zs := by
          rw [occIndices, ite_eq_right_iff.mpr fun h ↦ absurd h hzy]
        rw [hx_eq, hy_eq] at hinter
        rw [hx_eq] at hxne
        rw [hy_eq] at hyne
        have ih_zs := ih hxy (i := i + 1) hinter hxne hyne
        rw [List.alternatesIn_iff_filter] at ih_zs
        rw [List.filter_cons_of_neg (by simp [hzx, hzy])]
        exact ih_zs

/-- If `w` represents `G`, then `Digraph.firstOccurrenceOrientation G w` is an orientation of `G`.
-/
theorem WordRepresents.isOrientationOf_firstOccurrenceOrientation {V : Type*}
    {G : SimpleGraph V} {w : List V} (hw : G.WordRepresents w) :
    (Digraph.firstOccurrenceOrientation G w).IsOrientationOf G :=
  Digraph.firstOccurrenceOrientation_isOrientationOf fun u v _ ↦ ⟨hw.1 u, hw.1 v⟩

/-- If `w` is `k`-uniform (`1 ≤ k`) and represents `G`, then its first-occurrence orientation
`Digraph.firstOccurrenceOrientation G w` is a semi-transitive orientation of `G`. -/
theorem WordRepresents.isSemiTransitiveOrientationOf_firstOccurrenceOrientation
    {V : Type*} {G : SimpleGraph V} {w : List V} {k : ℕ}
    (hw : G.WordRepresents w) (hunif : w.IsKUniform k) (hk : 1 ≤ k) :
    (Digraph.firstOccurrenceOrientation G w).IsSemiTransitiveOrientationOf G := by
  classical
  refine ⟨hw.isOrientationOf_firstOccurrenceOrientation,
    Digraph.firstOccurrenceOrientation_isAcyclic G w, ?_⟩
  intro n hn a hinj hchain hshort i j hij
  have hidx_mono : ∀ (p q : ℕ) (hpq : p < q) (hq : q < n),
      w.idxOf (a ⟨p, by omega⟩) < w.idxOf (a ⟨q, hq⟩) := by
    intro p q hpq hq
    induction q with
    | zero => omega
    | succ q ih =>
      have hstep := ((Digraph.firstOccurrenceOrientation_adj G w _ _).mp (hchain q hq)).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hpq with hlt | rfl
      · exact (ih hlt (by omega)).trans hstep
      · exact hstep
  have hlt_ij : w.idxOf (a i) < w.idxOf (a j) := hidx_mono i.1 j.1 hij j.2
  have hchain_int : ∀ (r : ℕ) (hr : r + 1 < n),
      Interleaves (occIndices (a ⟨r, by omega⟩) 0 w) (occIndices (a ⟨r + 1, hr⟩) 0 w) := by
    intro r hr
    have hadj_r := (Digraph.firstOccurrenceOrientation_adj G w _ _).mp (hchain r hr)
    have halt := (hw.2 _ _ hadj_r.1.ne).mp hadj_r.1
    rw [List.alternatesIn_iff_filter] at halt
    refine interleaves_of_alternates hadj_r.1.ne halt.2 ?_ (.inl ?_)
    · exact .inr (head?_filter_pair_eq_left hadj_r.1.ne (hw.1 _) hadj_r.2)
    · rw [List.isKUniform_iff_count.mp hunif _, List.isKUniform_iff_count.mp hunif _]
  have hshort_int :
      Interleaves (occIndices (a ⟨0, by omega⟩) 0 w) (occIndices (a ⟨n - 1, by omega⟩) 0 w) := by
    have hadj_s := (Digraph.firstOccurrenceOrientation_adj G w _ _).mp hshort
    have halt := (hw.2 _ _ hadj_s.1.ne).mp hadj_s.1
    rw [List.alternatesIn_iff_filter] at halt
    refine interleaves_of_alternates hadj_s.1.ne halt.2 ?_ (.inl ?_)
    · exact .inr (head?_filter_pair_eq_left hadj_s.1.ne (hw.1 _) hadj_s.2)
    · rw [List.isKUniform_iff_count.mp hunif _, List.isKUniform_iff_count.mp hunif _]
  have hlen_occ : ∀ x : V, (occIndices x 0 w).length = k := fun x ↦ by
    rw [length_occIndices, List.isKUniform_iff_count.mp hunif x]
  have hmono_occ : ∀ (p q : ℕ) (hpq : p < q) (hq : q < n) (m : ℕ) (hm : m < k),
      (occIndices (a ⟨p, by omega⟩) 0 w)[m]'(by rw [hlen_occ]; exact hm) <
        (occIndices (a ⟨q, hq⟩) 0 w)[m]'(by rw [hlen_occ]; exact hm) := by
    intro p q hpq hq m hm
    induction q with
    | zero => omega
    | succ q ih =>
      have hstep := ((interleaves_iff_getElem _ _ (by rw [hlen_occ, hlen_occ])).mp
        (hchain_int q hq)).1 m (by rw [hlen_occ]; exact hm)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hpq with hlt | rfl
      · exact (ih hlt (by omega)).trans hstep
      · exact hstep
  have hback_occ : ∀ (m : ℕ) (hm : m + 1 < k),
      (occIndices (a ⟨n - 1, by omega⟩) 0 w)[m]'(by rw [hlen_occ]; omega) <
        (occIndices (a ⟨0, by omega⟩) 0 w)[m + 1]'(by rw [hlen_occ]; exact hm) := by
    intro m hm
    exact ((interleaves_iff_getElem _ _ (by rw [hlen_occ, hlen_occ])).mp hshort_int).2 m
      (by rw [hlen_occ]; exact hm)
  have hinter_ij : Interleaves (occIndices (a i) 0 w) (occIndices (a j) 0 w) := by
    rw [interleaves_iff_getElem _ _ (by rw [hlen_occ, hlen_occ])]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · exact hmono_occ i.1 j.1 hij j.2 m (by rw [hlen_occ] at hm; exact hm)
    · have hm' : m + 1 < k := by rw [hlen_occ] at hm; exact hm
      have h_j_last :
          (occIndices (a j) 0 w)[m]'(by rw [hlen_occ]; omega) ≤
            (occIndices (a ⟨n - 1, by omega⟩) 0 w)[m]'(by rw [hlen_occ]; omega) := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt j.2) with hj_eq | hj_lt
        · have hj_fin : j = ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext hj_eq
          rw [hj_fin]
        · exact (hmono_occ j.1 (n - 1) hj_lt (by omega) m (by omega)).le
      have h_zero_i :
          (occIndices (a ⟨0, by omega⟩) 0 w)[m + 1]'(by rw [hlen_occ]; exact hm') ≤
            (occIndices (a i) 0 w)[m + 1]'(by rw [hlen_occ]; exact hm') := by
        rcases Nat.eq_zero_or_pos i.1 with hi_eq | hi_pos
        · have hi_fin : i = ⟨0, Nat.lt_of_lt_of_le (by omega) hn⟩ := Fin.ext hi_eq
          rw [hi_fin]
        · exact (hmono_occ 0 i.1 hi_pos i.2 (m + 1) hm').le
      exact (h_j_last.trans_lt (hback_occ m hm')).trans_le h_zero_i
  have hne_i : occIndices (a i) 0 w ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    simp only [hlen_occ, List.length_nil] at h0; omega
  have hne_j : occIndices (a j) 0 w ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    simp only [hlen_occ, List.length_nil] at h0; omega
  have halt_ij : w.AlternatesIn (a i) (a j) :=
    alternatesIn_of_interleaves (hinj.ne hij.ne) hinter_ij hne_i hne_j
  exact (Digraph.firstOccurrenceOrientation_adj G w _ _).mpr
    ⟨(hw.2 (a i) (a j) (hinj.ne hij.ne)).mpr halt_ij, hlt_ij⟩

/-- Every word-representable simple graph is semi-transitively orientable. -/
theorem IsWordRepresentable.semiTransitivelyOrientable {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWordRepresentable) : G.SemiTransitivelyOrientable := by
  obtain ⟨k, hk, w, hunif, hw⟩ := hG
  exact ⟨Digraph.firstOccurrenceOrientation G w,
    hw.isSemiTransitiveOrientationOf_firstOccurrenceOrientation hunif hk⟩

end WordRepToOrientation

section OrientationToWordRep

private lemma isAcyclic_sup_single {α : Type*} {R : Digraph α} (hR : R.IsAcyclic) (s t : α)
    (hnot : ¬ ReflTransGen R.Adj t s) :
    (R ⊔ (⟨fun x y ↦ x = s ∧ y = t⟩ : Digraph α)).IsAcyclic := by
  let S : Digraph α := R ⊔ ⟨fun x y ↦ x = s ∧ y = t⟩
  have hstep : ∀ {a b : α}, TransGen S.Adj a b →
      TransGen R.Adj a b ∨ (ReflTransGen R.Adj a s ∧ ReflTransGen R.Adj t b) := by
    intro a b ht
    induction ht with
    | @single b hadj =>
      rcases hadj with hr | ⟨rfl, rfl⟩
      · exact .inl (.single hr)
      · exact .inr ⟨.refl, .refl⟩
    | @tail b c _ hbc ih =>
      rcases ih with hr | ⟨has, htb⟩
      · rcases hbc with hbcR | ⟨rfl, rfl⟩
        · exact .inl (hr.tail hbcR)
        · exact .inr ⟨hr.to_reflTransGen, .refl⟩
      · rcases hbc with hbcR | ⟨rfl, rfl⟩
        · exact .inr ⟨has, htb.tail hbcR⟩
        · exact .inr ⟨has, .refl⟩
  intro x hx
  rcases hstep hx with hxR | ⟨hxs, htx⟩
  · exact hR x hxR
  · exact hnot (htx.trans hxs)

private lemma arrowWalk_of_reflTransGen {V : Type*} {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : Nonempty (TauCeti.ArrowWalk D.AdjHom u v) := by
  induction h with
  | refl => exact ⟨TauCeti.ArrowWalk.nil u⟩
  | tail _ hbc ih =>
    obtain ⟨p⟩ := ih
    exact ⟨TauCeti.ArrowWalk.cons p ⟨hbc⟩⟩

private noncomputable def topSort {α : Type*} [Fintype α] {R : Digraph α}
    (hR : R.IsAcyclic) : List α :=
  let σ := (Digraph.isAcyclic_iff_exists_equiv_fin.mp hR).choose
  List.ofFn σ.symm

private lemma topSort_nodup {α : Type*} [Fintype α] {R : Digraph α} (hR : R.IsAcyclic) :
    (topSort hR).Nodup := by
  let σ := (Digraph.isAcyclic_iff_exists_equiv_fin.mp hR).choose
  exact List.nodup_ofFn.mpr σ.symm.injective

private lemma mem_topSort {α : Type*} [Fintype α] {R : Digraph α} (hR : R.IsAcyclic) (x : α) :
    x ∈ topSort hR := by
  let σ := (Digraph.isAcyclic_iff_exists_equiv_fin.mp hR).choose
  exact List.mem_ofFn.mpr ⟨σ x, σ.symm_apply_apply x⟩

private lemma count_topSort {α : Type*} [DecidableEq α] [Fintype α] {R : Digraph α}
    (hR : R.IsAcyclic) (x : α) : (topSort hR).count x = 1 :=
  List.count_eq_one_of_mem (topSort_nodup hR) (mem_topSort hR x)

private lemma idxOf_topSort_lt {α : Type*} [DecidableEq α] [Fintype α] {R : Digraph α}
    (hR : R.IsAcyclic) {u v : α} (huv : R.Adj u v) :
    (topSort hR).idxOf u < (topSort hR).idxOf v := by
  let σ := (Digraph.isAcyclic_iff_exists_equiv_fin.mp hR).choose
  have hσ : ∀ ⦃a b : α⦄, R.Adj a b → σ a < σ b :=
    (Digraph.isAcyclic_iff_exists_equiv_fin.mp hR).choose_spec
  have hget : ∀ z : α, (topSort hR).idxOf z = (σ z).1 := fun z ↦ by
    have hlen : (σ z).1 < (topSort hR).length := by
      dsimp only [topSort]
      rw [List.length_ofFn]
      exact (σ z).2
    have heq : (topSort hR)[(σ z).1]'hlen = z := by
      change (List.ofFn σ.symm)[(σ z).1]'(by rw [List.length_ofFn]; exact (σ z).2) = z
      rw [List.getElem_ofFn]
      exact σ.symm_apply_apply z
    have hidx_lt : (topSort hR).idxOf z < (topSort hR).length :=
      List.idxOf_lt_length_of_mem (mem_topSort hR z)
    have hidx_eq : (topSort hR)[(topSort hR).idxOf z]'hidx_lt = z :=
      List.getElem_idxOf hidx_lt
    exact ((topSort_nodup hR).getElem_inj_iff (i := (topSort hR).idxOf z) (j := (σ z).1)).mp
      (hidx_eq.trans heq.symm)
  rw [hget u, hget v]
  exact hσ huv

private lemma idxOf_filter_lt {α : Type*} [DecidableEq α] {L : List α} (P : α → Bool) {x y : α}
    (hx : x ∈ L) (hy : y ∈ L) (hPx : P x = true) (hPy : P y = true)
    (hlt : L.idxOf x < L.idxOf y) :
    (L.filter P).idxOf x < (L.filter P).idxOf y := by
  induction L with
  | nil => simp at hx
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      have hne : z ≠ y := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
      have hy' : y ∈ zs := (List.mem_cons.mp hy).resolve_left hne.symm
      rw [List.filter_cons_of_pos hPx, List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
      exact Nat.succ_pos _
    · by_cases hzy : z = y
      · subst hzy
        have hpos : 0 < (z :: zs).idxOf x := by
          rw [List.idxOf_cons_ne _ hzx]; exact Nat.succ_pos _
        rw [List.idxOf_cons_self] at hlt
        omega
      · have hx' : x ∈ zs := (List.mem_cons.mp hx).resolve_left (Ne.symm hzx)
        have hy' : y ∈ zs := (List.mem_cons.mp hy).resolve_left (Ne.symm hzy)
        have hlt' : zs.idxOf x < zs.idxOf y := by
          rw [List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy] at hlt
          omega
        by_cases hPz : P z = true
        · rw [List.filter_cons_of_pos hPz, List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy]
          exact Nat.succ_lt_succ (ih hx' hy' hlt')
        · have hPz' : P z = false := Bool.eq_false_iff.mpr hPz
          rw [List.filter_cons_of_neg (by simp [hPz'])]
          exact ih hx' hy' hlt'

private lemma filter_eq_two_of_idxOf {β : Type*} [DecidableEq β] {L : List β} (hnodup : L.Nodup)
    (P : β → Bool) {p₀ p₁ : β}
    (hp₀ : p₀ ∈ L) (hp₁ : p₁ ∈ L)
    (h01 : L.idxOf p₀ < L.idxOf p₁)
    (hiff : ∀ p : β, p ∈ L → (P p = true ↔ p = p₀ ∨ p = p₁)) :
    L.filter P = [p₀, p₁] := by
  have hmem_f : ∀ p : β, p ∈ L.filter P ↔ p ∈ [p₀, p₁] := fun p ↦ by
    rw [List.mem_filter]
    constructor
    · rintro ⟨hpL, hPp⟩
      simpa using (hiff p hpL).mp hPp
    · intro hp2
      have hpeq : p = p₀ ∨ p = p₁ := by simpa using hp2
      have hpL : p ∈ L := by rcases hpeq with rfl | rfl <;> assumption
      exact ⟨hpL, (hiff p hpL).mpr hpeq⟩
  have hP0 : P p₀ = true := (hiff p₀ hp₀).mpr (.inl rfl)
  have hP1 : P p₁ = true := (hiff p₁ hp₁).mpr (.inr rfl)
  have hf01 : (L.filter P).idxOf p₀ < (L.filter P).idxOf p₁ :=
    idxOf_filter_lt P hp₀ hp₁ hP0 hP1 h01
  have hnodup2 : ([p₀, p₁] : List β).Nodup :=
    List.nodup_cons.mpr ⟨fun h ↦ by
      rw [List.mem_singleton] at h; rw [h] at h01; exact Nat.lt_irrefl _ h01,
      List.nodup_singleton p₁⟩
  have hperm : (L.filter P).Perm [p₀, p₁] :=
    (List.perm_ext_iff_of_nodup (hnodup.filter P) hnodup2).mpr hmem_f
  have hlen : (L.filter P).length = 2 := by rw [hperm.length_eq]; rfl
  have hf1_lt : (L.filter P).idxOf p₁ < 2 := by
    rw [← hlen]; exact List.idxOf_lt_length_of_mem ((hmem_f p₁).mpr (by simp))
  have hi0 : (L.filter P).idxOf p₀ = 0 := by omega
  have hi1 : (L.filter P).idxOf p₁ = 1 := by omega
  refine List.ext_getElem (by rw [hlen]; rfl) fun idx hidx1 hidx2 ↦ ?_
  have hg : ∀ (z : β) (hz : z ∈ L.filter P),
      (L.filter P)[(L.filter P).idxOf z]'(List.idxOf_lt_length_of_mem hz) = z := fun z hz ↦
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hz)
  rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
  · have h := hg p₀ ((hmem_f p₀).mpr (by simp)); simpa [hi0] using h
  · have h := hg p₁ ((hmem_f p₁).mpr (by simp)); simpa [hi1] using h

private lemma filter_eq_four_of_idxOf {β : Type*} [DecidableEq β] {L : List β} (hnodup : L.Nodup)
    (P : β → Bool) {p₀ p₁ p₂ p₃ : β}
    (hp₀ : p₀ ∈ L) (hp₁ : p₁ ∈ L) (hp₂ : p₂ ∈ L) (hp₃ : p₃ ∈ L)
    (h01 : L.idxOf p₀ < L.idxOf p₁) (h12 : L.idxOf p₁ < L.idxOf p₂)
    (h23 : L.idxOf p₂ < L.idxOf p₃)
    (hiff : ∀ p : β, p ∈ L → (P p = true ↔ p = p₀ ∨ p = p₁ ∨ p = p₂ ∨ p = p₃)) :
    L.filter P = [p₀, p₁, p₂, p₃] := by
  have hmem_f : ∀ p : β, p ∈ L.filter P ↔ p ∈ [p₀, p₁, p₂, p₃] := fun p ↦ by
    rw [List.mem_filter]
    constructor
    · rintro ⟨hpL, hPp⟩
      simpa using (hiff p hpL).mp hPp
    · intro hp4
      have hpeq : p = p₀ ∨ p = p₁ ∨ p = p₂ ∨ p = p₃ := by simpa using hp4
      have hpL : p ∈ L := by rcases hpeq with rfl | rfl | rfl | rfl <;> assumption
      exact ⟨hpL, (hiff p hpL).mpr hpeq⟩
  have hP0 : P p₀ = true := (hiff p₀ hp₀).mpr (.inl rfl)
  have hP1 : P p₁ = true := (hiff p₁ hp₁).mpr (.inr (.inl rfl))
  have hP2 : P p₂ = true := (hiff p₂ hp₂).mpr (.inr (.inr (.inl rfl)))
  have hP3 : P p₃ = true := (hiff p₃ hp₃).mpr (.inr (.inr (.inr rfl)))
  have hf01 : (L.filter P).idxOf p₀ < (L.filter P).idxOf p₁ :=
    idxOf_filter_lt P hp₀ hp₁ hP0 hP1 h01
  have hf12 : (L.filter P).idxOf p₁ < (L.filter P).idxOf p₂ :=
    idxOf_filter_lt P hp₁ hp₂ hP1 hP2 h12
  have hf23 : (L.filter P).idxOf p₂ < (L.filter P).idxOf p₃ :=
    idxOf_filter_lt P hp₂ hp₃ hP2 hP3 h23
  have hnodup4 : ([p₀, p₁, p₂, p₃] : List β).Nodup := by
    have h02 : L.idxOf p₀ < L.idxOf p₂ := h01.trans h12
    have h03 : L.idxOf p₀ < L.idxOf p₃ := h02.trans h23
    have h13 : L.idxOf p₁ < L.idxOf p₃ := h12.trans h23
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_singleton p₃⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact Nat.lt_irrefl _ h01
      · exact Nat.lt_irrefl _ h02
      · exact Nat.lt_irrefl _ h03
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl)
      · exact Nat.lt_irrefl _ h12
      · exact Nat.lt_irrefl _ h13
    · simp only [List.mem_singleton]
      rintro rfl
      exact Nat.lt_irrefl _ h23
  have hperm : (L.filter P).Perm [p₀, p₁, p₂, p₃] :=
    (List.perm_ext_iff_of_nodup (hnodup.filter P) hnodup4).mpr hmem_f
  have hlen : (L.filter P).length = 4 := by rw [hperm.length_eq]; rfl
  have hf3_lt : (L.filter P).idxOf p₃ < 4 := by
    rw [← hlen]; exact List.idxOf_lt_length_of_mem ((hmem_f p₃).mpr (by simp))
  have hi0 : (L.filter P).idxOf p₀ = 0 := by omega
  have hi1 : (L.filter P).idxOf p₁ = 1 := by omega
  have hi2 : (L.filter P).idxOf p₂ = 2 := by omega
  have hi3 : (L.filter P).idxOf p₃ = 3 := by omega
  refine List.ext_getElem (by rw [hlen]; rfl) fun idx hidx1 hidx2 ↦ ?_
  have hg : ∀ (z : β) (hz : z ∈ L.filter P),
      (L.filter P)[(L.filter P).idxOf z]'(List.idxOf_lt_length_of_mem hz) = z := fun z hz ↦
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hz)
  rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl
  · have h := hg p₀ ((hmem_f p₀).mpr (by simp))
    simpa [hi0] using h
  · have h := hg p₁ ((hmem_f p₁).mpr (by simp))
    simpa [hi1] using h
  · have h := hg p₂ ((hmem_f p₂).mpr (by simp))
    simpa [hi2] using h
  · have h := hg p₃ ((hmem_f p₃).mpr (by simp))
    simpa [hi3] using h

private lemma isAcyclic_doubled_with_jump {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v)
    (hr : ReflTransGen D.Adj u v) :
    let Γ₀ : Digraph (V × Bool) :=
      ⟨fun p q ↦
        (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true) ∨
        (p.2 = false ∧ q.2 = false ∧ D.Adj p.1 q.1) ∨
        (p.2 = false ∧ q.2 = true ∧ D.Adj q.1 p.1) ∨
        (p.2 = true ∧ q.2 = true ∧ D.Adj p.1 q.1)⟩
    (Γ₀ ⊔ ⟨fun p q ↦ p = (u, true) ∧ q = (v, false)⟩).IsAcyclic := by
  intro Γ₀
  have hΓ₀_acyc : Γ₀.IsAcyclic := by
    have hreach : ∀ {p q : V × Bool}, TransGen Γ₀.Adj p q →
        (p.2 = false ∧ q.2 = false ∧ TransGen D.Adj p.1 q.1) ∨
        (p.2 = true ∧ q.2 = true ∧ TransGen D.Adj p.1 q.1) ∨
        (p.2 = false ∧ q.2 = true) := by
      intro p q ht
      induction ht with
      | single h =>
        rcases h with ⟨_, hpf, hqt⟩ | ⟨hpf, hqf, hadj⟩ | ⟨hpf, hqt, _⟩ | ⟨hpt, hqt, hadj⟩
        · exact .inr (.inr ⟨hpf, hqt⟩)
        · exact .inl ⟨hpf, hqf, .single hadj⟩
        · exact .inr (.inr ⟨hpf, hqt⟩)
        · exact .inr (.inl ⟨hpt, hqt, .single hadj⟩)
      | @tail b c _ hbc ih =>
        rcases ih with ⟨hpf, hbf, hpb⟩ | ⟨hpt, hbt, hpb⟩ | ⟨hpf, hbt⟩
        · rcases hbc with ⟨_, _, hct⟩ | ⟨_, hcf, hadj⟩ | ⟨_, hct, _⟩ | ⟨hbt, _, _⟩
          · exact .inr (.inr ⟨hpf, hct⟩)
          · exact .inl ⟨hpf, hcf, hpb.tail hadj⟩
          · exact .inr (.inr ⟨hpf, hct⟩)
          · rw [hbf] at hbt; cases hbt
        · rcases hbc with ⟨_, hbf, _⟩ | ⟨hbf, _, _⟩ | ⟨hbf, _, _⟩ | ⟨_, hct, hadj⟩
          · rw [hbt] at hbf; cases hbf
          · rw [hbt] at hbf; cases hbf
          · rw [hbt] at hbf; cases hbf
          · exact .inr (.inl ⟨hpt, hct, hpb.tail hadj⟩)
        · rcases hbc with ⟨_, hbf, _⟩ | ⟨hbf, _, _⟩ | ⟨hbf, _, _⟩ | ⟨_, hct, _⟩
          · rw [hbt] at hbf; cases hbf
          · rw [hbt] at hbf; cases hbf
          · rw [hbt] at hbf; cases hbf
          · exact .inr (.inr ⟨hpf, hct⟩)
    intro p hp
    rcases hreach hp with ⟨_, _, hpp⟩ | ⟨_, _, hpp⟩ | ⟨hpf, hpt⟩
    · exact hD.isAcyclic p.1 hpp
    · exact hD.isAcyclic p.1 hpp
    · rw [hpf] at hpt; cases hpt
  refine isAcyclic_sup_single hΓ₀_acyc (u, true) (v, false) ?_
  intro hpath
  have hreach_cross : ∀ {p q : V × Bool}, ReflTransGen Γ₀.Adj p q →
      p.2 = false → q.2 = true →
      ∃ x y : V, ReflTransGen D.Adj p.1 y ∧ (y = x ∨ D.Adj x y) ∧ ReflTransGen D.Adj x q.1 := by
    intro p q ht
    induction ht with
    | refl => intro hf ht'; rw [hf] at ht'; cases ht'
    | @tail b c hpb hbc ih =>
      intro hpf hct
      rcases hbc with ⟨hbceq, hbf, _⟩ | ⟨_, hcf, _⟩ | ⟨hbf, _, hadj⟩ | ⟨hbt, _, hadj⟩
      · cases hb : b.2
        · refine ⟨b.1, b.1, ?_, .inl rfl, ?_⟩
          · have hleft : ∀ {r s : V × Bool}, ReflTransGen Γ₀.Adj r s → r.2 = false → s.2 = false →
                ReflTransGen D.Adj r.1 s.1 := by
              intro r s hrs hrf hsf
              induction hrs with
              | refl => exact .refl
              | @tail y z hry hyz ihy =>
                rcases hyz with ⟨_, _, hzt⟩ | ⟨hyf, _, hadj'⟩ | ⟨_, hzt, _⟩ | ⟨_, hzt, _⟩
                · rw [hsf] at hzt; cases hzt
                · exact (ihy hyf).tail hadj'
                · rw [hsf] at hzt; cases hzt
                · rw [hsf] at hzt; cases hzt
            exact hleft hpb hpf hb
          · rw [hbceq]
        · rw [hb] at hbf; cases hbf
      · rw [hct] at hcf; cases hcf
      · have hleft : ∀ {r s : V × Bool}, ReflTransGen Γ₀.Adj r s → r.2 = false → s.2 = false →
            ReflTransGen D.Adj r.1 s.1 := by
          intro r s hrs hrf hsf
          induction hrs with
          | refl => exact .refl
          | @tail y z hry hyz ihy =>
            rcases hyz with ⟨_, _, hzt⟩ | ⟨hyf, _, hadj'⟩ | ⟨_, hzt, _⟩ | ⟨_, hzt, _⟩
            · rw [hsf] at hzt; cases hzt
            · exact (ihy hyf).tail hadj'
            · rw [hsf] at hzt; cases hzt
            · rw [hsf] at hzt; cases hzt
        exact ⟨c.1, b.1, hleft hpb hpf hbf, .inr hadj, .refl⟩
      · obtain ⟨x, y, hpy, hyx, hxb⟩ := ih hpf hbt
        exact ⟨x, y, hpy, hyx, hxb.tail hadj⟩
  obtain ⟨x, y, hvy, hyx, hxu⟩ := hreach_cross hpath rfl rfl
  rcases hyx with rfl | hxy
  · have hvu : ReflTransGen D.Adj v u := hvy.trans hxu
    have h1 : TransGen D.Adj u u := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with rfl | htu
      · exact absurd rfl hne
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hvu with heq | htv
        · subst heq; exact htu
        · exact htu.trans htv
    exact hD.isAcyclic u h1
  · have huv_not_adj : ¬ D.Adj u v := fun h ↦ huv (hD.1.adj_of_adj h)
    have hr_len : ∃ p₂ : TauCeti.ArrowWalk D.AdjHom u v, 2 ≤ p₂.length := by
      obtain ⟨p₂⟩ := arrowWalk_of_reflTransGen hr
      rcases Nat.lt_trichotomy p₂.length 1 with h0 | h1 | hge2
      · have hp0 : p₂.length = 0 := by omega
        cases p₂ with
        | nil => exact absurd rfl hne
        | cons _ _ => simp [TauCeti.ArrowWalk.length] at hp0
      · cases p₂ with
        | nil => simp [TauCeti.ArrowWalk.length] at h1
        | cons p' e =>
          cases p' with
          | nil => exact absurd e.down huv_not_adj
          | cons _ _ => simp [TauCeti.ArrowWalk.length] at h1
      · exact ⟨p₂, hge2⟩
    obtain ⟨p₁⟩ := arrowWalk_of_reflTransGen hxu
    obtain ⟨p₂, hp₂⟩ := hr_len
    obtain ⟨p₃⟩ := arrowWalk_of_reflTransGen hvy
    let w : TauCeti.ArrowWalk D.AdjHom x y :=
      TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp p₁ p₂) p₃
    let n₁ : ℕ := p₁.length
    let n₂ : ℕ := p₂.length
    let n₃ : ℕ := p₃.length
    have hw_len : @Quiver.Path.length V ⟨D.AdjHom⟩ x y w = n₁ + n₂ + n₃ := by
      change @Quiver.Path.length V ⟨D.AdjHom⟩ x y
        (@Quiver.Path.comp V ⟨D.AdjHom⟩ x v y
          (@Quiver.Path.comp V ⟨D.AdjHom⟩ x u v p₁ p₂) p₃) = n₁ + n₂ + n₃
      rw [@Quiver.Path.length_comp V ⟨D.AdjHom⟩, @Quiver.Path.length_comp V ⟨D.AdjHom⟩]
    have hwv_len : w.vertices.length = n₁ + n₂ + n₃ + 1 := by
      rw [@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ x y w, hw_len]
    have hlen_w : 3 ≤ w.length := by
      have hw_len' : w.length = n₁ + n₂ + n₃ := hw_len
      by_cases h13 : n₁ + n₃ = 0
      · have hp1_0 : p₁.length = 0 := by omega
        have hp3_0 : p₃.length = 0 := by omega
        have hxu_eq : x = u := by
          cases p₁ with
          | nil => rfl
          | cons _ _ => simp [TauCeti.ArrowWalk.length] at hp1_0
        have hvy_eq : v = y := by
          cases p₃ with
          | nil => rfl
          | cons _ _ => simp [TauCeti.ArrowWalk.length] at hp3_0
        subst hxu_eq hvy_eq
        exact absurd hxy huv_not_adj
      · omega
    have hidx_u : w.vertices[n₁]'(by rw [hwv_len]; omega) = u := by
      have hw' : w = @Quiver.Path.comp V ⟨D.AdjHom⟩ x u y p₁
          (@Quiver.Path.comp V ⟨D.AdjHom⟩ u v y p₂ p₃) :=
        @Quiver.Path.comp_assoc V ⟨D.AdjHom⟩ x u v y p₁ p₂ p₃
      have hp1_drop : (@Quiver.Path.vertices V ⟨D.AdjHom⟩ x u p₁).dropLast.length = n₁ := by
        rw [List.length_dropLast, @Quiver.Path.vertices_length V ⟨D.AdjHom⟩]
        rfl
      have hcomp_v : w.vertices =
          (@Quiver.Path.vertices V ⟨D.AdjHom⟩ x u p₁).dropLast ++
          (@Quiver.Path.vertices V ⟨D.AdjHom⟩ u y
            (@Quiver.Path.comp V ⟨D.AdjHom⟩ u v y p₂ p₃)) := by
        rw [hw']
        exact @Quiver.Path.vertices_comp V ⟨D.AdjHom⟩ x u y p₁ _
      have h0pos : 0 < (@Quiver.Path.vertices V ⟨D.AdjHom⟩ u y
          (@Quiver.Path.comp V ⟨D.AdjHom⟩ u v y p₂ p₃)).length := by
        rw [@Quiver.Path.vertices_length V ⟨D.AdjHom⟩]; omega
      simp_rw [hcomp_v]
      rw [List.getElem_append_right (by omega)]
      have hsub0 : n₁ - (@Quiver.Path.vertices V ⟨D.AdjHom⟩ x u p₁).dropLast.length = 0 := by
        omega
      simp only [hsub0]
      exact @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ u y _
    have hidx_v : w.vertices[n₁ + n₂]'(by rw [hwv_len]; omega) = v := by
      have hp12_len : @Quiver.Path.length V ⟨D.AdjHom⟩ x v
          (@Quiver.Path.comp V ⟨D.AdjHom⟩ x u v p₁ p₂) = n₁ + n₂ := by
        rw [@Quiver.Path.length_comp V ⟨D.AdjHom⟩]
      have hp12_drop : (@Quiver.Path.vertices V ⟨D.AdjHom⟩ x v
          (@Quiver.Path.comp V ⟨D.AdjHom⟩ x u v p₁ p₂)).dropLast.length = n₁ + n₂ := by
        rw [List.length_dropLast, @Quiver.Path.vertices_length V ⟨D.AdjHom⟩, hp12_len]
        omega
      have hcomp_v : w.vertices =
          (@Quiver.Path.vertices V ⟨D.AdjHom⟩ x v
            (@Quiver.Path.comp V ⟨D.AdjHom⟩ x u v p₁ p₂)).dropLast ++
          (@Quiver.Path.vertices V ⟨D.AdjHom⟩ v y p₃) :=
        @Quiver.Path.vertices_comp V ⟨D.AdjHom⟩ x v y _ p₃
      have h0pos : 0 < (@Quiver.Path.vertices V ⟨D.AdjHom⟩ v y p₃).length := by
        rw [@Quiver.Path.vertices_length V ⟨D.AdjHom⟩]; omega
      simp_rw [hcomp_v]
      rw [List.getElem_append_right (by omega)]
      have hsub0 : n₁ + n₂ - (@Quiver.Path.vertices V ⟨D.AdjHom⟩ x v
          (@Quiver.Path.comp V ⟨D.AdjHom⟩ x u v p₁ p₂)).dropLast.length = 0 := by
        omega
      simp only [hsub0]
      exact @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ v y p₃
    have hadj_uv : D.Adj u v := by
      have hadj := hD.isShortcutFree.adj_of_arrowWalk hD.isAcyclic w hlen_w hxy
        n₁ (n₁ + n₂) (by rw [hwv_len]; omega) (by rw [hwv_len]; omega) (by omega)
      rwa [hidx_u, hidx_v] at hadj
    exact huv_not_adj hadj_uv

private noncomputable def pairSepWord {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsSemiTransitiveOrientationOf G) (u v : V) : List V := by
  classical
  exact if _h : u ≠ v ∧ ¬ G.Adj u v then
    if _hr1 : ReflTransGen D.Adj u v then
      let Γ : Digraph (V × Bool) :=
        ⟨fun p q ↦
          (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true) ∨
          (p.2 = false ∧ q.2 = false ∧ D.Adj p.1 q.1) ∨
          (p.2 = false ∧ q.2 = true ∧ D.Adj q.1 p.1) ∨
          (p.2 = true ∧ q.2 = true ∧ D.Adj p.1 q.1)⟩ ⊔
        ⟨fun p q ↦ p = (u, true) ∧ q = (v, false)⟩
      let hΓ : Γ.IsAcyclic :=
        isAcyclic_doubled_with_jump hD (by tauto) (by tauto) ‹_›
      (topSort hΓ).map Prod.fst
    else if _hr2 : ReflTransGen D.Adj v u then
      let Γ : Digraph (V × Bool) :=
        ⟨fun p q ↦
          (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true) ∨
          (p.2 = false ∧ q.2 = false ∧ D.Adj p.1 q.1) ∨
          (p.2 = false ∧ q.2 = true ∧ D.Adj q.1 p.1) ∨
          (p.2 = true ∧ q.2 = true ∧ D.Adj p.1 q.1)⟩ ⊔
        ⟨fun p q ↦ p = (v, true) ∧ q = (u, false)⟩
      let hΓ : Γ.IsAcyclic :=
        isAcyclic_doubled_with_jump hD (by tauto) (fun h ↦ ‹u ≠ v ∧ ¬ G.Adj u v›.2 h.symm) ‹_›
      (topSort hΓ).map Prod.fst
    else
      let hD1 : (D ⊔ ⟨fun x y ↦ x = v ∧ y = u⟩).IsAcyclic :=
        isAcyclic_sup_single hD.isAcyclic v u ‹_›
      let hD2 : (D ⊔ ⟨fun x y ↦ x = u ∧ y = v⟩).IsAcyclic :=
        isAcyclic_sup_single hD.isAcyclic u v ‹_›
      topSort hD1 ++ topSort hD2
  else []

private lemma pairSepWord_props {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsSemiTransitiveOrientationOf G) {u v : V} (hne : u ≠ v)
    (huv : ¬ G.Adj u v) :
    (∀ a b : V, D.Adj a b →
      ((pairSepWord hD u v).filter fun z ↦ decide (z = a ∨ z = b)) = [a, b, a, b]) ∧
    ¬ ((pairSepWord hD u v).filter fun z ↦ decide (z = u ∨ z = v)).IsChain (· ≠ ·) := by
  classical
  have hcond : u ≠ v ∧ ¬ G.Adj u v := ⟨hne, huv⟩
  have hdoubled : ∀ (x y : V) (hxy_ne : x ≠ y) (hxy : ¬ G.Adj x y)
      (hreach : ReflTransGen D.Adj x y),
      let Γ : Digraph (V × Bool) :=
        ⟨fun p q ↦
          (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true) ∨
          (p.2 = false ∧ q.2 = false ∧ D.Adj p.1 q.1) ∨
          (p.2 = false ∧ q.2 = true ∧ D.Adj q.1 p.1) ∨
          (p.2 = true ∧ q.2 = true ∧ D.Adj p.1 q.1)⟩ ⊔
        ⟨fun p q ↦ p = (x, true) ∧ q = (y, false)⟩
      let hΓ : Γ.IsAcyclic := isAcyclic_doubled_with_jump hD hxy_ne hxy hreach
      let W := (topSort hΓ).map Prod.fst
      (∀ a b : V, D.Adj a b → (W.filter fun z ↦ decide (z = a ∨ z = b)) = [a, b, a, b]) ∧
      (W.filter fun z ↦ decide (z = x ∨ z = y)) = [x, x, y, y] := by
    intro x y hxy_ne hxy hreach Γ hΓ W
    let L := topSort hΓ
    have hnodup : L.Nodup := topSort_nodup hΓ
    have hmem : ∀ p, p ∈ L := mem_topSort hΓ
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · have hab_ne : a ≠ b := hD.isAcyclic.isLoopless.ne_of_adj hab
      have h01 : L.idxOf (a, false) < L.idxOf (b, false) :=
        idxOf_topSort_lt hΓ (.inl (.inr (.inl ⟨rfl, rfl, hab⟩)))
      have h12 : L.idxOf (b, false) < L.idxOf (a, true) :=
        idxOf_topSort_lt hΓ (.inl (.inr (.inr (.inl ⟨rfl, rfl, hab⟩))))
      have h23 : L.idxOf (a, true) < L.idxOf (b, true) :=
        idxOf_topSort_lt hΓ (.inl (.inr (.inr (.inr ⟨rfl, rfl, hab⟩))))
      have hL : L.filter (fun p : V × Bool ↦ decide (p.1 = a ∨ p.1 = b)) =
          [(a, false), (b, false), (a, true), (b, true)] := by
        refine filter_eq_four_of_idxOf hnodup _ (hmem _) (hmem _) (hmem _) (hmem _) h01 h12 h23
          fun p _ ↦ ?_
        rcases p with ⟨z, _ | _⟩ <;>
          simp only [decide_eq_true_eq, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
            and_true, and_false, or_false, false_or]
      change (L.map Prod.fst).filter (fun z ↦ decide (z = a ∨ z = b)) = [a, b, a, b]
      rw [List.filter_map]
      have hcomp : (fun p : V × Bool ↦ decide (p.1 = a ∨ p.1 = b)) =
          ((fun z ↦ decide (z = a ∨ z = b)) ∘ Prod.fst) := rfl
      rw [← hcomp, hL]
      rfl
    · have h01 : L.idxOf (x, false) < L.idxOf (x, true) :=
        idxOf_topSort_lt hΓ (.inl (.inl ⟨rfl, rfl, rfl⟩))
      have h12 : L.idxOf (x, true) < L.idxOf (y, false) :=
        idxOf_topSort_lt hΓ (.inr ⟨rfl, rfl⟩)
      have h23 : L.idxOf (y, false) < L.idxOf (y, true) :=
        idxOf_topSort_lt hΓ (.inl (.inl ⟨rfl, rfl, rfl⟩))
      have hL : L.filter (fun p : V × Bool ↦ decide (p.1 = x ∨ p.1 = y)) =
          [(x, false), (x, true), (y, false), (y, true)] := by
        refine filter_eq_four_of_idxOf hnodup _ (hmem _) (hmem _) (hmem _) (hmem _) h01 h12 h23
          fun p _ ↦ ?_
        rcases p with ⟨z, _ | _⟩ <;>
          simp only [decide_eq_true_eq, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
            and_true, and_false, or_false, false_or]
      change (L.map Prod.fst).filter (fun z ↦ decide (z = x ∨ z = y)) = [x, x, y, y]
      rw [List.filter_map]
      have hcomp : (fun p : V × Bool ↦ decide (p.1 = x ∨ p.1 = y)) =
          ((fun z ↦ decide (z = x ∨ z = y)) ∘ Prod.fst) := rfl
      rw [← hcomp, hL]
      rfl
  unfold pairSepWord
  by_cases hcond' : u ≠ v ∧ ¬ G.Adj u v
  · rw [dite_eq_left_of_eq_true (eq_true hcond')]
    by_cases hr1 : ReflTransGen D.Adj u v
    · rw [dite_eq_left_of_eq_true (eq_true hr1)]
      obtain ⟨h1, h2⟩ := hdoubled u v hne huv hr1
      refine ⟨h1, ?_⟩
      rw [h2]
      intro hc
      exact hc.rel rfl
    · rw [dite_eq_right_of_eq_false (eq_false hr1)]
      by_cases hr2 : ReflTransGen D.Adj v u
      · rw [dite_eq_left_of_eq_true (eq_true hr2)]
        obtain ⟨h1, h2⟩ := hdoubled v u hne.symm (fun h ↦ huv h.symm) hr2
        refine ⟨h1, ?_⟩
        let hΓ₂ := isAcyclic_doubled_with_jump hD hne.symm (fun h ↦ huv h.symm) hr2
        have hfilt : ((topSort hΓ₂).map Prod.fst).filter (fun z ↦ decide (z = u ∨ z = v)) =
            ((topSort hΓ₂).map Prod.fst).filter (fun z ↦ decide (z = v ∨ z = u)) :=
          congrArg (List.filter · _) (funext fun z ↦ decide_eq_decide.mpr or_comm)
        rw [hfilt, h2]
        intro hc
        exact hc.rel rfl
      · rw [dite_eq_right_of_eq_false (eq_false hr2)]
        refine ⟨fun a b hab ↦ ?_, ?_⟩
        · have hab_ne : a ≠ b := hD.isAcyclic.isLoopless.ne_of_adj hab
          have hf1 : (topSort (isAcyclic_sup_single hD.isAcyclic v u hr1)).filter
              (fun z ↦ decide (z = a ∨ z = b)) = [a, b] := by
            refine filter_eq_two_of_idxOf (topSort_nodup _) _ (mem_topSort _ a) (mem_topSort _ b)
              (idxOf_topSort_lt _ (.inl hab)) fun p _ ↦ ?_
            simp only [decide_eq_true_eq]
          have hf2 : (topSort (isAcyclic_sup_single hD.isAcyclic u v hr2)).filter
              (fun z ↦ decide (z = a ∨ z = b)) = [a, b] := by
            refine filter_eq_two_of_idxOf (topSort_nodup _) _ (mem_topSort _ a) (mem_topSort _ b)
              (idxOf_topSort_lt _ (.inl hab)) fun p _ ↦ ?_
            simp only [decide_eq_true_eq]
          rw [List.filter_append, hf1, hf2]
          rfl
        · have hf1 : (topSort (isAcyclic_sup_single hD.isAcyclic v u hr1)).filter
              (fun z ↦ decide (z = u ∨ z = v)) = [v, u] := by
            refine filter_eq_two_of_idxOf (topSort_nodup _) _ (mem_topSort _ v) (mem_topSort _ u)
              (idxOf_topSort_lt _ (.inr ⟨rfl, rfl⟩)) fun p _ ↦ ?_
            simp only [decide_eq_true_eq]; tauto
          have hf2 : (topSort (isAcyclic_sup_single hD.isAcyclic u v hr2)).filter
              (fun z ↦ decide (z = u ∨ z = v)) = [u, v] := by
            refine filter_eq_two_of_idxOf (topSort_nodup _) _ (mem_topSort _ u) (mem_topSort _ v)
              (idxOf_topSort_lt _ (.inr ⟨rfl, rfl⟩)) fun p _ ↦ ?_
            simp only [decide_eq_true_eq]
          rw [List.filter_append, hf1, hf2]
          intro hc
          have hc' : [u, u].IsChain (· ≠ ·) := hc.infix ⟨[v], [v], rfl⟩
          exact hc'.rel rfl
  · exact absurd hcond hcond'

private lemma isChain_flatten_of_abab {α : Type*} {a b : α} (hab : a ≠ b)
    (L : List (List α)) (hL : ∀ x ∈ L, x = [a, b] ∨ x = [a, b, a, b]) :
    L.flatten.IsChain (· ≠ ·) := by
  have h1 : ∀ x ∈ L, x ≠ [] ∧ x.IsChain (· ≠ ·) ∧ x.head? = some a ∧ x.getLast? = some b := by
    intro x hx
    rcases hL x hx with rfl | rfl
    · refine ⟨by simp, List.isChain_pair.mpr hab, rfl, rfl⟩
    · refine ⟨by simp, ?_, rfl, rfl⟩
      simp [List.isChain_cons_cons, hab, hab.symm]
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h1 x List.mem_cons_self
    have ih' := ih (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))
      (fun y hy ↦ h1 y (List.mem_cons_of_mem _ hy))
    rw [List.flatten_cons]
    refine hx.2.1.append ih' fun u hu v hv ↦ ?_
    have hu_some : x.getLast? = some u := Option.mem_def.mp hu
    have hu_eq : u = b := Option.some.inj (hu_some.symm.trans hx.2.2.2)
    cases xs with
    | nil => simp at hv
    | cons y ys =>
      have hy := h1 y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hv_eq : v = a := by
        rw [List.flatten_cons] at hv
        have hv_some : (y ++ ys.flatten).head? = some v := Option.mem_def.mp hv
        have hhd : (y ++ ys.flatten).head? = some a := by
          rw [List.head?_append_of_ne_nil _ hy.1, hy.2.2.1]
        exact Option.some.inj (hv_some.symm.trans hhd)
      rw [hu_eq, hv_eq]
      exact hab.symm

/-- **Halldórsson–Kitaev–Pyatkin (backward direction)**: every finite graph admitting a
semi-transitive orientation is word-representable. -/
theorem SemiTransitivelyOrientable.isWordRepresentable {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.SemiTransitivelyOrientable) : G.IsWordRepresentable := by
  classical
  cases nonempty_fintype V
  obtain ⟨D, hD⟩ := hG
  let base := topSort hD.isAcyclic ++ topSort hD.isAcyclic
  let nonEdges := (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  let parts := nonEdges.toList.map fun p ↦ pairSepWord hD p.1 p.2
  let w := base ++ parts.flatten
  have hw_rep : G.WordRepresents w := by
    refine ⟨fun v ↦ List.mem_append_left _ (List.mem_append_left _ (mem_topSort hD.isAcyclic v)),
      fun a b hab_ne ↦ ?_⟩
    constructor
    · intro hab
      have hdir : D.Adj a b ∨ D.Adj b a := hD.1.adj_or_adj_of_adj hab
      suffices ∀ {x y : V}, D.Adj x y → w.AlternatesIn x y by
        rcases hdir with h | h
        · exact this h
        · exact (this h).symm
      intro x y hxy
      have hxy_ne : x ≠ y := hD.isAcyclic.isLoopless.ne_of_adj hxy
      let p : V → Bool := fun z ↦ decide (z = x ∨ z = y)
      have hbase : base.filter p = [x, y, x, y] := by
        have hf : (topSort hD.isAcyclic).filter p = [x, y] := by
          refine filter_eq_two_of_idxOf (topSort_nodup _) _ (mem_topSort _ x) (mem_topSort _ y)
            (idxOf_topSort_lt _ hxy) fun z _ ↦ ?_
          simp only [p, decide_eq_true_eq]
        rw [List.filter_append, hf]
        rfl
      rw [List.alternatesIn_iff_filter]
      change 2 ≤ (w.filter p).length ∧ (w.filter p).IsChain (· ≠ ·)
      rw [List.filter_append, List.filter_flatten]
      let blocks : List (List V) := (base.filter p) :: (parts.map (List.filter p))
      have hblocks : (base.filter p) ++ (parts.map (List.filter p)).flatten = blocks.flatten := rfl
      refine ⟨?_, ?_⟩
      · rw [List.length_append, List.length_flatten, hbase]
        simp only [List.length_cons, List.length_nil]
        omega
      · rw [hblocks]
        refine isChain_flatten_of_abab hxy_ne blocks fun bl hbl ↦ ?_
        rcases List.mem_cons.mp hbl with rfl | hbl'
        · exact .inr hbase
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hbl'
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          have hr_mem : r ∈ nonEdges := Finset.mem_toList.mp hr
          have hr_prop := (Finset.mem_filter.mp hr_mem).2
          exact .inr ((pairSepWord_props hD hr_prop.1 hr_prop.2).1 x y hxy)
    · intro halt
      by_contra hnot
      have hp_mem : (a, b) ∈ nonEdges :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_ne, hnot⟩
      have hpart_mem : pairSepWord hD a b ∈ parts :=
        List.mem_map.mpr ⟨(a, b), Finset.mem_toList.mpr hp_mem, rfl⟩
      let q : V → Bool := fun z ↦ decide (z = a ∨ z = b)
      have hsub : (pairSepWord hD a b).filter q <:+: w.filter q := by
        obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hpart_mem
        have hinf : (pairSepWord hD a b).filter q <:+:
            (parts.map (List.filter q)).flatten := by
          rw [hl, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
          exact ⟨(l₁.map (List.filter q)).flatten, (l₂.map (List.filter q)).flatten, by
            simp [List.append_assoc]⟩
        obtain ⟨u₁, u₂, hu⟩ := hinf
        refine ⟨base.filter q ++ u₁, u₂, ?_⟩
        have hw_filt : w.filter q = base.filter q ++ (parts.map (List.filter q)).flatten := by
          change (base ++ parts.flatten).filter q = _
          rw [List.filter_append, List.filter_flatten]
        rw [hw_filt, ← hu]
        simp only [List.append_assoc]
      rw [List.alternatesIn_iff_filter] at halt
      exact (pairSepWord_props hD hab_ne hnot).2 (halt.2.infix hsub)
  exact (G.isWordRepresentable_iff_exists_wordRepresents).mpr ⟨w, hw_rep⟩

/-- **Halldórsson–Kitaev–Pyatkin characterization theorem**: a finite simple graph is
word-representable if and only if it admits a semi-transitive orientation. -/
theorem isWordRepresentable_iff_semiTransitivelyOrientable {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsWordRepresentable ↔ G.SemiTransitivelyOrientable :=
  ⟨IsWordRepresentable.semiTransitivelyOrientable,
    SemiTransitivelyOrientable.isWordRepresentable⟩

end OrientationToWordRep

section CorollariesAndBenchmarks

/-- The line graph of any finite complete bipartite graph `completeBipartiteGraph α β` is
word-representable. -/
theorem completeBipartiteGraph_lineGraph_isWordRepresentable (α β : Type*) [Finite α] [Finite β] :
    (completeBipartiteGraph α β).lineGraph.IsWordRepresentable :=
  (semiTransitivelyOrientable_completeBipartiteGraph_lineGraph α β).isWordRepresentable

/-- Every finite cycle graph `cycleGraph n` is word-representable. -/
theorem cycleGraph_isWordRepresentable (n : ℕ) : (cycleGraph n).IsWordRepresentable := by
  by_cases hn : n ≤ 3
  · cases n with
    | zero => exact isWordRepresentable_bot
    | succ k =>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [cycleGraph_one_eq_bot]; exact isWordRepresentable_bot
      · rw [cycleGraph_two_eq_top]; exact isWordRepresentable_top
      · rw [cycleGraph_eq_top_iff.mpr (by omega)]; exact isWordRepresentable_top
  · have hn4 : 4 ≤ n := Nat.lt_of_not_ge hn
    refine SemiTransitivelyOrientable.isWordRepresentable ?_
    let D : Digraph (Fin n) :=
      ⟨fun u v ↦
        (u.1 + 1 = v.1 ∧ v.1 ≤ n - 2) ∨
        (u.1 = 0 ∧ v.1 = n - 1) ∨
        (u.1 = n - 1 ∧ v.1 = n - 2)⟩
    have hcycle_adj : ∀ u v : Fin n,
        (cycleGraph n).Adj u v ↔
          (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨
            (u.1 = 0 ∧ v.1 = n - 1) ∨ (u.1 = n - 1 ∧ v.1 = 0)) := by
      intro u v
      rw [cycleGraph_adj']
      rcases u with ⟨u, hu⟩
      rcases v with ⟨v, hv⟩
      simp only [Fin.val_sub]
      have hmod1 : (n - v + u) % n = if v ≤ u then u - v else n - v + u := by
        split_ifs with hvu
        · have heq : n - v + u = n + (u - v) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (n - u + v) % n = if u ≤ v then v - u else n - u + v := by
        split_ifs with huv
        · have heq : n - u + v = n + (v - u) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, hmod2]
      split_ifs <;> omega
    refine ⟨D, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro u v huv hvu
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hvu with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
      rw [hcycle_adj]
      constructor
      · rintro ⟨_, hor⟩
        rcases hor with (⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact .inl h1
        · exact .inr (.inr (.inl ⟨h1, h2⟩))
        · exact .inr (.inl (by omega))
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨h2, h1⟩))
        · exact .inl (by omega)
      · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨Fin.ext_iff.ne.mpr (by omega), ?_⟩
          by_cases hv : v.1 ≤ n - 2
          · exact .inl (.inl ⟨h, hv⟩)
          · exact .inr (.inr (.inr ⟨by omega, by omega⟩))
        · refine ⟨Fin.ext_iff.ne.mpr (by omega), ?_⟩
          by_cases hu : u.1 ≤ n - 2
          · exact .inr (.inl ⟨h, hu⟩)
          · exact .inl (.inr (.inr ⟨by omega, by omega⟩))
        · exact ⟨Fin.ext_iff.ne.mpr (by omega), .inl (.inr (.inl ⟨h1, h2⟩))⟩
        · exact ⟨Fin.ext_iff.ne.mpr (by omega), .inr (.inr (.inl ⟨h2, h1⟩))⟩
    · let rank : Fin n → ℕ := fun x ↦
        if x.1 = n - 1 then n - 2 else if x.1 = n - 2 then n - 1 else x.1
      have hrank : ∀ {u v : Fin n}, D.Adj u v → rank u < rank v := by
        intro u v huv
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          dsimp [rank] <;> split_ifs <;> omega
      have htrans : ∀ {u v : Fin n}, TransGen D.Adj u v → rank u < rank v := by
        intro u v ht
        induction ht with
        | single h => exact hrank h
        | tail _ h ih => exact ih.trans (hrank h)
      exact fun v hv ↦ Nat.lt_irrefl _ (htrans hv)
    · intro k hk a hinj hchain hshort
      exfalso
      have hnot_sink : ∀ {u v : Fin n}, D.Adj u v → u.1 ≠ n - 2 := by
        rintro u v (⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
      have hnot_src : ∀ {u v : Fin n}, D.Adj u v → v.1 ≠ 0 := by
        rintro u v (⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩) <;> omega
      have hnot_mid_last : ∀ (idx : ℕ) (hidx : idx + 1 < k), (a ⟨idx, by omega⟩).1 ≠ n - 1 := by
        intro idx hidx heq
        have hstep := hchain idx hidx
        have hnext_sink : (a ⟨idx + 1, hidx⟩).1 = n - 2 := by
          rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · omega
          · omega
          · exact h2
        by_cases h2 : idx + 2 < k
        · exact hnot_sink (hchain (idx + 1) h2) (by simpa using hnext_sink)
        · have hidx_eq : idx = k - 2 := by omega
          subst hidx_eq
          have hlast : (⟨k - 2 + 1, hidx⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hlast] at hnext_sink
          rcases hshort with ⟨hs1, _⟩ | ⟨_, hs2⟩ | ⟨hs1, _⟩
          · have h0_eq : (a ⟨0, by omega⟩).1 = n - 3 := by omega
            have hstep0 := hchain 0 (by omega)
            have h01 : (⟨0 + 1, by omega⟩ : Fin k) = ⟨1, by omega⟩ := rfl
            rw [h01] at hstep0
            have h1_eq : (a ⟨1, by omega⟩).1 = n - 2 := by
              rcases hstep0 with ⟨h1a, _⟩ | ⟨h1a, _⟩ | ⟨h1a, _⟩ <;> omega
            exact hnot_sink (hchain 1 (by omega)) (by simpa using h1_eq)
          · omega
          · have hk2 : (⟨0, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ :=
              hinj (Fin.ext (by rw [hs1, heq]))
            have : (0 : ℕ) = k - 2 := congrArg Fin.val hk2
            omega
      have hinc : ∀ (idx : ℕ) (hidx : idx < k), (a ⟨idx, hidx⟩).1 = (a ⟨0, by omega⟩).1 + idx := by
        intro idx hidx
        induction idx with
        | zero => simp
        | succ m ih =>
          have hstep := hchain m hidx
          have hnm := hnot_mid_last m hidx
          have hns : (a ⟨m, by omega⟩).1 ≠ n - 2 := hnot_sink hstep
          have ih' := ih (by omega)
          rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · omega
          · exfalso
            have hnext_last : (a ⟨m + 1, hidx⟩).1 = n - 1 := by
              rcases hchain m hidx with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩ <;> omega
            by_cases hm2 : m + 2 < k
            · exact hnot_mid_last (m + 1) hm2 (by simpa using hnext_last)
            · have hm_eq : m = k - 2 := by omega
              subst hm_eq
              have hpre := hchain (k - 3) (by omega)
              have h0m : (⟨k - 3 + 1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [h0m] at hpre
              exact hnot_src hpre (by simpa using h1)
          · omega
      have hk1 := hinc (k - 1) (by omega)
      have hn0 : (a ⟨0, by omega⟩).1 ≠ n - 1 := hnot_mid_last 0 (by omega)
      rcases hshort with ⟨hs1, _⟩ | ⟨hs1, hs2⟩ | ⟨hs1, _⟩
      · omega
      · have hpre := hchain (k - 2) (by omega)
        have hlast : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hlast] at hpre
        rcases hpre with ⟨hp1, hp2⟩ | ⟨hp1, _⟩ | ⟨hp1, _⟩
        · omega
        · have hk2 : (⟨0, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ :=
            hinj (Fin.ext (by rw [hs1, hp1]))
          have : (0 : ℕ) = k - 2 := congrArg Fin.val hk2
          omega
        · omega
      · omega

end CorollariesAndBenchmarks

end SimpleGraph
