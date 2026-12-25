module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Semi-Transitive Orientations, 4-Cycle Rigidity, and Grid Line Graphs

This module develops the theory of shortcut-free and semi-transitive digraphs, semi-transitive
orientations of simple graphs, the Kitaev–Saito 4-cycle orientation forcing lemma, and the
semi-transitive orientability of line graphs of complete bipartite graphs via canonical grid
orientations on arbitrary universe-polymorphic vertex types:

1. **Shortcut-free digraphs (`Digraph.IsShortcutFree`)**:
   absence of non-transitive shortcuts across injective directed paths on `n ≥ 4` vertices
   (`a 0 → a 1 → ... → a (n - 1)` with `a 0 → a (n - 1)` forces `a i → a j` for `i < j`),
   closure under arc reversal (`Digraph.isShortcutFree_reverse_iff`), induced subdigraphs
   (`Digraph.IsShortcutFree.induce`), embeddings and isomorphisms
   (`Digraph.Iso.isShortcutFree_iff`),
   and chordal completion along `TauCeti.ArrowWalk`s in acyclic digraphs
   (`Digraph.IsShortcutFree.adj_of_arrowWalk`).
2. **Semi-transitive digraphs (`Digraph.IsSemiTransitive`)**:
   conjunction of directed acyclicity and shortcut-freeness (`D.IsAcyclic ∧ D.IsShortcutFree`),
   implying asymmetry (`Digraph.IsSemiTransitive.isOriented`) and looplessness
   (`Digraph.IsSemiTransitive.isLoopless`), together with closure under arc reversal, induced
   subdigraphs, and isomorphisms.
3. **Semi-transitive orientations (`Digraph.IsSemiTransitiveOrientationOf`,
   `SimpleGraph.SemiTransitivelyOrientable`)**:
   hereditary closure under graph embeddings
   (`SimpleGraph.SemiTransitivelyOrientable.of_embedding`),
   induced subgraph containment (`SimpleGraph.SemiTransitivelyOrientable.of_isIndContained`), and
   graph isomorphisms (`SimpleGraph.Iso.semiTransitivelyOrientable_iff`), together with
   semi-transitive orientability of edgeless (`⊥`) and complete (`⊤`) graphs on arbitrary vertex
   types via well-ordering.
4. **4-cycle orientation rigidity (`Digraph.IsSemiTransitive.adj_of_four_cycle`,
   `Digraph.IsSemiTransitiveOrientationOf.eq_of_four_cycle_of_not_iso_top`)**:
   in any semi-transitive orientation of a graph `G`, if `a → b → c` is a directed 2-path on a
   4-cycle `a - b - c - d - a` whose induced 4-vertex subgraph is not isomorphic to `K₄`
   (equivalently, `¬ G.Adj a c ∨ ¬ G.Adj b d`), then the remaining two cycle edges are uniquely
   oriented as `a → d` and `d → c`.
5. **Line graphs of complete bipartite graphs and grid orientations**:
   explicit graph isomorphism `SimpleGraph.completeBipartiteGraphLineGraphIso` identifying
   `(completeBipartiteGraph α β).lineGraph` with the Cartesian box product
   `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)`, the canonical monotonic grid orientation
   `Digraph.gridOrientation`, and universal semi-transitive orientability
   `SimpleGraph.semiTransitivelyOrientable_completeBipartiteGraph_lineGraph` for arbitrary types
   `α` and `β`.

## Main declarations

- `Digraph.IsShortcutFree`, `Digraph.isShortcutFree_def`, `Digraph.isShortcutFree_iff`,
  `Digraph.isShortcutFree_bot`, `Digraph.isShortcutFree_of_isEmpty`,
  `Digraph.isShortcutFree_reverse_iff`, `Digraph.IsShortcutFree.reverse`,
  `Digraph.IsShortcutFree.induce`, `Digraph.Iso.isShortcutFree_iff`,
  `Digraph.IsShortcutFree.adj_of_arrowWalk`
- `Digraph.IsSemiTransitive`, `Digraph.isSemiTransitive_def`, `Digraph.isSemiTransitive_iff`,
  `Digraph.IsSemiTransitive.isAcyclic`, `Digraph.IsSemiTransitive.isShortcutFree`,
  `Digraph.IsSemiTransitive.isOriented`, `Digraph.IsSemiTransitive.isLoopless`,
  `Digraph.isSemiTransitive_bot`, `Digraph.isSemiTransitive_of_isEmpty`,
  `Digraph.isSemiTransitive_reverse_iff`, `Digraph.IsSemiTransitive.reverse`,
  `Digraph.IsSemiTransitive.induce`, `Digraph.Iso.isSemiTransitive_iff`
- `Digraph.IsSemiTransitiveOrientationOf`, `Digraph.isSemiTransitiveOrientationOf_def`,
  `Digraph.isSemiTransitiveOrientationOf_iff`,
  `Digraph.IsSemiTransitiveOrientationOf.isOrientationOf`,
  `Digraph.IsSemiTransitiveOrientationOf.isSemiTransitive`,
  `Digraph.IsSemiTransitiveOrientationOf.isAcyclic`,
  `Digraph.IsSemiTransitiveOrientationOf.isShortcutFree`,
  `Digraph.IsSemiTransitiveOrientationOf.induce`,
  `Digraph.isSemiTransitiveOrientationOf_reverse_iff`,
  `SimpleGraph.SemiTransitivelyOrientable`, `SimpleGraph.semiTransitivelyOrientable_def`,
  `SimpleGraph.semiTransitivelyOrientable_iff`,
  `SimpleGraph.SemiTransitivelyOrientable.of_embedding`,
  `SimpleGraph.SemiTransitivelyOrientable.of_isIndContained`,
  `SimpleGraph.Iso.semiTransitivelyOrientable_iff`,
  `SimpleGraph.semiTransitivelyOrientable_bot`, `SimpleGraph.semiTransitivelyOrientable_top`
- `Digraph.IsSemiTransitive.adj_of_four_cycle`,
  `Digraph.IsSemiTransitiveOrientationOf.eq_of_four_cycle`,
  `SimpleGraph.not_isIso_top_fin_four_iff`,
  `Digraph.IsSemiTransitiveOrientationOf.eq_of_four_cycle_of_not_iso_top`
- `SimpleGraph.completeBipartiteGraphLineGraphIso`,
  `SimpleGraph.completeBipartiteGraphLineGraphIso_symm_apply`,
  `Digraph.gridOrientation`, `Digraph.gridOrientation_isSemiTransitiveOrientationOf`,
  `SimpleGraph.semiTransitivelyOrientable_boxProd_top`,
  `SimpleGraph.semiTransitivelyOrientable_completeBipartiteGraph_lineGraph`,
  `SimpleGraph.exists_fin_two_prod_semiTransitivelyOrientable_and_not_isSemiTransitive`

## Source correspondence

- Semi-transitive digraphs and orientations: Halldórsson, Kitaev, and Pyatkin (2011, 2016),
  characterizing word-representable graphs via acyclic shortcut-free orientations.
- Unique semi-transitive orientation of 4-cycles: Kitaev and Saito (2020), 4-cycle orientation
  forcing lemma for non-$K_4$ 4-cycles.
- Line graphs of complete bipartite graphs: canonical isomorphism
  $L(K_{\alpha,\beta}) \simeq K_\alpha \square K_\beta$ and monotonic grid orientation.
-/

@[expose] public section

open Function Relation

namespace Digraph

/-! ### 1. Shortcut-Free Digraphs -/

section ShortcutFree

variable {V : Type*}

/-- A digraph `D` is *shortcut-free* if whenever `a : Fin n → V` (`n ≥ 4`) is an injective
directed path `a 0 → a 1 → ... → a (n - 1)` together with the shortcut arc `a 0 → a (n - 1)`,
every forward pair `i < j` is joined by an arc `D.Adj (a i) (a j)`. -/
def IsShortcutFree (D : Digraph V) : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (a : Fin n → V),
    Function.Injective a →
    (∀ (i : ℕ) (hi : i + 1 < n), D.Adj (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩)) →
    D.Adj (a ⟨0, by omega⟩) (a ⟨n - 1, by omega⟩) →
    ∀ i j : Fin n, i < j → D.Adj (a i) (a j)

/-- Definitional unfolding of `Digraph.IsShortcutFree`. -/
lemma isShortcutFree_def (D : Digraph V) :
    D.IsShortcutFree =
      ∀ (n : ℕ) (hn : 4 ≤ n) (a : Fin n → V),
        Function.Injective a →
        (∀ (i : ℕ) (hi : i + 1 < n), D.Adj (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩)) →
        D.Adj (a ⟨0, by omega⟩) (a ⟨n - 1, by omega⟩) →
        ∀ i j : Fin n, i < j → D.Adj (a i) (a j) := rfl

/-- Characterization of `Digraph.IsShortcutFree`. -/
@[grind =] theorem isShortcutFree_iff {D : Digraph V} :
    D.IsShortcutFree ↔
      ∀ (n : ℕ) (hn : 4 ≤ n) (a : Fin n → V),
        Function.Injective a →
        (∀ (i : ℕ) (hi : i + 1 < n), D.Adj (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩)) →
        D.Adj (a ⟨0, by omega⟩) (a ⟨n - 1, by omega⟩) →
        ∀ i j : Fin n, i < j → D.Adj (a i) (a j) := .rfl

/-- The empty digraph `⊥` is shortcut-free. -/
@[simp] theorem isShortcutFree_bot : (⊥ : Digraph V).IsShortcutFree :=
  fun _ hn _ _ hadj _ ↦ False.elim (hadj 0 (by omega))

/-- Every digraph on an empty vertex type is shortcut-free. -/
theorem isShortcutFree_of_isEmpty [IsEmpty V] (D : Digraph V) : D.IsShortcutFree :=
  fun _ hn a ↦ isEmptyElim (a ⟨0, by omega⟩)

/-- Helper showing that shortcut-freeness is preserved under arc reversal. -/
private theorem isShortcutFree_reverse_of {D : Digraph V} (h : D.IsShortcutFree) :
    D.reverse.IsShortcutFree := by
  intro n hn a hinj hchain hshort i j hij
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  let b : Fin n → V := fun k ↦ a ⟨n - 1 - k.1, by omega⟩
  have hinj_b : Injective b := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hval := hinj hxy
    simp only [Fin.mk.injEq] at hval ⊢
    omega
  have hchain_b : ∀ (k : ℕ) (hk : k + 1 < n), D.Adj (b ⟨k, by omega⟩) (b ⟨k + 1, hk⟩) := by
    intro k hk
    have hstep := hchain (n - 1 - (k + 1)) (by omega)
    have hk_eq : (⟨n - 1 - (k + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ := by
      simp only [Fin.mk.injEq]
      omega
    rw [hk_eq, reverse_adj] at hstep
    exact hstep
  have hshort_b : D.Adj (b ⟨0, by omega⟩) (b ⟨n - 1, by omega⟩) := by
    have h0 : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      simp only [Fin.mk.injEq]
      omega
    have h1 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
      simp only [Fin.mk.injEq]
      omega
    rw [reverse_adj] at hshort
    simpa only [b, h0, h1] using hshort
  have hij' : i < j := hij
  have hlt_b : (⟨n - 1 - j, by omega⟩ : Fin n) < ⟨n - 1 - i, by omega⟩ :=
    Nat.sub_lt_sub_left (by omega) hij'
  have hadj := h n hn b hinj_b hchain_b hshort_b
    ⟨n - 1 - j, by omega⟩ ⟨n - 1 - i, by omega⟩ hlt_b
  have hj_eq : (⟨n - 1 - (n - 1 - j), by omega⟩ : Fin n) = ⟨j, hj⟩ := by
    simp only [Fin.mk.injEq]
    omega
  have hi_eq : (⟨n - 1 - (n - 1 - i), by omega⟩ : Fin n) = ⟨i, hi⟩ := by
    simp only [Fin.mk.injEq]
    omega
  change D.Adj (b ⟨n - 1 - j, by omega⟩) (b ⟨n - 1 - i, by omega⟩) at hadj
  dsimp only [b] at hadj
  rw [hj_eq, hi_eq] at hadj
  exact hadj

/-- Arc reversal preserves and reflects shortcut-freeness. -/
@[simp] theorem isShortcutFree_reverse_iff {D : Digraph V} :
    D.reverse.IsShortcutFree ↔ D.IsShortcutFree :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using isShortcutFree_reverse_of h,
    isShortcutFree_reverse_of⟩

/-- The converse `D.reverse` of a shortcut-free digraph `D` is shortcut-free. -/
theorem IsShortcutFree.reverse {D : Digraph V} (h : D.IsShortcutFree) :
    D.reverse.IsShortcutFree :=
  isShortcutFree_reverse_iff.mpr h

/-- Every induced subdigraph `D.induce S` of a shortcut-free digraph `D` is shortcut-free. -/
theorem IsShortcutFree.induce {D : Digraph V} (h : D.IsShortcutFree) (S : Set V) :
    (D.induce S).IsShortcutFree := by
  intro n hn a hinj hchain hshort i j hij
  exact induce_adj.mpr <|
    h n hn (Subtype.val ∘ a) (Subtype.val_injective.comp hinj)
      (fun k hk ↦ induce_adj.mp (hchain k hk)) (induce_adj.mp hshort) i j hij

/-- Pulling back along a digraph embedding reflects shortcut-freeness from `E` to `D`. -/
theorem Embedding.isShortcutFree_of_codomain {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Embedding E) (hE : E.IsShortcutFree) : D.IsShortcutFree := by
  intro n hn a hinj hchain hshort i j hij
  exact φ.map_rel_iff.mp <|
    hE n hn (φ ∘ a) (φ.injective.comp hinj)
      (fun k hk ↦ φ.map_rel_iff.mpr (hchain k hk)) (φ.map_rel_iff.mpr hshort) i j hij

/-- Digraph isomorphisms preserve and reflect shortcut-freeness. -/
theorem Iso.isShortcutFree_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsShortcutFree ↔ E.IsShortcutFree :=
  ⟨fun h ↦ Embedding.isShortcutFree_of_codomain φ.symm.toRelEmbedding h,
    fun h ↦ Embedding.isShortcutFree_of_codomain φ.toRelEmbedding h⟩

/-- In an acyclic shortcut-free digraph `D`, if a directed walk `p` of length at least `3` from
`u` to `v` is accompanied by the shortcut arc `D.Adj u v`, then every pair of indices `i < j`
along `p.vertices` satisfies `D.Adj p.vertices[i] p.vertices[j]`. -/
theorem IsShortcutFree.adj_of_arrowWalk {D : Digraph V} (hsf : D.IsShortcutFree)
    (hacyc : D.IsAcyclic) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    (hlen : 3 ≤ p.length) (huv : D.Adj u v)
    (i j : ℕ) (hi : i < p.vertices.length) (hj : j < p.vertices.length) (hij : i < j) :
    D.Adj p.vertices[i] p.vertices[j] := by
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
  have hn : 4 ≤ p.vertices.length := by omega
  let a : Fin p.vertices.length → V := fun k ↦ p.vertices[k.1]'k.2
  have hnodup : p.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def p).mp (hacyc.isPath_arrowWalk p)
  have hinj : Injective a := List.nodup_iff_injective_getElem.mp hnodup
  have hchain : ∀ (k : ℕ) (hk : k + 1 < p.vertices.length),
      D.Adj (a ⟨k, by omega⟩) (a ⟨k + 1, hk⟩) :=
    List.isChain_iff_getElem.mp (isChain_vertices p)
  have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ u v p
  have h0 : a ⟨0, by omega⟩ = u := @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ u v p
  have hlast : a ⟨p.vertices.length - 1, by omega⟩ = v := by
    change p.vertices[p.vertices.length - 1]'(by omega) = v
    rw [← List.getLast_eq_getElem hne]
    exact @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ u v p hne
  have hshort : D.Adj (a ⟨0, by omega⟩) (a ⟨p.vertices.length - 1, by omega⟩) := by
    rw [h0, hlast]
    exact huv
  exact hsf p.vertices.length hn a hinj hchain hshort ⟨i, hi⟩ ⟨j, hj⟩ hij

end ShortcutFree

/-! ### 2. Semi-Transitive Digraphs -/

section SemiTransitive

variable {V : Type*}

/-- A digraph `D` is *semi-transitive* if it is both acyclic and shortcut-free. -/
def IsSemiTransitive (D : Digraph V) : Prop :=
  D.IsAcyclic ∧ D.IsShortcutFree

/-- Definitional unfolding of `Digraph.IsSemiTransitive`. -/
lemma isSemiTransitive_def (D : Digraph V) :
    D.IsSemiTransitive = (D.IsAcyclic ∧ D.IsShortcutFree) := rfl

/-- Characterization of `Digraph.IsSemiTransitive`. -/
@[grind =] theorem isSemiTransitive_iff {D : Digraph V} :
    D.IsSemiTransitive ↔ D.IsAcyclic ∧ D.IsShortcutFree := .rfl

/-- A semi-transitive digraph is acyclic. -/
theorem IsSemiTransitive.isAcyclic {D : Digraph V} (h : D.IsSemiTransitive) : D.IsAcyclic := h.1

/-- A semi-transitive digraph is shortcut-free. -/
theorem IsSemiTransitive.isShortcutFree {D : Digraph V} (h : D.IsSemiTransitive) :
    D.IsShortcutFree := h.2

/-- Every semi-transitive digraph is asymmetric (`IsOriented`). -/
theorem IsSemiTransitive.isOriented {D : Digraph V} (h : D.IsSemiTransitive) : D.IsOriented :=
  h.1.isOriented

/-- Every semi-transitive digraph is loopless (`IsLoopless`). -/
theorem IsSemiTransitive.isLoopless {D : Digraph V} (h : D.IsSemiTransitive) : D.IsLoopless :=
  h.1.isLoopless

/-- The empty digraph `⊥` is semi-transitive. -/
@[simp] theorem isSemiTransitive_bot : (⊥ : Digraph V).IsSemiTransitive :=
  ⟨isAcyclic_bot, isShortcutFree_bot⟩

/-- Every digraph on an empty vertex type is semi-transitive. -/
theorem isSemiTransitive_of_isEmpty [IsEmpty V] (D : Digraph V) : D.IsSemiTransitive :=
  ⟨isAcyclic_of_isEmpty D, isShortcutFree_of_isEmpty D⟩

/-- Arc reversal preserves and reflects semi-transitivity. -/
@[simp] theorem isSemiTransitive_reverse_iff {D : Digraph V} :
    D.reverse.IsSemiTransitive ↔ D.IsSemiTransitive := by
  simp only [isSemiTransitive_iff, isAcyclic_reverse_iff, isShortcutFree_reverse_iff]

/-- The converse `D.reverse` of a semi-transitive digraph `D` is semi-transitive. -/
theorem IsSemiTransitive.reverse {D : Digraph V} (h : D.IsSemiTransitive) :
    D.reverse.IsSemiTransitive :=
  isSemiTransitive_reverse_iff.mpr h

/-- Every induced subdigraph `D.induce S` of a semi-transitive digraph `D` is semi-transitive. -/
theorem IsSemiTransitive.induce {D : Digraph V} (h : D.IsSemiTransitive) (S : Set V) :
    (D.induce S).IsSemiTransitive :=
  ⟨h.1.induce S, h.2.induce S⟩

/-- Digraph isomorphisms preserve and reflect semi-transitivity. -/
theorem Iso.isSemiTransitive_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsSemiTransitive ↔ E.IsSemiTransitive :=
  and_congr (Iso.isAcyclic_iff φ) (Iso.isShortcutFree_iff φ)

end SemiTransitive

/-! ### 3. Semi-Transitive Orientations of Simple Graphs -/

section SemiTransitiveOrientation

variable {V : Type*}

/-- A digraph `D` is a *semi-transitive orientation* of a simple graph `G` if `D` is an
orientation of `G` and `D` is semi-transitive. -/
def IsSemiTransitiveOrientationOf (D : Digraph V) (G : SimpleGraph V) : Prop :=
  D.IsOrientationOf G ∧ D.IsSemiTransitive

/-- Definitional unfolding of `Digraph.IsSemiTransitiveOrientationOf`. -/
lemma isSemiTransitiveOrientationOf_def (D : Digraph V) (G : SimpleGraph V) :
    D.IsSemiTransitiveOrientationOf G = (D.IsOrientationOf G ∧ D.IsSemiTransitive) := rfl

/-- Characterization of `Digraph.IsSemiTransitiveOrientationOf`. -/
@[grind =] theorem isSemiTransitiveOrientationOf_iff {D : Digraph V} {G : SimpleGraph V} :
    D.IsSemiTransitiveOrientationOf G ↔ D.IsOrientationOf G ∧ D.IsSemiTransitive := .rfl

/-- A semi-transitive orientation of `G` is an orientation of `G`. -/
theorem IsSemiTransitiveOrientationOf.isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsSemiTransitiveOrientationOf G) : D.IsOrientationOf G := h.1

/-- A semi-transitive orientation of `G` is a semi-transitive digraph. -/
theorem IsSemiTransitiveOrientationOf.isSemiTransitive {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsSemiTransitiveOrientationOf G) : D.IsSemiTransitive := h.2

/-- A semi-transitive orientation of `G` is acyclic. -/
theorem IsSemiTransitiveOrientationOf.isAcyclic {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsSemiTransitiveOrientationOf G) : D.IsAcyclic := h.2.1

/-- A semi-transitive orientation of `G` is shortcut-free. -/
theorem IsSemiTransitiveOrientationOf.isShortcutFree {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsSemiTransitiveOrientationOf G) : D.IsShortcutFree := h.2.2

/-- Restricting a semi-transitive orientation of `G` to `S` gives a semi-transitive orientation
of `G.induce S`. -/
theorem IsSemiTransitiveOrientationOf.induce {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsSemiTransitiveOrientationOf G) (S : Set V) :
    (D.induce S).IsSemiTransitiveOrientationOf (G.induce S) :=
  ⟨h.1.induce S, h.2.induce S⟩

/-- Arc reversal preserves and reflects being a semi-transitive orientation of `G`. -/
@[simp] theorem isSemiTransitiveOrientationOf_reverse_iff {D : Digraph V} {G : SimpleGraph V} :
    D.reverse.IsSemiTransitiveOrientationOf G ↔ D.IsSemiTransitiveOrientationOf G := by
  simp only [isSemiTransitiveOrientationOf_iff, isOrientationOf_reverse_iff,
    isSemiTransitive_reverse_iff]

/-- The converse `D.reverse` of a semi-transitive orientation of `G` is a semi-transitive
orientation of `G`. -/
theorem IsSemiTransitiveOrientationOf.reverse {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsSemiTransitiveOrientationOf G) : D.reverse.IsSemiTransitiveOrientationOf G :=
  isSemiTransitiveOrientationOf_reverse_iff.mpr h

/-- The unique semi-transitive orientation of the empty graph `⊥` is `⊥`. -/
@[simp] theorem isSemiTransitiveOrientationOf_bot_iff {D : Digraph V} :
    D.IsSemiTransitiveOrientationOf ⊥ ↔ D = ⊥ := by
  rw [isSemiTransitiveOrientationOf_iff, isOrientationOf_bot_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isSemiTransitive_bot⟩⟩

end SemiTransitiveOrientation

end Digraph

namespace SimpleGraph

section SemiTransitivelyOrientable

variable {V : Type*}

/-- A simple graph `G` is *semi-transitively orientable* if it admits at least one semi-transitive
orientation. -/
def SemiTransitivelyOrientable (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsSemiTransitiveOrientationOf G

/-- Definitional unfolding of `SimpleGraph.SemiTransitivelyOrientable`. -/
lemma semiTransitivelyOrientable_def (G : SimpleGraph V) :
    G.SemiTransitivelyOrientable = ∃ D : Digraph V, D.IsSemiTransitiveOrientationOf G := rfl

/-- Characterization of `SimpleGraph.SemiTransitivelyOrientable`. -/
@[grind =] theorem semiTransitivelyOrientable_iff {G : SimpleGraph V} :
    G.SemiTransitivelyOrientable ↔ ∃ D : Digraph V, D.IsSemiTransitiveOrientationOf G := .rfl

/-- Semi-transitive orientability is hereditary under graph embeddings (`H ↪g G`). -/
theorem SemiTransitivelyOrientable.of_embedding {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) (hG : G.SemiTransitivelyOrientable) :
    H.SemiTransitivelyOrientable := by
  obtain ⟨D, hD⟩ := hG
  let D' : Digraph W := ⟨fun x y ↦ D.Adj (f x) (f y)⟩
  let φ : D'.Embedding D := ⟨f.toEmbedding, .rfl⟩
  refine ⟨D', ⟨fun x y hxy hyx ↦ hD.1.isOriented hxy hyx, ?_⟩,
    Digraph.Hom.isAcyclic_of_codomain φ.toRelHom hD.isAcyclic,
    Digraph.Embedding.isShortcutFree_of_codomain φ hD.isShortcutFree⟩
  ext x y
  simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D']
  refine ⟨fun ⟨hne, hor⟩ ↦ f.map_rel_iff.mp ?_, fun hxy ↦ ⟨H.ne_of_adj hxy, ?_⟩⟩
  · rcases hor with hxy | hyx
    · exact hD.1.adj_of_adj hxy
    · exact (hD.1.adj_of_adj hyx).symm
  · exact hD.1.adj_or_adj_of_adj (f.map_rel_iff.mpr hxy)

/-- Semi-transitive orientability is hereditary under induced subgraph containment (`H ⊴ G`). -/
theorem SemiTransitivelyOrientable.of_isIndContained {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (hHG : H ⊴ G) (hG : G.SemiTransitivelyOrientable) :
    H.SemiTransitivelyOrientable := by
  obtain ⟨f⟩ := hHG
  exact SemiTransitivelyOrientable.of_embedding f hG

/-- Graph isomorphisms preserve and reflect semi-transitive orientability. -/
theorem Iso.semiTransitivelyOrientable_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.SemiTransitivelyOrientable ↔ H.SemiTransitivelyOrientable :=
  ⟨fun h ↦ SemiTransitivelyOrientable.of_embedding e.symm.toEmbedding h,
    fun h ↦ SemiTransitivelyOrientable.of_embedding e.toEmbedding h⟩

/-- Every edgeless graph `⊥` is semi-transitively orientable. -/
@[simp] theorem semiTransitivelyOrientable_bot : (⊥ : SimpleGraph V).SemiTransitivelyOrientable :=
  ⟨⊥, Digraph.isOrientationOf_bot_iff.mpr rfl, Digraph.isSemiTransitive_bot⟩

/-- Every complete graph `⊤` on an arbitrary vertex type is semi-transitively orientable. -/
@[simp] theorem semiTransitivelyOrientable_top :
    (⊤ : SimpleGraph V).SemiTransitivelyOrientable := by
  let D : Digraph V := ⟨WellOrderingRel⟩
  have horient : D.IsOrientationOf (⊤ : SimpleGraph V) := by
    refine ⟨fun u v huv hvu ↦ asymm huv hvu, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, top_adj, D]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    rcases trichotomous_of WellOrderingRel u v with huv | rfl | hvu
    · exact .inl huv
    · exact (hne rfl).elim
    · exact .inr hvu
  have hacyc : D.IsAcyclic := by
    have htrans : ∀ {u v : V}, TransGen WellOrderingRel u v → WellOrderingRel u v := by
      intro u v ht
      induction ht with
      | single hxy => exact hxy
      | tail _ hxy ih => exact IsTrans.trans _ _ _ ih hxy
    exact fun v hv ↦ irrefl v (htrans hv)
  have hsf : D.IsShortcutFree := by
    intro n hn a _ hchain _ i j hij
    have hmono : ∀ (p q : ℕ) (hpq : p < q) (hq : q < n),
        WellOrderingRel (a ⟨p, by omega⟩) (a ⟨q, hq⟩) := by
      intro p q hpq hq
      induction q with
      | zero => omega
      | succ q ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hpq with hlt | rfl
        · exact IsTrans.trans _ _ _ (ih hlt (by omega)) (hchain q hq)
        · exact hchain p hq
    exact hmono i.1 j.1 hij j.2
  exact ⟨D, horient, hacyc, hsf⟩

end SemiTransitivelyOrientable

end SimpleGraph

/-! ### 4. Unique Semi-Transitive Orientation of 4-Cycles -/

namespace Digraph

section FourCycle

variable {V : Type*}

/-- Four pairwise distinct elements define an injective map from `Fin 4`. -/
private lemma injective_fin4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Injective (![a, b, c, d] : Fin 4 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- **4-cycle orientation forcing in semi-transitive digraphs**: if `D` is semi-transitive,
`D.Adj a b`, `D.Adj b c`, `c` and `d` are joined in some direction, `d` and `a` are joined in
some direction, and at least one of the two diagonals `{a, c}` or `{b, d}` has no arc in either
direction, then `D.Adj a d` and `D.Adj d c`. -/
theorem IsSemiTransitive.adj_of_four_cycle {D : Digraph V} (h : D.IsSemiTransitive)
    {a b c d : V} (hab : D.Adj a b) (hbc : D.Adj b c)
    (hcd : D.Adj c d ∨ D.Adj d c) (hda : D.Adj d a ∨ D.Adj a d)
    (hdiag : ¬ (D.Adj a c ∨ D.Adj c a) ∨ ¬ (D.Adj b d ∨ D.Adj d b)) :
    D.Adj a d ∧ D.Adj d c := by
  by_cases hbd : b = d
  · subst hbd
    exact ⟨hab, hbc⟩
  have hab_ne : a ≠ b := h.isLoopless.ne_of_adj hab
  have hbc_ne : b ≠ c := h.isLoopless.ne_of_adj hbc
  have hac_ne : a ≠ c := by
    rintro rfl
    exact h.isOriented hab hbc
  have hcd_ne : c ≠ d :=
    hcd.elim h.isLoopless.ne_of_adj fun h' ↦ (h.isLoopless.ne_of_adj h').symm
  have had_ne : a ≠ d :=
    hda.elim (fun h' ↦ (h.isLoopless.ne_of_adj h').symm) h.isLoopless.ne_of_adj
  rcases hcd with hcd' | hdc <;> rcases hda with hda' | had
  · exact (h.isAcyclic a (((TransGen.single hab).tail hbc).tail hcd' |>.tail hda')).elim
  · let f : Fin 4 → V := ![a, b, c, d]
    have hinj : Injective f :=
      injective_fin4 hab_ne hac_ne had_ne hbc_ne hbd hcd_ne
    have hchain : ∀ (i : ℕ) (hi : i + 1 < 4), D.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hab
      · exact hbc
      · exact hcd'
    have hshort : D.Adj (f ⟨0, by omega⟩) (f ⟨4 - 1, by omega⟩) := by simpa [f] using had
    have hadj := h.isShortcutFree 4 (by omega) f hinj hchain hshort
    have hac : D.Adj a c := by simpa [f] using hadj ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    have hbd' : D.Adj b d := by simpa [f] using hadj ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide)
    exact (hdiag.elim (fun hn ↦ hn (.inl hac)) (fun hn ↦ hn (.inl hbd'))).elim
  · let f : Fin 4 → V := ![d, a, b, c]
    have hinj : Injective f :=
      injective_fin4 had_ne.symm (Ne.symm hbd) hcd_ne.symm hab_ne hac_ne hbc_ne
    have hchain : ∀ (i : ℕ) (hi : i + 1 < 4), D.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hda'
      · exact hab
      · exact hbc
    have hshort : D.Adj (f ⟨0, by omega⟩) (f ⟨4 - 1, by omega⟩) := by simpa [f] using hdc
    have hadj := h.isShortcutFree 4 (by omega) f hinj hchain hshort
    have hdb : D.Adj d b := by simpa [f] using hadj ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    have hac : D.Adj a c := by simpa [f] using hadj ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide)
    exact (hdiag.elim (fun hn ↦ hn (.inl hac)) (fun hn ↦ hn (.inr hdb))).elim
  · exact ⟨had, hdc⟩

/-- **4-cycle orientation forcing for semi-transitive orientations**: if `D` is a semi-transitive
orientation of `G` with `D.Adj a b`, `D.Adj b c`, `G.Adj c d`, `G.Adj d a`, and
`¬ G.Adj a c ∨ ¬ G.Adj b d`, then `D.Adj a d ∧ D.Adj d c`. -/
theorem IsSemiTransitiveOrientationOf.eq_of_four_cycle {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsSemiTransitiveOrientationOf G) {a b c d : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hdiag : ¬ G.Adj a c ∨ ¬ G.Adj b d) :
    D.Adj a d ∧ D.Adj d c := by
  have hdiag' : ¬ (D.Adj a c ∨ D.Adj c a) ∨ ¬ (D.Adj b d ∨ D.Adj d b) :=
    hdiag.imp
      (fun hn hor ↦ hn (hor.elim h.1.adj_of_adj fun hca ↦ (h.1.adj_of_adj hca).symm))
      (fun hn hor ↦ hn (hor.elim h.1.adj_of_adj fun hdb ↦ (h.1.adj_of_adj hdb).symm))
  exact h.isSemiTransitive.adj_of_four_cycle hab hbc
    (h.1.adj_or_adj_of_adj hcd) (h.1.adj_or_adj_of_adj hda) hdiag'

end FourCycle

end Digraph

namespace SimpleGraph

section FourCycleIso

variable {V : Type*}

/-- Four pairwise distinct vertices define an injective map from `Fin 4` into `{a, b, c, d}`. -/
private lemma injective_fin4_subtype {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Injective (![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩, ⟨d, by simp⟩] :
      Fin 4 → ({a, b, c, d} : Set V)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- On four pairwise distinct vertices `a, b, c, d` forming a 4-cycle `a - b - c - d - a` in `G`,
the induced subgraph `G.induce {a, b, c, d}` fails to be isomorphic to `(⊤ : SimpleGraph (Fin 4))`
if and only if at least one chord `a - c` or `b - d` is absent from `G`. -/
theorem not_isIso_top_fin_four_iff {G : SimpleGraph V} {a b c d : V}
    (hpw : [a, b, c, d].Pairwise (· ≠ ·))
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    IsEmpty (G.induce ({a, b, c, d} : Set V) ≃g (⊤ : SimpleGraph (Fin 4))) ↔
      ¬ G.Adj a c ∨ ¬ G.Adj b d := by
  rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at hpw
  rcases hpw with ⟨h_a, h_b, h_c, -⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h_a h_b h_c
  rcases h_a with ⟨hab_ne, hac_ne, had_ne⟩
  rcases h_b with ⟨hbc_ne, hbd_ne⟩
  have hcd_ne : c ≠ d := h_c
  rw [← not_and_or]
  refine ⟨fun hempty ⟨hac, hbd⟩ ↦ hempty.false ?_, fun hnot ↦ ⟨fun e ↦ hnot ⟨?_, ?_⟩⟩⟩
  · let f : Fin 4 → ({a, b, c, d} : Set V) :=
      ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩, ⟨d, by simp⟩]
    have hinj : Injective f :=
      injective_fin4_subtype hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
    have hsurj : Surjective f := by
      rintro ⟨x, hx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    refine RelIso.symm ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {i j} ↦ ?_⟩
    change G.Adj (f i).1 (f j).1 ↔ i ≠ j
    fin_cases i <;> fin_cases j
    · exact iff_of_false (G.loopless.irrefl _) (fun h ↦ h rfl)
    · exact iff_of_true hab (by decide)
    · exact iff_of_true hac (by decide)
    · exact iff_of_true hda.symm (by decide)
    · exact iff_of_true hab.symm (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (fun h ↦ h rfl)
    · exact iff_of_true hbc (by decide)
    · exact iff_of_true hbd (by decide)
    · exact iff_of_true hac.symm (by decide)
    · exact iff_of_true hbc.symm (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (fun h ↦ h rfl)
    · exact iff_of_true hcd (by decide)
    · exact iff_of_true hda (by decide)
    · exact iff_of_true hbd.symm (by decide)
    · exact iff_of_true hcd.symm (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (fun h ↦ h rfl)
  · have hne : (⟨a, by simp⟩ : ({a, b, c, d} : Set V)) ≠ ⟨c, by simp⟩ :=
      Subtype.coe_ne_coe.mp hac_ne
    exact e.map_rel_iff.mp ((top_adj (e ⟨a, by simp⟩) (e ⟨c, by simp⟩)).mpr (e.injective.ne hne))
  · have hne : (⟨b, by simp⟩ : ({a, b, c, d} : Set V)) ≠ ⟨d, by simp⟩ :=
      Subtype.coe_ne_coe.mp hbd_ne
    exact e.map_rel_iff.mp ((top_adj (e ⟨b, by simp⟩) (e ⟨d, by simp⟩)).mpr (e.injective.ne hne))

end FourCycleIso

end SimpleGraph

namespace Digraph

section FourCycleNotTop

variable {V : Type*}

/-- **Kitaev–Saito 4-cycle lemma**: if `D` is a semi-transitive orientation of `G`, `a, b, c, d`
are pairwise distinct vertices with `D.Adj a b`, `D.Adj b c`, `G.Adj c d`, and `G.Adj d a`, and
`G.induce {a, b, c, d}` is not isomorphic to `⊤ : SimpleGraph (Fin 4)`, then `D.Adj a d` and
`D.Adj d c`. -/
theorem IsSemiTransitiveOrientationOf.eq_of_four_cycle_of_not_iso_top
    {D : Digraph V} {G : SimpleGraph V} (h : D.IsSemiTransitiveOrientationOf G)
    {a b c d : V} (hpw : [a, b, c, d].Pairwise (· ≠ ·))
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hiso : IsEmpty (G.induce ({a, b, c, d} : Set V) ≃g (⊤ : SimpleGraph (Fin 4)))) :
    D.Adj a d ∧ D.Adj d c := by
  have hdiag : ¬ G.Adj a c ∨ ¬ G.Adj b d :=
    (SimpleGraph.not_isIso_top_fin_four_iff hpw
      (h.1.adj_of_adj hab) (h.1.adj_of_adj hbc) hcd hda).mp hiso
  exact h.eq_of_four_cycle hab hbc hcd hda hdiag

end FourCycleNotTop

end Digraph

/-! ### 5. Line Graph of Complete Bipartite Graphs and Canonical Grid Orientation -/

namespace SimpleGraph

section CompleteBipartiteLineGraph

/-- Canonical graph isomorphism between the line graph of `completeBipartiteGraph α β` and the
Cartesian box product `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)`. -/
def completeBipartiteGraphLineGraphIso (α β : Type*) :
    (completeBipartiteGraph α β).lineGraph ≃g (⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β) :=
  let toFun : α × β → (completeBipartiteGraph α β).edgeSet :=
    fun p ↦ ⟨s(.inl p.1, .inr p.2), (completeBipartiteGraph α β).mem_edgeSet.mpr
      ((completeBipartiteGraph_adj α β (.inl p.1) (.inr p.2)).mpr
        (Or.inl ⟨Sum.isLeft_inl, Sum.isRight_inr⟩))⟩
  have hmap : ∀ p q : α × β,
      (completeBipartiteGraph α β).lineGraph.Adj (toFun p) (toFun q) ↔
        ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)).Adj p q := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [lineGraph_adj_iff_exists]
    dsimp only [toFun]
    simp only [boxProd_adj, top_adj, ne_eq, Sym2.mem_iff]
    constructor
    · rintro ⟨hne, w, rfl | rfl, h⟩
      · rcases h with h | h
        · obtain rfl : a₁ = a₂ := Sum.inl.inj h
          exact .inr ⟨fun hb ↦ hne (Subtype.ext (by subst hb; rfl)), rfl⟩
        · exact absurd h Sum.inl_ne_inr
      · rcases h with h | h
        · exact absurd h Sum.inr_ne_inl
        · obtain rfl : b₁ = b₂ := Sum.inr.inj h
          exact .inl ⟨fun ha ↦ hne (Subtype.ext (by subst ha; rfl)), rfl⟩
    · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
      · refine ⟨fun h ↦ ha ?_, .inr b₁, .inr rfl, .inr rfl⟩
        rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl.inj h1
        · exact absurd h1 Sum.inl_ne_inr
      · refine ⟨fun h ↦ hb ?_, .inl a₁, .inl rfl, .inl rfl⟩
        rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Sum.inr.inj h2
        · exact absurd h1 Sum.inl_ne_inr
  RelIso.symm
    { toFun := toFun
      invFun := fun e ↦
        e.1.fromRelNdrec e.2 (sym := (completeBipartiteGraph α β).symm)
          (fun u v h ↦ match u, v, h with
            | .inl a, .inr b, _ => (a, b)
            | .inr b, .inl a, _ => (a, b)
            | .inl _, .inl _, h => False.elim (by simp at h)
            | .inr _, .inr _, h => False.elim (by simp at h))
          (fun u v h ↦ by cases u <;> cases v <;> simp_all)
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        cases u <;> cases v
        · simp at he
        · rfl
        · exact Subtype.ext Sym2.eq_swap
        · simp at he
      map_rel_iff' := @hmap }

/-- Evaluation of `(completeBipartiteGraphLineGraphIso α β).symm` on `(a, b) : α × β`. -/
@[simp] theorem completeBipartiteGraphLineGraphIso_symm_apply (α β : Type*) (p : α × β) :
    (completeBipartiteGraphLineGraphIso α β).symm p =
      ⟨s(.inl p.1, .inr p.2), (completeBipartiteGraph α β).mem_edgeSet.mpr
        ((completeBipartiteGraph_adj α β (.inl p.1) (.inr p.2)).mpr
          (Or.inl ⟨Sum.isLeft_inl, Sum.isRight_inr⟩))⟩ := rfl

end CompleteBipartiteLineGraph

end SimpleGraph

namespace Digraph

section GridOrientation

/-- The canonical monotonic grid orientation on `α × β` equipped with linear orders: arcs go
upward along columns (`p.1 = q.1 ∧ p.2 < q.2`) and leftward along rows (`p.2 = q.2 ∧ q.1 < p.1`).
-/
def gridOrientation (α β : Type*) [LinearOrder α] [LinearOrder β] : Digraph (α × β) where
  Adj p q := (p.1 = q.1 ∧ p.2 < q.2) ∨ (p.2 = q.2 ∧ q.1 < p.1)

/-- Definitional unfolding of `Digraph.gridOrientation`. -/
lemma gridOrientation_def (α β : Type*) [LinearOrder α] [LinearOrder β] :
    gridOrientation α β =
      ⟨fun p q ↦ (p.1 = q.1 ∧ p.2 < q.2) ∨ (p.2 = q.2 ∧ q.1 < p.1)⟩ := rfl

/-- Adjacency characterization for `Digraph.gridOrientation`. -/
@[simp, grind =] theorem gridOrientation_adj {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p q : α × β) :
    (gridOrientation α β).Adj p q ↔ (p.1 = q.1 ∧ p.2 < q.2) ∨ (p.2 = q.2 ∧ q.1 < p.1) := .rfl

/-- The canonical grid orientation `Digraph.gridOrientation α β` is a semi-transitive orientation
of `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)`. -/
theorem gridOrientation_isSemiTransitiveOrientationOf (α β : Type*)
    [LinearOrder α] [LinearOrder β] :
    (gridOrientation α β).IsSemiTransitiveOrientationOf
      ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p q hpq hqp
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hqp with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact lt_asymm h2 h4
    · exact lt_irrefl p.1 (h1 ▸ h4)
    · exact lt_irrefl p.2 (h1 ▸ h4)
    · exact lt_asymm h2 h4
  · ext p q
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, gridOrientation_adj,
      SimpleGraph.boxProd_adj, SimpleGraph.top_adj, ne_eq, Prod.ext_iff, not_and]
    constructor
    · rintro ⟨_, (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · exact .inr ⟨h2.ne, h1⟩
      · exact .inl ⟨h2.ne.symm, h1⟩
      · exact .inr ⟨h2.ne.symm, h1.symm⟩
      · exact .inl ⟨h2.ne, h1.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨fun h ↦ absurd h h1, ?_⟩
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact .inr (.inr ⟨h2.symm, hlt⟩)
        · exact .inl (.inr ⟨h2, hgt⟩)
      · refine ⟨fun _ ↦ h1, ?_⟩
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact .inl (.inl ⟨h2, hlt⟩)
        · exact .inr (.inl ⟨h2.symm, hgt⟩)
  · have hmono : ∀ {p q : α × β},
        TransGen (gridOrientation α β).Adj p q → q.1 ≤ p.1 ∧ p.2 ≤ q.2 ∧ p ≠ q := by
      intro p q ht
      induction ht with
      | single hadj =>
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.ge, h2.le, fun heq ↦ h2.ne (congrArg Prod.snd heq)⟩
        · exact ⟨h2.le, h1.le, fun heq ↦ h2.ne (congrArg Prod.fst heq).symm⟩
      | tail _ hrq ih =>
        rcases ih with ⟨h1, h2, hne⟩
        rcases hrq with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · refine ⟨h3.ge.trans h1, h2.trans h4.le, fun heq ↦ hne (Prod.ext ?_ ?_)⟩
          · exact le_antisymm (heq ▸ h3.ge) h1
          · exact le_antisymm h2 (heq ▸ h4.le)
        · refine ⟨h4.le.trans h1, h2.trans h3.le, fun heq ↦ hne (Prod.ext ?_ ?_)⟩
          · exact le_antisymm (heq ▸ h4.le) h1
          · exact le_antisymm h2 (heq ▸ h3.le)
    exact fun p hp ↦ (hmono hp).2.2 rfl
  · intro n hn a hinj hchain hshort i j hij
    have hle : ∀ (p q : ℕ) (hpq : p ≤ q) (hq : q < n),
        (a ⟨q, hq⟩).1 ≤ (a ⟨p, by omega⟩).1 ∧ (a ⟨p, by omega⟩).2 ≤ (a ⟨q, hq⟩).2 := by
      intro p q hpq hq
      induction q with
      | zero =>
        obtain rfl : p = 0 := by omega
        exact ⟨le_rfl, le_rfl⟩
      | succ q ih =>
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · exact ⟨le_rfl, le_rfl⟩
        · obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
          rcases hchain q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.ge.trans ih1, ih2.trans h2.le⟩
          · exact ⟨h2.le.trans ih1, ih2.trans h1.le⟩
    rcases hshort with ⟨h01, _⟩ | ⟨h02, _⟩
    · have hi1 : (a i).1 ≤ (a ⟨0, by omega⟩).1 := (hle 0 i.1 (Nat.zero_le _) i.2).1
      have hij1 : (a j).1 ≤ (a i).1 := (hle i.1 j.1 hij.le j.2).1
      have hj1 : (a ⟨n - 1, by omega⟩).1 ≤ (a j).1 := (hle j.1 (n - 1) (by omega) (by omega)).1
      have heq1 : (a i).1 = (a j).1 := le_antisymm (hi1.trans (h01 ▸ hj1)) hij1
      have hle2 : (a i).2 ≤ (a j).2 := (hle i.1 j.1 hij.le j.2).2
      have hlt2 : (a i).2 < (a j).2 := lt_of_le_of_ne hle2 fun heq2 ↦
        hij.ne (hinj (Prod.ext heq1 heq2))
      exact .inl ⟨heq1, hlt2⟩
    · have hi2 : (a ⟨0, by omega⟩).2 ≤ (a i).2 := (hle 0 i.1 (Nat.zero_le _) i.2).2
      have hij2 : (a i).2 ≤ (a j).2 := (hle i.1 j.1 hij.le j.2).2
      have hj2 : (a j).2 ≤ (a ⟨n - 1, by omega⟩).2 := (hle j.1 (n - 1) (by omega) (by omega)).2
      have heq2 : (a i).2 = (a j).2 := le_antisymm hij2 (hj2.trans (h02 ▸ hi2))
      have hle1 : (a j).1 ≤ (a i).1 := (hle i.1 j.1 hij.le j.2).1
      have hlt1 : (a j).1 < (a i).1 := lt_of_le_of_ne hle1 fun heq1 ↦
        hij.ne (hinj (Prod.ext heq1.symm heq2))
      exact .inr ⟨heq2, hlt1⟩

end GridOrientation

end Digraph

namespace SimpleGraph

section GridSemiTransitive

/-- The Cartesian box product `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)` is semi-transitively
orientable for arbitrary vertex types `α` and `β`. -/
theorem semiTransitivelyOrientable_boxProd_top (α β : Type*) :
    ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)).SemiTransitivelyOrientable := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let _ : LinearOrder β := linearOrderOfSTO WellOrderingRel
  exact ⟨Digraph.gridOrientation α β, Digraph.gridOrientation_isSemiTransitiveOrientationOf α β⟩

/-- The line graph `(completeBipartiteGraph α β).lineGraph` of any complete bipartite graph is
semi-transitively orientable for arbitrary vertex types `α` and `β`. -/
theorem semiTransitivelyOrientable_completeBipartiteGraph_lineGraph (α β : Type*) :
    (completeBipartiteGraph α β).lineGraph.SemiTransitivelyOrientable :=
  (completeBipartiteGraphLineGraphIso α β).semiTransitivelyOrientable_iff.mpr
    (semiTransitivelyOrientable_boxProd_top α β)

end GridSemiTransitive

/-! ### 6. Witnesses -/

section Witnesses

/-- An acyclic orientation of `(⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))` that fails
shortcut-freeness on `(0, 0) → (0, 1) → (1, 1) → (1, 0)` with shortcut `(0, 0) → (1, 0)`. -/
private def nonSemiTransitiveGridWitness : Digraph (Fin 2 × Fin 2) where
  Adj p q :=
    (p = (0, 0) ∧ q = (0, 1)) ∨ (p = (0, 1) ∧ q = (1, 1)) ∨
    (p = (1, 1) ∧ q = (1, 0)) ∨ (p = (0, 0) ∧ q = (1, 0))

/-- Witness separating semi-transitive orientability of
`(completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph` from arbitrary acyclic orientations of
`(⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))`. -/
theorem exists_fin_two_prod_semiTransitivelyOrientable_and_not_isSemiTransitive :
    (completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph.SemiTransitivelyOrientable ∧
      ∃ E : Digraph (Fin 2 × Fin 2),
        E.IsOrientationOf ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) ∧
          E.IsAcyclic ∧ ¬ E.IsSemiTransitive := by
  refine ⟨semiTransitivelyOrientable_completeBipartiteGraph_lineGraph (Fin 2) (Fin 2),
    nonSemiTransitiveGridWitness, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h1 h2
    fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
      simp_all [nonSemiTransitiveGridWitness]
  · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, boxProd_adj, top_adj, ne_eq,
      nonSemiTransitiveGridWitness]
    fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> decide
  · let rank : Fin 2 × Fin 2 → ℕ := fun p ↦ if p.1 = 0 then p.2.1 else 3 - p.2.1
    have hrank : ∀ {p q : Fin 2 × Fin 2},
        nonSemiTransitiveGridWitness.Adj p q → rank p < rank q := by
      rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    have htrans : ∀ {p q : Fin 2 × Fin 2},
        TransGen nonSemiTransitiveGridWitness.Adj p q → rank p < rank q := by
      intro p q ht
      induction ht with
      | single hadj => exact hrank hadj
      | tail _ hrq ih => exact ih.trans (hrank hrq)
    exact fun p hp ↦ Nat.lt_irrefl _ (htrans hp)
  · intro hst
    let f : Fin 4 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 1), (1, 0)]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hchain : ∀ (i : ℕ) (hi : i + 1 < 4),
        nonSemiTransitiveGridWitness.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [f, nonSemiTransitiveGridWitness]
    have hshort : nonSemiTransitiveGridWitness.Adj (f ⟨0, by omega⟩) (f ⟨4 - 1, by omega⟩) := by
      simp [f, nonSemiTransitiveGridWitness]
    have hadj : nonSemiTransitiveGridWitness.Adj (0, 0) (1, 1) := by
      simpa [f] using hst.isShortcutFree 4 (by omega) f hinj hchain hshort
        ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    simp [nonSemiTransitiveGridWitness] at hadj

end Witnesses

end SimpleGraph
