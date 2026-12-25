module

public import PaperLib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Quiver.StronglyConnectedComponent

import Mathlib.Order.Extension.Linear

/-!
# Directed Acyclicity, Condensation, Topological Extensions, and Gallai–Roy–Hasse–Vitaver Duality

This module develops the theory of directed acyclicity, extremal vertices, strongly connected
condensation, topological linear-order extensions, maximal acyclic spanning subdigraphs, and the
Gallai–Roy–Hasse–Vitaver coloring-path duality on arbitrary and finite vertex types, building on
`PaperLib.Combinatorics.Digraph.Basic` and `TauCeti`'s quiver reachability and arrow-walk
foundations:

1. **Directed acyclicity, closure laws, sources, sinks, and condensation**:
   irreflexivity of positive-length reachability `Digraph.IsAcyclic` and its equivalences with
   `TauCeti.Quiver.IsAcyclic`, triviality of closed `TauCeti.ArrowWalk`s, and absence of directed
   cycles (`TauCeti.ArrowWalk.IsCycle`); antisymmetry of `Relation.ReflTransGen D.Adj`, asymmetry
   (`IsOriented`), looplessness (`IsLoopless`), downward monotonicity, converse invariance,
   induced-subdigraph inheritance, homomorphism pullback, isomorphism invariance, chain suprema,
   and simplicity (`ArrowWalk.IsPath`) of all directed walks; source and sink predicates
   `Digraph.IsSource` and `Digraph.IsSink` with neighborhood/degree characterizations and existence
   on finite nonempty acyclic digraphs; and the condensation digraph `Digraph.condensation` on
   `@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩`, whose reflexive-transitive closure coincides
   with `TauCeti`'s component reachability `PartialOrder` and which is universally acyclic.
2. **Universal topological extensions and finite topological numberings**:
   characterization `Digraph.isAcyclic_iff_exists_linearOrder` on arbitrary universe-polymorphic
   types `V` via Szpilrajn's extension principle (`extend_partialOrder`), together with finite
   bijective topological numberings `Digraph.isAcyclic_iff_exists_equiv_fin` into
   `Fin (Fintype.card V)`.
3. **Maximal acyclic spanning subdigraphs and Gallai–Roy–Hasse–Vitaver theorem**:
   universal Zorn existence `Digraph.exists_maximal_isAcyclic_le` and reverse-walk bypasses
   `Digraph.maximal_isAcyclic_le_reflTransGen_of_adj` and
   `Digraph.maximal_isAcyclic_le_exists_arrowWalk_length_pos` on arbitrary vertex types; and the
   Gallai–Roy–Hasse–Vitaver theorem on arbitrary (possibly infinite) simple graphs `G` and all
   `k : ℕ` (`SimpleGraph.colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt`,
   `SimpleGraph.colorable_iff_exists_isOrientationOf_forall_isPath_length_lt`,
   `SimpleGraph.colorable_iff_exists_isAcyclic_isOrientationOf_forall_length_lt`, and
   `SimpleGraph.tfae_colorable_orientation_path_length`).

### Boundary regimes (`\label{rem:gallai_roy_infinite_and_walks}`)
All acyclicity, condensation, topological-extension, maximal-acyclic-subdigraph, and
Gallai–Roy–Hasse–Vitaver theorems hold on arbitrary universe-polymorphic vertex types `V : Type*`
without finiteness or compactness hypotheses. At `k = 0`, bounding simple directed path lengths by
`0` excludes the zero-step path at any vertex and forces `IsEmpty V`, matching
`SimpleGraph.colorable_zero_iff`. On non-acyclic orientations, closed walks iterate to arbitrarily
large lengths even when simple directed paths are bounded, witnessed explicitly on `Fin 3`.

## Main declarations

- `Digraph.IsAcyclic`, `Digraph.isAcyclic_iff_quiverIsAcyclic`,
  `Digraph.IsAcyclic.eq_of_reflTransGen`, `Digraph.IsAcyclic.isPath_arrowWalk`,
  `Digraph.Iso.isAcyclic_iff`
- `Digraph.IsSource`, `Digraph.IsSink`, `Digraph.IsAcyclic.exists_isSink`,
  `Digraph.IsAcyclic.exists_isSource`
- `Digraph.condensation`, `Digraph.reflTransGen_condensation_iff_le`,
  `Digraph.transGen_condensation_iff_lt`, `Digraph.isAcyclic_condensation`
- `Digraph.isAcyclic_iff_exists_linearOrder`, `Digraph.isAcyclic_iff_exists_equiv_fin`
- `Digraph.exists_maximal_isAcyclic_le`, `Digraph.maximal_isAcyclic_le_reflTransGen_of_adj`,
  `Digraph.maximal_isAcyclic_le_exists_arrowWalk_length_pos`
- `SimpleGraph.colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt`,
  `SimpleGraph.colorable_iff_exists_isOrientationOf_forall_isPath_length_lt`,
  `SimpleGraph.colorable_iff_exists_isAcyclic_isOrientationOf_forall_length_lt`,
  `SimpleGraph.tfae_colorable_orientation_path_length`
-/

@[expose] public section

open Function Relation

namespace Digraph
section Acyclicity
variable {V : Type*}

/-- A digraph `D` is acyclic if its positive-length reachability relation `Relation.TransGen D.Adj`
is irreflexive, i.e., no vertex reaches itself in one or more directed steps. -/
def IsAcyclic (D : Digraph V) : Prop := ∀ v : V, ¬ TransGen D.Adj v v

/-- Definitional unfolding of `Digraph.IsAcyclic`. -/
lemma isAcyclic_def (D : Digraph V) : D.IsAcyclic = ∀ v : V, ¬ TransGen D.Adj v v := rfl

/-- Characterization of `Digraph.IsAcyclic` via irreflexivity of `Relation.TransGen D.Adj`. -/
@[grind =] theorem isAcyclic_iff {D : Digraph V} :
    D.IsAcyclic ↔ ∀ v : V, ¬ TransGen D.Adj v v := .rfl

/-- A digraph `D` is acyclic if and only if its adjacency quiver `⟨D.AdjHom⟩` is acyclic in
`TauCeti`'s sense (every closed path is trivial). -/
theorem isAcyclic_iff_quiverIsAcyclic {D : Digraph V} :
    D.IsAcyclic ↔ @TauCeti.Quiver.IsAcyclic V ⟨D.AdjHom⟩ := by
  rw [isAcyclic_iff, @TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos V ⟨D.AdjHom⟩]
  constructor
  · intro h v p hpos
    cases p with
    | nil => exact Nat.lt_irrefl 0 hpos
    | @cons u _ q e =>
      have hvu : ReflTransGen D.Adj v u := nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
      exact h v (TransGen.tail' hvu e.down)
  · intro h v hvv
    obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp hvv
    obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvu
    exact h (q.cons ⟨huv⟩) (Nat.succ_pos _)

/-- A digraph `D` is acyclic if and only if every closed directed walk in `D` has length `0`. -/
theorem isAcyclic_iff_forall_arrowWalk_length_eq_zero {D : Digraph V} :
    D.IsAcyclic ↔ ∀ (v : V) (p : TauCeti.ArrowWalk D.AdjHom v v), p.length = 0 :=
  isAcyclic_iff_quiverIsAcyclic.trans
    (@TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero V ⟨D.AdjHom⟩)

/-- A digraph `D` is acyclic if and only if it contains no directed cycle
(`TauCeti.ArrowWalk.IsCycle`). -/
theorem isAcyclic_iff_not_exists_isCycle {D : Digraph V} :
    D.IsAcyclic ↔ ¬ ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle := by
  refine ⟨fun h ⟨v, c, hc⟩ ↦ ?_, fun h v hvv ↦ ?_⟩
  · have hpos := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.1
    exact hpos.ne' (isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp h v c)
  · obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp hvv
    obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvu
    obtain ⟨c, hc, -⟩ := (q.cons ⟨huv⟩).exists_isCycle_arrows_subset (Nat.succ_pos _)
    exact h ⟨v, c, hc⟩

/-- In an acyclic digraph, no vertex reaches itself in one or more directed steps. -/
theorem IsAcyclic.not_transGen_self {D : Digraph V} (h : D.IsAcyclic) (v : V) :
    ¬ TransGen D.Adj v v := h v

/-- Positive-length reachability in an acyclic digraph is asymmetric. -/
theorem IsAcyclic.not_transGen_symm {D : Digraph V} (h : D.IsAcyclic) {u v : V}
    (huv : TransGen D.Adj u v) : ¬ TransGen D.Adj v u :=
  fun hvu ↦ h u (huv.trans hvu)

/-- Endpoints of a positive-length walk in an acyclic digraph are distinct. -/
theorem IsAcyclic.ne_of_transGen {D : Digraph V} (h : D.IsAcyclic) {u v : V}
    (huv : TransGen D.Adj u v) : u ≠ v :=
  fun heq ↦ h u (heq ▸ huv)

/-- In an acyclic digraph, mutual reachability (`ReflTransGen D.Adj`) implies equality. -/
theorem IsAcyclic.eq_of_reflTransGen {D : Digraph V} (h : D.IsAcyclic) {u v : V}
    (huv : ReflTransGen D.Adj u v) (hvu : ReflTransGen D.Adj v u) : u = v := by
  rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | huv'
  · rfl
  rcases reflTransGen_iff_eq_or_transGen.mp hvu with rfl | hvu'
  · rfl
  exact (h u (huv'.trans hvu')).elim

/-- On an acyclic digraph `D`, reflexive-transitive reachability `ReflTransGen D.Adj` is a partial
order on `V`. -/
theorem IsAcyclic.isPartialOrder_reflTransGen {D : Digraph V} (h : D.IsAcyclic) :
    IsPartialOrder V (ReflTransGen D.Adj) where
  refl _ := ReflTransGen.refl
  trans _ _ _ := ReflTransGen.trans
  antisymm _ _ huv hvu := h.eq_of_reflTransGen huv hvu

/-- On an acyclic digraph `D`, positive-length reachability `TransGen D.Adj` is a strict partial
order on `V`. -/
theorem IsAcyclic.isStrictOrder_transGen {D : Digraph V} (h : D.IsAcyclic) :
    IsStrictOrder V (TransGen D.Adj) where
  irrefl := h
  trans _ _ _ := TransGen.trans

/-- Every acyclic digraph is asymmetric (`IsOriented`). -/
theorem IsAcyclic.isOriented {D : Digraph V} (h : D.IsAcyclic) : D.IsOriented :=
  isOriented_iff.mpr fun u _ huv hvu ↦ h u ((TransGen.single huv).tail hvu)

/-- Every acyclic digraph is loopless (`IsLoopless`). -/
theorem IsAcyclic.isLoopless {D : Digraph V} (h : D.IsAcyclic) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- Acyclicity is downward closed under spanning subdigraph inclusion. -/
theorem IsAcyclic.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₂.IsAcyclic) : D₁.IsAcyclic :=
  fun v hv ↦ h v (TransGen.mono hle v v hv)

/-- The empty digraph `⊥` is acyclic. -/
@[simp] theorem isAcyclic_bot : (⊥ : Digraph V).IsAcyclic := by
  intro v hv
  obtain ⟨_, hadj, -⟩ := TransGen.head'_iff.mp hv
  exact hadj

/-- Every digraph on an empty vertex type is acyclic. -/
theorem isAcyclic_of_isEmpty [IsEmpty V] (D : Digraph V) : D.IsAcyclic :=
  fun v ↦ isEmptyElim v

/-- Arc reversal preserves and reflects directed acyclicity. -/
@[simp] theorem isAcyclic_reverse_iff {D : Digraph V} : D.reverse.IsAcyclic ↔ D.IsAcyclic := by
  simp only [isAcyclic_iff, transGen_reverse_iff]

/-- The converse `D.reverse` of an acyclic digraph `D` is acyclic. -/
theorem IsAcyclic.reverse {D : Digraph V} (h : D.IsAcyclic) : D.reverse.IsAcyclic :=
  isAcyclic_reverse_iff.mpr h

/-- Every induced subdigraph `D.induce S` of an acyclic digraph `D` is acyclic. -/
theorem IsAcyclic.induce {D : Digraph V} (h : D.IsAcyclic) (S : Set V) :
    (D.induce S).IsAcyclic := by
  have hlift : ∀ {x y : S}, TransGen (D.induce S).Adj x y → TransGen D.Adj x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | single hadj => exact .single (induce_adj.mp hadj)
    | tail _ hadj ih => exact ih.tail (induce_adj.mp hadj)
  exact fun v hv ↦ h v.1 (hlift hv)

/-- Every directed walk in an acyclic digraph is a simple directed path (`ArrowWalk.IsPath`). -/
theorem IsAcyclic.isPath_arrowWalk {D : Digraph V} (h : D.IsAcyclic) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : p.IsPath :=
  (TauCeti.ArrowWalk.isPath_def p).mpr
    (@TauCeti.Quiver.IsAcyclic.vertices_nodup V ⟨D.AdjHom⟩
      (isAcyclic_iff_quiverIsAcyclic.mp h) u v p)

/-- Pulling back along any digraph homomorphism `φ : D.Hom E` reflects acyclicity from `E` to `D`.
-/
theorem Hom.isAcyclic_of_codomain {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    (hE : E.IsAcyclic) : D.IsAcyclic :=
  isAcyclic_iff_quiverIsAcyclic.mpr <|
    @Prefunctor.isAcyclic_of_codomain V ⟨D.AdjHom⟩ W ⟨E.AdjHom⟩ φ.toPrefunctor
      (isAcyclic_iff_quiverIsAcyclic.mp hE)

/-- Digraph isomorphisms preserve and reflect acyclicity. -/
theorem Iso.isAcyclic_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsAcyclic ↔ E.IsAcyclic :=
  ⟨fun h ↦ Hom.isAcyclic_of_codomain φ.symm.toRelEmbedding.toRelHom h,
    fun h ↦ Hom.isAcyclic_of_codomain φ.toRelEmbedding.toRelHom h⟩

/-- The supremum `sSup c` of any chain `c` of acyclic spanning digraphs on `V` is acyclic. -/
theorem isAcyclic_sSup_of_isChain {c : Set (Digraph V)} (hc : IsChain (· ≤ ·) c)
    (hacyc : ∀ H ∈ c, H.IsAcyclic) : (sSup c).IsAcyclic := by
  have hmem : ∀ {u v : V}, TransGen (sSup c).Adj u v → ∃ H ∈ c, TransGen H.Adj u v := by
    intro u v ht
    induction ht with
    | single hadj =>
      obtain ⟨H, hH, huv⟩ := sSup_adj.mp hadj
      exact ⟨H, hH, .single huv⟩
    | tail _ hadj ih =>
      obtain ⟨H₁, hH₁, ht₁⟩ := ih
      obtain ⟨H₂, hH₂, hadj₂⟩ := sSup_adj.mp hadj
      rcases hc.total hH₁ hH₂ with hle | hle
      · exact ⟨H₂, hH₂, (TransGen.mono hle _ _ ht₁).tail hadj₂⟩
      · exact ⟨H₁, hH₁, ht₁.tail (hle hadj₂)⟩
  intro v hv
  obtain ⟨H, hH, hvv⟩ := hmem hv
  exact hacyc H hH v hvv

end Acyclicity

section SourcesAndSinks
variable {V : Type*}

/-- A vertex `v` is a source of a digraph `D` if no directed arc enters `v`. -/
def IsSource (D : Digraph V) (v : V) : Prop := ∀ u : V, ¬ D.Adj u v

/-- Definitional unfolding of `Digraph.IsSource`. -/
lemma isSource_def (D : Digraph V) (v : V) : D.IsSource v = ∀ u : V, ¬ D.Adj u v := rfl

/-- A vertex `v` is a source of `D` if and only if no arc enters `v`. -/
@[grind =] theorem isSource_iff {D : Digraph V} {v : V} :
    D.IsSource v ↔ ∀ u : V, ¬ D.Adj u v := .rfl

/-- No arc enters a source `v`. -/
theorem IsSource.not_adj {D : Digraph V} {v : V} (h : D.IsSource v) (u : V) : ¬ D.Adj u v := h u

/-- Only `v` itself can reach a source `v` in zero or more steps. -/
theorem IsSource.eq_of_reflTransGen {D : Digraph V} {v : V} (h : D.IsSource v) {u : V}
    (huv : ReflTransGen D.Adj u v) : u = v := by
  cases huv with
  | refl => rfl
  | tail _ hadj => exact (h _ hadj).elim

/-- A vertex `v` is a source of `D` if and only if its in-neighborhood `D.inNeighborSet v` is
empty. -/
theorem isSource_iff_inNeighborSet_eq_empty {D : Digraph V} {v : V} :
    D.IsSource v ↔ D.inNeighborSet v = ∅ := by
  rw [isSource_iff, Set.eq_empty_iff_forall_notMem]
  simp only [mem_inNeighborSet_iff]

/-- On a finite vertex type, `v` is a source of `D` if and only if `D.inDegree v = 0`. -/
theorem isSource_iff_inDegree_eq_zero [Fintype V] {D : Digraph V} {v : V} :
    D.IsSource v ↔ D.inDegree v = 0 := by
  rw [isSource_iff, inDegree_eq_zero_iff]

/-- Every vertex is a source of the empty digraph `⊥`. -/
@[simp] theorem isSource_bot (v : V) : (⊥ : Digraph V).IsSource v := fun _ h ↦ h

/-- Being a source is downward closed under spanning subdigraph inclusion. -/
theorem IsSource.anti {D₁ D₂ : Digraph V} {v : V} (hle : D₁ ≤ D₂) (h : D₂.IsSource v) :
    D₁.IsSource v := fun u huv ↦ h u (hle huv)

/-- A vertex `v` is a sink of a digraph `D` if no directed arc leaves `v`. -/
def IsSink (D : Digraph V) (v : V) : Prop := ∀ w : V, ¬ D.Adj v w

/-- Definitional unfolding of `Digraph.IsSink`. -/
lemma isSink_def (D : Digraph V) (v : V) : D.IsSink v = ∀ w : V, ¬ D.Adj v w := rfl

/-- A vertex `v` is a sink of `D` if and only if no arc leaves `v`. -/
@[grind =] theorem isSink_iff {D : Digraph V} {v : V} :
    D.IsSink v ↔ ∀ w : V, ¬ D.Adj v w := .rfl

/-- No arc leaves a sink `v`. -/
theorem IsSink.not_adj {D : Digraph V} {v : V} (h : D.IsSink v) (w : V) : ¬ D.Adj v w := h w

/-- A sink `v` reaches only itself in zero or more steps. -/
theorem IsSink.eq_of_reflTransGen {D : Digraph V} {v : V} (h : D.IsSink v) {w : V}
    (hvw : ReflTransGen D.Adj v w) : w = v := by
  induction hvw with
  | refl => rfl
  | tail _ hadj ih => exact (h _ (ih ▸ hadj)).elim

/-- A vertex `v` is a sink of `D` if and only if its out-neighborhood `D.outNeighborSet v` is
empty. -/
theorem isSink_iff_outNeighborSet_eq_empty {D : Digraph V} {v : V} :
    D.IsSink v ↔ D.outNeighborSet v = ∅ := by
  rw [isSink_iff, Set.eq_empty_iff_forall_notMem]
  simp only [mem_outNeighborSet_iff]

/-- On a finite vertex type, `v` is a sink of `D` if and only if `D.outDegree v = 0`. -/
theorem isSink_iff_outDegree_eq_zero [Fintype V] {D : Digraph V} {v : V} :
    D.IsSink v ↔ D.outDegree v = 0 := by
  rw [isSink_iff, outDegree_eq_zero_iff]

/-- Every vertex is a sink of the empty digraph `⊥`. -/
@[simp] theorem isSink_bot (v : V) : (⊥ : Digraph V).IsSink v := fun _ h ↦ h

/-- Being a sink is downward closed under spanning subdigraph inclusion. -/
theorem IsSink.anti {D₁ D₂ : Digraph V} {v : V} (hle : D₁ ≤ D₂) (h : D₂.IsSink v) :
    D₁.IsSink v := fun w hvw ↦ h w (hle hvw)

/-- A vertex is a source of `D.reverse` if and only if it is a sink of `D`. -/
@[simp] theorem isSource_reverse_iff {D : Digraph V} {v : V} :
    D.reverse.IsSource v ↔ D.IsSink v := by
  simp only [isSource_iff, isSink_iff, reverse_adj]

/-- A vertex is a sink of `D.reverse` if and only if it is a source of `D`. -/
@[simp] theorem isSink_reverse_iff {D : Digraph V} {v : V} :
    D.reverse.IsSink v ↔ D.IsSource v := by
  simp only [isSink_iff, isSource_iff, reverse_adj]

/-- Digraph isomorphisms preserve and reflect source vertices. -/
theorem Iso.isSource_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    E.IsSource (φ v) ↔ D.IsSource v := by
  refine ⟨fun h u huv ↦ h (φ u) (φ.map_rel_iff.mpr huv), fun h x hxv ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective x
  exact h u (φ.map_rel_iff.mp hxv)

/-- Digraph isomorphisms preserve and reflect sink vertices. -/
theorem Iso.isSink_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    E.IsSink (φ v) ↔ D.IsSink v := by
  refine ⟨fun h w hvw ↦ h (φ w) (φ.map_rel_iff.mpr hvw), fun h y hvy ↦ ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective y
  exact h w (φ.map_rel_iff.mp hvy)

/-- Every acyclic digraph on a finite nonempty vertex type possesses at least one sink. -/
theorem IsAcyclic.exists_isSink [Finite V] [Nonempty V] {D : Digraph V} (h : D.IsAcyclic) :
    ∃ v : V, D.IsSink v := by
  have : IsTrans V (flip (TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen D.Adj)) := ⟨h⟩
  obtain ⟨v, -, hv⟩ := (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen D.Adj))).has_min
    Set.univ Set.univ_nonempty
  exact ⟨v, fun w hvw ↦ hv w (Set.mem_univ w) (.single hvw)⟩

/-- Every acyclic digraph on a finite nonempty vertex type possesses at least one source. -/
theorem IsAcyclic.exists_isSource [Finite V] [Nonempty V] {D : Digraph V} (h : D.IsAcyclic) :
    ∃ v : V, D.IsSource v := by
  obtain ⟨v, hv⟩ := h.reverse.exists_isSink
  exact ⟨v, isSink_reverse_iff.mp hv⟩

end SourcesAndSinks

section Condensation
variable {V : Type*}

/-- In `TauCeti`'s component reachability order on
`@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩`,
the component of `u` is at most the component of `v` if and only if `ReflTransGen D.Adj u v`. -/
theorem stronglyConnectedComponent_mk_le_mk_iff {D : Digraph V} {u v : V} :
    @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u ≤
        @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v ↔
      ReflTransGen D.Adj u v :=
  (@Quiver.StronglyConnectedComponent.mk_le_mk V ⟨D.AdjHom⟩ u v).trans
    nonempty_arrowWalk_iff_reflTransGen

/-- Two vertices lie in the same strongly connected component of `D` if and only if they are
mutually reachable along `D.Adj`. -/
theorem stronglyConnectedComponent_mk_eq_mk_iff {D : Digraph V} {u v : V} :
    @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u =
        @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v ↔
      ReflTransGen D.Adj u v ∧ ReflTransGen D.Adj v u := by
  rw [le_antisymm_iff, stronglyConnectedComponent_mk_le_mk_iff,
    stronglyConnectedComponent_mk_le_mk_iff]

/-- The condensation digraph of `D` on its strongly connected components
`@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩`, having an arc from `C₁` to `C₂` precisely when
`C₁ ≠ C₂` and some arc of `D` runs from a vertex in `C₁` to a vertex in `C₂`. -/
def condensation (D : Digraph V) : Digraph (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ∃ u v : V,
      @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u = C₁ ∧
        @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v = C₂ ∧ D.Adj u v

/-- Definitional unfolding of `Digraph.condensation`. -/
lemma condensation_def (D : Digraph V) :
    D.condensation =
      ⟨fun C₁ C₂ ↦
        C₁ ≠ C₂ ∧ ∃ u v : V,
          @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u = C₁ ∧
            @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v = C₂ ∧ D.Adj u v⟩ := rfl

/-- Adjacency characterization for `Digraph.condensation`. -/
@[simp, grind =] theorem condensation_adj (D : Digraph V)
    (C₁ C₂ : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) :
    D.condensation.Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u v : V,
        @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u = C₁ ∧
          @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v = C₂ ∧ D.Adj u v := .rfl

/-- The condensation digraph of any digraph is loopless. -/
theorem isLoopless_condensation (D : Digraph V) : D.condensation.IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- Reflexive-transitive reachability in `D.condensation` coincides with `TauCeti`'s component
reachability partial order `C₁ ≤ C₂` on `@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩`. -/
theorem reflTransGen_condensation_iff_le {D : Digraph V}
    {C₁ C₂ : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩} :
    ReflTransGen D.condensation.Adj C₁ C₂ ↔ C₁ ≤ C₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hadj ih =>
      obtain ⟨-, u, v, rfl, rfl, huv⟩ := hadj
      exact ih.trans (stronglyConnectedComponent_mk_le_mk_iff.mpr (.single huv))
  · intro hle
    obtain ⟨u, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C₁
    obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C₂
    have huv : ReflTransGen D.Adj u v := stronglyConnectedComponent_mk_le_mk_iff.mp hle
    clear hle
    induction huv with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      by_cases hEq :
          @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ x =
            @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ y
      · exact hEq ▸ ih
      · exact ih.tail ⟨hEq, x, y, rfl, rfl, hxy⟩

/-- The condensation digraph `D.condensation` of any digraph `D` on an arbitrary vertex type `V` is
acyclic. -/
theorem isAcyclic_condensation (D : Digraph V) : D.condensation.IsAcyclic := by
  intro C hCC
  obtain ⟨C', hadj, hrest⟩ := TransGen.head'_iff.mp hCC
  have hle₁ : C ≤ C' := reflTransGen_condensation_iff_le.mp (.single hadj)
  have hle₂ : C' ≤ C := reflTransGen_condensation_iff_le.mp hrest
  exact hadj.1 (le_antisymm hle₁ hle₂)

/-- Positive-length reachability in `D.condensation` coincides with the strict component
reachability order `C₁ < C₂`. -/
theorem transGen_condensation_iff_lt {D : Digraph V}
    {C₁ C₂ : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩} :
    TransGen D.condensation.Adj C₁ C₂ ↔ C₁ < C₂ := by
  refine ⟨fun h ↦ lt_of_le_of_ne (reflTransGen_condensation_iff_le.mp h.to_reflTransGen)
    ((isAcyclic_condensation D).ne_of_transGen h), fun h ↦ ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp (reflTransGen_condensation_iff_le.mpr h.le) with
    rfl | htr
  · exact (lt_irrefl _ h).elim
  · exact htr

end Condensation

section TopologicalExtension
variable {V : Type*}

/-- Package an `IsLinearOrder` relation into a `LinearOrder` structure via `Classical.decRel`. -/
@[instance_reducible]
private noncomputable def linearOrderOfIsLinearOrder (s : V → V → Prop) (hs : IsLinearOrder V s) :
    LinearOrder V where
  le := s
  le_refl := hs.1.1.1.1
  le_trans := hs.1.1.2.1
  le_antisymm := hs.1.2.1
  le_total := hs.2.1
  toDecidableLE := Classical.decRel s

/-- **Universal topological extension**: a digraph `D` on an arbitrary (possibly infinite) vertex
type `V` is acyclic if and only if `V` admits a `LinearOrder` making every directed arc of `D`
strictly increasing. -/
theorem isAcyclic_iff_exists_linearOrder {D : Digraph V} :
    D.IsAcyclic ↔ ∃ l : LinearOrder V, ∀ ⦃u v : V⦄, D.Adj u v → @LT.lt V l.toLT u v := by
  constructor
  · intro h
    have hr : IsPartialOrder V (ReflTransGen D.Adj) := h.isPartialOrder_reflTransGen
    obtain ⟨s, hs, hrs⟩ := @extend_partialOrder V (ReflTransGen D.Adj) hr
    let l : LinearOrder V := linearOrderOfIsLinearOrder s hs
    refine ⟨l, fun u v huv ↦ ?_⟩
    exact @lt_of_le_of_ne V l.toPartialOrder u v (hrs u v (.single huv))
      (h.isLoopless.ne_of_adj huv)
  · rintro ⟨l, hl⟩
    have hlt : ∀ {u v : V}, TransGen D.Adj u v → @LT.lt V l.toLT u v := by
      intro u v ht
      induction ht with
      | single huv => exact hl huv
      | tail _ hxy ih => exact @lt_trans V l.toPreorder _ _ _ ih (hl hxy)
    exact fun v hv ↦ @lt_irrefl V l.toPreorder v (hlt hv)

/-- **Finite topological numbering**: a digraph `D` on a finite vertex type `V` is acyclic if and
only if there exists a bijection `σ : V ≃ Fin (Fintype.card V)` such that `σ u < σ v` for every arc
`D.Adj u v`. -/
theorem isAcyclic_iff_exists_equiv_fin [Fintype V] {D : Digraph V} :
    D.IsAcyclic ↔ ∃ σ : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := isAcyclic_iff_exists_linearOrder.mp h
    let e := (@Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl).symm
    refine ⟨e.toEquiv, fun u v huv ↦ ?_⟩
    have hlt := hl huv
    have hle : e u ≤ e v := e.map_rel_iff.mpr (@le_of_lt V l.toPreorder u v hlt)
    exact lt_of_le_of_ne hle (e.injective.ne (@ne_of_lt V l.toPreorder u v hlt))
  · rintro ⟨σ, hσ⟩
    have hlt : ∀ {u v : V}, TransGen D.Adj u v → σ u < σ v := by
      intro u v ht
      induction ht with
      | single huv => exact hσ huv
      | tail _ hxy ih => exact ih.trans (hσ hxy)
    exact fun v hv ↦ lt_irrefl (σ v) (hlt hv)

end TopologicalExtension

section Witnesses

/-- Nontrivial positive and negative witnesses on `Fin 3` for `IsAcyclic`, `IsSource`, and `IsSink`
on the directed 2-arc path `0 → 1 → 2`. -/
theorem exists_fin_three_isAcyclic_isSource_isSink :
    ∃ D : Digraph (Fin 3), D ≠ ⊥ ∧ D.IsAcyclic ∧
      D.IsSource 0 ∧ ¬ D.IsSink 0 ∧
      ¬ D.IsSource 1 ∧ ¬ D.IsSink 1 ∧
      D.IsSink 2 ∧ ¬ D.IsSource 2 := by
  refine ⟨⟨fun u v ↦ u.1 + 1 = v.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hadj : (⟨fun u v : Fin 3 ↦ u.1 + 1 = v.1⟩ : Digraph (Fin 3)).Adj 0 1 := rfl
    rw [h] at hadj
    exact hadj
  · exact isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by omega)⟩
  · exact fun _ hu ↦ by omega
  · exact fun h ↦ h 1 rfl
  · exact fun h ↦ h 0 rfl
  · exact fun h ↦ h 2 rfl
  · exact fun w hw ↦ by have := w.isLt; omega
  · exact fun h ↦ h 1 rfl

/-- Nontrivial witness on `Fin 3` of an asymmetric (`IsOriented`) digraph—the directed 3-cycle
`0 → 1 → 2 → 0`—that is not acyclic and possesses neither sources nor sinks. -/
theorem exists_fin_three_isOriented_and_not_isAcyclic :
    ∃ D : Digraph (Fin 3), D.IsOriented ∧ ¬ D.IsAcyclic ∧
      (∀ v, ¬ D.IsSource v) ∧ ∀ v, ¬ D.IsSink v := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · rw [isOriented_iff]
    intro u v
    change v = u + 1 → ¬ u = v + 1
    fin_cases u <;> fin_cases v <;> decide
  · intro h
    have h01 : D.Adj 0 1 := rfl
    have h12 : D.Adj 1 2 := rfl
    have h20 : D.Adj 2 0 := rfl
    exact h 0 (((TransGen.single h01).tail h12).tail h20)
  · intro v hv
    exact hv (v - 1) (sub_add_cancel v 1).symm
  · intro v hv
    exact hv (v + 1) rfl

end Witnesses

section MaximalAcyclic
variable {V : Type*}

/-- Every digraph `D` on an arbitrary (possibly infinite) vertex type `V` contains a maximal
acyclic spanning subdigraph `D' ≤ D`. -/
theorem exists_maximal_isAcyclic_le (D : Digraph V) :
    ∃ D' : Digraph V, Maximal (fun H : Digraph V ↦ H ≤ D ∧ H.IsAcyclic) D' := by
  let S : Set (Digraph V) := {H : Digraph V | H ≤ D ∧ H.IsAcyclic}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch _ _
    exact ⟨sSup c, ⟨sSup_le fun H hH ↦ (hcS hH).1,
      isAcyclic_sSup_of_isChain hch fun H hH ↦ (hcS hH).2⟩, fun _ hz ↦ le_sSup hz⟩
  obtain ⟨D', -, hmax⟩ := zorn_le_nonempty₀ S hchain ⊥ ⟨bot_le, isAcyclic_bot⟩
  exact ⟨D', hmax⟩

/-- For any maximal acyclic spanning subdigraph `D' ≤ D` and any arc `(u, v)` of `D` omitted from
`D'`, there exists a directed path of zero or more steps from `v` back to `u` in `D'`. -/
theorem maximal_isAcyclic_le_reflTransGen_of_adj {D D' : Digraph V}
    (hmax : Maximal (fun H : Digraph V ↦ H ≤ D ∧ H.IsAcyclic) D') {u v : V}
    (huv : D.Adj u v) (hnot : ¬ D'.Adj u v) : ReflTransGen D'.Adj v u := by
  let E : Digraph V := ⟨fun x y ↦ x = u ∧ y = v⟩
  have hHD : D' ⊔ E ≤ D := sup_le hmax.prop.1 (by rintro x y ⟨rfl, rfl⟩; exact huv)
  have hnot_le : ¬ D' ⊔ E ≤ D' := fun hle ↦ hnot (hle (Or.inr ⟨rfl, rfl⟩))
  have hnot_acyc : ¬ (D' ⊔ E).IsAcyclic :=
    fun hacyc ↦ hnot_le (hmax.le_of_ge ⟨hHD, hacyc⟩ le_sup_left)
  rw [isAcyclic_iff] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨w, hww⟩ := hnot_acyc
  have hsplit : ∀ {x y : V}, TransGen (D' ⊔ E).Adj x y →
      TransGen D'.Adj x y ∨ (ReflTransGen D'.Adj x u ∧ ReflTransGen D'.Adj v y) := by
    intro x y hxy
    induction hxy with
    | single hadj =>
      rcases hadj with hadj | ⟨rfl, rfl⟩
      · exact .inl (.single hadj)
      · exact .inr ⟨.refl, .refl⟩
    | tail _ hadj ih =>
      rcases ih with hxz | ⟨hxu, hvz⟩
      · rcases hadj with hadj | ⟨rfl, rfl⟩
        · exact .inl (hxz.tail hadj)
        · exact .inr ⟨hxz.to_reflTransGen, .refl⟩
      · rcases hadj with hadj | ⟨rfl, rfl⟩
        · exact .inr ⟨hxu, hvz.tail hadj⟩
        · exact .inr ⟨hxu, .refl⟩
  rcases hsplit hww with hww' | ⟨hwu, hvw⟩
  · exact (hmax.prop.2 w hww').elim
  · exact hvw.trans hwu

/-- For any maximal acyclic spanning subdigraph `D' ≤ D` and any arc `(u, v)` of `D` between
distinct vertices `u ≠ v` omitted from `D'`, there exists a directed walk of positive length from
`v` to `u` in `D'`. -/
theorem maximal_isAcyclic_le_exists_arrowWalk_length_pos {D D' : Digraph V}
    (hmax : Maximal (fun H : Digraph V ↦ H ≤ D ∧ H.IsAcyclic) D') {u v : V}
    (hne : u ≠ v) (huv : D.Adj u v) (hnot : ¬ D'.Adj u v) :
    ∃ q : TauCeti.ArrowWalk D'.AdjHom v u, 0 < q.length := by
  have hvu := maximal_isAcyclic_le_reflTransGen_of_adj hmax huv hnot
  obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvu
  refine ⟨q, Nat.pos_of_ne_zero fun hzero ↦ hne ?_⟩
  exact (@Quiver.Path.eq_of_length_zero V ⟨D'.AdjHom⟩ v u q hzero).symm

end MaximalAcyclic
end Digraph

namespace SimpleGraph
section GallaiRoy
variable {V : Type*}

/-- **Gallai–Roy–Hasse–Vitaver upper coloring theorem**: if `G` is a spanning subgraph of the
inclusive underlying simple graph of a digraph `D` on an arbitrary vertex type `V`, and every
simple directed path in `D` has length strictly less than `k`, then `G` is properly `k`-colorable.
-/
theorem colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt
    {G : SimpleGraph V} {D : Digraph V} {k : ℕ} (hGD : G ≤ D.toSimpleGraphInclusive)
    (hlen : ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.IsPath → p.length < k) :
    G.Colorable k := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact G.colorable_zero_iff.mpr ⟨fun v ↦
      Nat.not_lt_zero _ (hlen v v (.nil v) (TauCeti.ArrowWalk.isPath_nil v))⟩
  obtain ⟨D', hmax⟩ := Digraph.exists_maximal_isAcyclic_le D
  have hD'le : D' ≤ D := hmax.prop.1
  have hD'acyc : D'.IsAcyclic := hmax.prop.2
  let ι : D'.Hom D := ⟨id, fun h ↦ hD'le h⟩
  have hwalk_lt : ∀ (x y : V) (p : TauCeti.ArrowWalk D'.AdjHom x y), p.length < k := by
    intro x y p
    have hp : (ι.mapArrowWalk p).IsPath := by
      rw [TauCeti.ArrowWalk.isPath_def, ι.vertices_mapArrowWalk]
      exact (List.nodup_map_iff Function.injective_id).mpr
        ((TauCeti.ArrowWalk.isPath_def p).mp (hD'acyc.isPath_arrowWalk p))
    simpa only [ι.length_mapArrowWalk] using hlen x y (ι.mapArrowWalk p) hp
  let L : V → Set ℕ := fun v ↦
    {n : ℕ | ∃ (x : V) (p : TauCeti.ArrowWalk D'.AdjHom x v), p.length = n}
  have hneL : ∀ v : V, (L v).Nonempty := fun v ↦ ⟨0, v, .nil v, rfl⟩
  have hbddL : ∀ v : V, BddAbove (L v) := fun v ↦
    ⟨k - 1, by rintro n ⟨x, p, rfl⟩; have := hwalk_lt x v p; omega⟩
  let c : V → ℕ := fun v ↦ sSup (L v)
  have hc_mem : ∀ v : V, c v ∈ L v := fun v ↦ Nat.sSup_mem (hneL v) (hbddL v)
  have hc_lt : ∀ v : V, c v < k := by
    intro v
    obtain ⟨x, p, hp⟩ := hc_mem v
    exact hp ▸ hwalk_lt x v p
  have hc_ne_of_adj : ∀ {u v : V}, u ≠ v → D.Adj u v → c u ≠ c v := by
    intro u v hne huv
    by_cases huv' : D'.Adj u v
    · obtain ⟨x, p, hp⟩ := hc_mem u
      have hmem : c u + 1 ∈ L v :=
        ⟨x, p.cons ⟨huv'⟩, congrArg (· + 1) hp⟩
      have hle : c u + 1 ≤ c v := le_csSup (hbddL v) hmem
      omega
    · obtain ⟨q, hqpos⟩ :=
        Digraph.maximal_isAcyclic_le_exists_arrowWalk_length_pos hmax hne huv huv'
      obtain ⟨x, p, hp⟩ := hc_mem v
      have hmem : c v + q.length ∈ L u :=
        ⟨x, p.comp q,
          (@Quiver.Path.length_comp V ⟨D'.AdjHom⟩ x v p u q).trans (congrArg (· + q.length) hp)⟩
      have hle : c v + q.length ≤ c u := le_csSup (hbddL u) hmem
      omega
  refine ⟨Coloring.mk (fun v ↦ ⟨c v, hc_lt v⟩) fun {x y} hxy ↦ ?_⟩
  simp only [ne_eq, Fin.mk.injEq]
  rcases hGD hxy with ⟨hne, hxyD | hyxD⟩
  · exact hc_ne_of_adj hne hxyD
  · exact (hc_ne_of_adj hne.symm hyxD).symm

/-- Every proper `k`-coloring of a simple graph `G` induces an acyclic orientation `D` of `G` in
which every directed walk has length strictly less than `k`. -/
private theorem exists_isAcyclic_isOrientationOf_forall_length_lt_of_colorable
    {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsAcyclic ∧
      ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length < k := by
  obtain ⟨C⟩ := hG
  let D : Digraph V := ⟨fun u v ↦ G.Adj u v ∧ C u < C v⟩
  have horient : D.IsOrientationOf G := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro ⟨-, h₁⟩ ⟨-, h₂⟩
      exact lt_asymm h₁ h₂
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      refine ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1.symm), fun huv ↦ ?_⟩
      rcases lt_or_gt_of_ne (C.valid huv) with hlt | hgt
      exacts [.inl ⟨huv, hlt⟩, .inr ⟨huv.symm, hgt⟩]
  have hmono : ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v),
      (C u : ℕ) + p.length ≤ (C v : ℕ) := by
    intro u v p
    induction p with
    | nil =>
      change (C u : ℕ) + 0 ≤ (C u : ℕ)
      omega
    | @cons w z q e ih =>
      have hlt : (C w : ℕ) < (C z : ℕ) := e.down.2
      change (C u : ℕ) + (TauCeti.ArrowWalk.length q + 1) ≤ (C z : ℕ)
      omega
  have hacyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
    intro v p
    have := hmono p
    omega
  refine ⟨D, horient, hacyc, fun u v p ↦ ?_⟩
  have hle := hmono p
  have hlt := (C v).isLt
  omega

/-- **Gallai–Roy–Hasse–Vitaver theorem (general orientation form)**: a simple graph `G` on an
arbitrary vertex type `V` is properly `k`-colorable if and only if `G` admits an orientation in
which every simple directed path has length strictly less than `k`. -/
theorem colorable_iff_exists_isOrientationOf_forall_isPath_length_lt {G : SimpleGraph V} {k : ℕ} :
    G.Colorable k ↔
      ∃ D : Digraph V, D.IsOrientationOf G ∧
        ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.IsPath → p.length < k := by
  refine ⟨fun hG ↦ ?_, fun ⟨D, hD, hlen⟩ ↦
    colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt
      hD.toSimpleGraphInclusive_eq.ge hlen⟩
  obtain ⟨D, hD, -, hlen⟩ := exists_isAcyclic_isOrientationOf_forall_length_lt_of_colorable hG
  exact ⟨D, hD, fun u v p ↦ imp_intro (hlen u v p)⟩

/-- **Gallai–Roy–Hasse–Vitaver theorem (acyclic orientation form)**: a simple graph `G` on an
arbitrary vertex type `V` is properly `k`-colorable if and only if `G` admits an acyclic
orientation in which every directed walk has length strictly less than `k`. -/
theorem colorable_iff_exists_isAcyclic_isOrientationOf_forall_length_lt
    {G : SimpleGraph V} {k : ℕ} :
    G.Colorable k ↔
      ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsAcyclic ∧
        ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length < k :=
  ⟨exists_isAcyclic_isOrientationOf_forall_length_lt_of_colorable, fun ⟨D, hD⟩ ↦
    colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt (D := D)
      hD.1.toSimpleGraphInclusive_eq.ge fun u v p ↦ imp_intro (hD.2.2 u v p)⟩

/-- **Gallai–Roy–Hasse–Vitaver equivalence (`List.TFAE`)**: for any simple graph `G` on an
arbitrary vertex type `V` and any `k : ℕ`, the following are equivalent:
1. `G` is properly `k`-colorable;
2. `G` admits an acyclic orientation in which every directed walk has length `< k`;
3. `G` admits an orientation in which every simple directed path has length `< k`. -/
theorem tfae_colorable_orientation_path_length (G : SimpleGraph V) (k : ℕ) :
    List.TFAE
      [G.Colorable k,
        ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsAcyclic ∧
          ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length < k,
        ∃ D : Digraph V, D.IsOrientationOf G ∧
          ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.IsPath → p.length < k] := by
  tfae_have 1 → 2 := exists_isAcyclic_isOrientationOf_forall_length_lt_of_colorable
  tfae_have 2 → 3 := fun ⟨D, hD⟩ ↦ ⟨D, hD.1, fun u v p ↦ imp_intro (hD.2.2 u v p)⟩
  tfae_have 3 → 1 := fun ⟨D, hD, hlen⟩ ↦
    colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt
      hD.toSimpleGraphInclusive_eq.ge hlen
  tfae_finish

/-- Witness on `Fin 3` separating simple-path bounds from arbitrary-walk bounds on non-acyclic
orientations: the directed 3-cycle is a non-acyclic orientation of `⊤ : SimpleGraph (Fin 3)` in
which every simple directed path has length `< 3`, whereas closed walks at `0` attain arbitrarily
large lengths. -/
theorem exists_fin_three_isOrientationOf_not_isAcyclic_isPath_lt_and_walk_ge :
    ∃ D : Digraph (Fin 3), D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧ ¬ D.IsAcyclic ∧
      (∀ (u v : Fin 3) (p : TauCeti.ArrowWalk D.AdjHom u v), p.IsPath → p.length < 3) ∧
      ∀ m : ℕ, ∃ p : TauCeti.ArrowWalk D.AdjHom 0 0, m ≤ p.length := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and, D]
      fin_cases u <;> fin_cases v <;> decide
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, top_adj, D]
      fin_cases u <;> fin_cases v <;> decide
  · intro h
    have h01 : D.Adj 0 1 := rfl
    have h12 : D.Adj 1 2 := rfl
    have h20 : D.Adj 2 0 := rfl
    exact h 0 (((TransGen.single h01).tail h12).tail h20)
  · intro u v p hp
    have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
    have hcard : p.vertices.length ≤ Fintype.card (Fin 3) := hnodup.length_le_card
    have hvlen : p.vertices.length = p.length + 1 := by
      rw [p.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map, p.length_arrows]
    have hfin : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  · intro m
    let c : TauCeti.ArrowWalk D.AdjHom 0 0 :=
      (((TauCeti.ArrowWalk.nil 0).cons ⟨rfl⟩).cons ⟨rfl⟩).cons ⟨rfl⟩
    have hc_len : c.length = 3 := rfl
    let iter : ℕ → TauCeti.ArrowWalk D.AdjHom 0 0 :=
      Nat.rec (.nil 0) fun _ q ↦ q.comp c
    have hiter_len : ∀ n : ℕ, (iter n).length = 3 * n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change ((iter n).comp c).length = 3 * (n + 1)
        have hcomp : ((iter n).comp c).length = (iter n).length + c.length :=
          @Quiver.Path.length_comp (Fin 3) ⟨D.AdjHom⟩ 0 0 (iter n) 0 c
        omega
    exact ⟨iter m, by have := hiter_len m; omega⟩

end GallaiRoy
end SimpleGraph
