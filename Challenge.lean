module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain

/-!
# Word-representable planar graphs

The four statements at the end use finite graphs, including disconnected graphs.
A rotation at each vertex determines face orbits. Triangle signs are tested
locally on the graph and by two inequalities on the faces of each terminal piece.
The word and alternation definitions are from PaperLib (Apache 2.0).
-/

@[expose] public section
noncomputable section

namespace List
variable {α : Type*}

/-- Keep exactly the occurrences of the two indicated letters, in order. -/
inductive FilterAB (a b : α) : List α → List α → Prop
  | nil : FilterAB a b [] []
  | cons_ab {x : α} {w u : List α} (hx : x = a ∨ x = b) (h : FilterAB a b w u) :
      FilterAB a b (x :: w) (x :: u)
  | cons_other {x : α} {w u : List α} (hx : x ≠ a ∧ x ≠ b) (h : FilterAB a b w u) :
      FilterAB a b (x :: w) u

/-- The two-letter subword has length at least two and successive letters differ. -/
def AlternatesIn (a b : α) (w : List α) : Prop :=
  ∃ u : List α, List.FilterAB a b w u ∧ 2 ≤ u.length ∧ u.IsChain (· ≠ ·)
end List

namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- Every vertex occurs, and two distinct vertices alternate exactly when adjacent. -/
def WordRepresents (w : List V) : Prop :=
  (∀ v : V, v ∈ w) ∧ ∀ a b : V, a ≠ b → (G.Adj a b ↔ w.AlternatesIn a b)
end SimpleGraph

namespace PW
open Finset
variable {V : Type} {G : SimpleGraph V} {U : Finset V} {x y : V}

/-! ## Triangles and their cyclic orders -/

/-- An ordered traversal of an edge in the subgraph induced by U. -/
structure Edge (G : SimpleGraph V) (U : Finset V) (x y : V) : Prop where
  src : x ∈ U
  dst : y ∈ U
  adj : G.Adj x y
theorem Edge.flip (h : Edge G U x y) : Edge G U y x := ⟨h.dst,h.src,h.adj.symm⟩
abbrev Darts (V : Type) := List (V × V)

/-- A walk from the first vertex to the second, with its successive traversals. -/
inductive Walk (G : SimpleGraph V) (U : Finset V) : V → V → Darts V → Prop
  | nil {x : V} : x ∈ U → Walk G U x x []
  | cons {x y z : V} {l : Darts V} : Edge G U x y → Walk G U y z l → Walk G U x z ((x,y)::l)
abbrev Weight (V : Type) := V → V → ℤ
def wt (w : Weight V) (l : Darts V) : ℤ := (l.map fun e => w e.1 e.2).sum
abbrev Signs (V : Type) := V → V → V → ℤ

/-- Sum of the three edge costs around an ordered triangle. -/
def turn (w : Weight V) : Signs V := fun x y z => w x y + w y z + w z x

/-- The three cyclically consecutive pairs are edges in U. -/
def Tri (G : SimpleGraph V) (U : Finset V) (x y z : V) :=
  Edge G U x y ∧ Edge G U y z ∧ Edge G U z x

/-- Every two distinct vertices in U are adjacent. -/
def Clique (G : SimpleGraph V) (U : Finset V) :=
  ∀ ⦃x y⦄, x ∈ U → y ∈ U → x ≠ y → G.Adj x y

/-- Condition (D). Triangles with nonadjacent tips agree along the shared edge. -/
def Diamond (G : SimpleGraph V) (U : Finset V) (σ : Signs V) :=
  ∀ ⦃u v x y⦄, Tri G U u v x → Tri G U u v y → ¬G.Adj x y → σ u v x = σ u v y

/-- Count a descent as one and a strict ascent as zero. -/
def desc (r : V → ℕ) : Weight V := fun x y => if r x < r y then 0 else 1

/-- No two triangles on a common edge have adjacent tips. -/
def NoFour (G : SimpleGraph V) (U : Finset V) :=
  ∀ ⦃x y z t⦄, Tri G U x y z → Tri G U x y t → ¬G.Adj z t
namespace Paper

/-- A single descent gives sign one and two descents give sign minus one. -/
def encode (σ : Signs V) : Signs V := fun x y z => 3 - 2 * σ x y z

/-- Recover the number of descents from the sign. -/
def decode (s : Signs V) : Signs V := fun x y z => (3 - s x y z) / 2

/-- Triangle signs are invariant under rotation and change sign on reversal. -/
def Cyclic (G : SimpleGraph V) (U : Finset V) (s : Signs V) :=
  ∀ ⦃x y z⦄, Tri G U x y z →
    (s x y z = 1 ∨ s x y z = -1) ∧ s x y z = -s y x z ∧ s x y z = s y z x

/-- Condition (K). One vertex order induces all four orders on each four-clique. -/
def K (G : SimpleGraph V) (U : Finset V) (s : Signs V) :=
  ∀ C ⊆ U, Clique G C → C.card = 4 → ∃ r : V → ℕ, Function.Injective r ∧
    ∀ ⦃x y z⦄, Tri G C x y z → s x y z = encode (turn (desc r)) x y z
end Paper

/-! ## Rotations, boundaries and plane graphs -/
abbrev Faces := Finset ℕ
abbrev Vector := ℕ → ℤ

/-- Finite face labels and the face to the left of each directed traversal. -/
structure Surface (V : Type) where
  faces : Faces
  left : V → V → ℕ
open scoped Classical in
def darts (G : SimpleGraph V) (U : Finset V) :=
  (U ×ˢ U).filter fun e => G.Adj e.1 e.2
open scoped Classical in
@[simp] theorem mem_darts {e : V × V} : e ∈ darts G U ↔ Edge G U e.1 e.2 :=
  ⟨fun h => ⟨(Finset.mem_product.mp (Finset.mem_filter.mp h).1).1,
    (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2, (Finset.mem_filter.mp h).2⟩,
   fun a => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.src, a.dst⟩, a.adj⟩⟩
namespace Surface
variable (P : Surface V)

/-- Boundary darts with a face in S on the left and a face outside S on the right. -/
def rim (G : SimpleGraph V) (U : Finset V) (S : Faces) : Darts V :=
  ((darts G U).filter fun e => P.left e.1 e.2 ∈ S ∧ P.left e.2 e.1 ∉ S).toList
end Surface
def triangle (x y z : V) : Darts V := [(x,y),(y,z),(z,x)]

/-- Some face has exactly the three given boundary darts, up to permutation. -/
def Facial (P : Surface V) (G : SimpleGraph V) (U : Finset V) (x y z : V) :=
  ∃ i ∈ P.faces, List.Perm (P.rim G U {i}) (triangle x y z)

/-- The set W of faces with three boundary darts. -/
def Surface.W (P : Surface V) (G : SimpleGraph V) (U : Finset V) :=
  P.faces.filter fun i => (P.rim G U {i}).length = 3
def grad (t : V → ℤ) : Weight V := fun x y => t x - t y

/-- The sum of every potential difference is zero, expressing flow conservation. -/
def Balanced (l : Darts V) := ∀ t, wt (grad t) l = 0

/-- Every traversal uses an edge of the induced graph. -/
def Legal (G : SimpleGraph V) (U : Finset V) (l : Darts V) :=
  ∀ e ∈ l, Edge G U e.1 e.2
variable [DecidableEq V]

/-- Net number of traversals from x to y. -/
def flux (l : Darts V) (x y : V) : ℤ := (l.count (x,y) : ℤ) - l.count (y,x)

/-- Incidence, boundary balance, vertex links, dual connectivity and integral winding.
These laws follow from the spherical rotation and are used on the pieces. -/
structure Plane (P : Surface V) (G : SimpleGraph V) (U : Finset V) : Prop where
  incident : ∀ ⦃x y⦄, Edge G U x y → P.left x y ∈ P.faces
  balance : ∀ S, Balanced (P.rim G U S)
  link : ∀ (x : V) (z : Vector), (∀ y, Edge G U x y → z (P.left x y) = z (P.left y x)) →
    ∀ y t, Edge G U x y → Edge G U x t → z (P.left x y) = z (P.left x t)
  connected : ∀ z : Vector, (∀ x y, Edge G U x y → z (P.left x y) = z (P.left y x)) →
    ∀ i ∈ P.faces, ∀ j ∈ P.faces, z i = z j
  winding : ∀ l, Legal G U l → Balanced l → ∃ z : Vector,
    ∀ x y, Edge G U x y → flux l x y = z (P.left x y) - z (P.left y x)
section
variable [Fintype V]

/-- Select one direction of each undirected edge by a fixed numbering. -/
def ref (x y : V) := Fintype.equivFin V x < Fintype.equivFin V y
instance decRef (x y : V) : Decidable (ref x y) := by unfold ref; infer_instance

/-- One representative of each edge in U. -/
def reps (G : SimpleGraph V) (U : Finset V) :=
  (darts G U).filter fun e => ref e.1 e.2
variable {α β : Type}

/-- Every component meets H. An integer function constant along edges and zero on H vanishes. -/
def Reaches (U H : Finset α) (E : Finset β) (L R : β → α) :=
  ∀ c : α → ℤ, (∀ e ∈ E, c (L e) = c (R e)) → (∀ v ∈ H, c v = 0) →
    ∀ v ∈ U, c v = 0

/-- A single cycle on the neighbours of each vertex, preserving left-face labels. -/
structure Rotation (P : Surface V) (G : SimpleGraph V) (U : Finset V) where
  next : V → V ≃ V
  preserves : ∀ x y, Edge G U x (next x y) ↔ Edge G U x y
  cycle : ∀ x y t, Edge G U x y → Edge G U x t → ∃ n : ℕ, (next x)^[n] y = t
  face : ∀ x y, Edge G U x y → P.left x y = P.left (next x y) x

/-- A labelled spherical rotation, with roots meeting all components,
connected dual and the Euler equality. -/
structure SphereEmbedding (P : Surface V) (G : SimpleGraph V) (U : Finset V)
    extends Rotation P G U where
  roots : Finset V
  sub : roots ⊆ U
  meets : Reaches U roots (reps G U) Prod.fst Prod.snd
  hasFace : P.faces.Nonempty
  incident : ∀ ⦃x y⦄, Edge G U x y → P.left x y ∈ P.faces
  dualConnected : ∀ z : Vector, (∀ x y, Edge G U x y → z (P.left x y) = z (P.left y x)) →
    ∀ i ∈ P.faces, ∀ j ∈ P.faces, z i = z j
  euler : (reps G U).card + 1 + roots.card = U.card + P.faces.card
end

section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] (R : α → α → Prop)
def spread (S : Finset α) := S ∪ univ.filter (fun y => ∃ x ∈ S, R x y)
def layers (x : α) : ℕ → Finset α
  | 0 => {x}
  | n+1 => spread R (layers x n)

/-- Reachable vertices after one expansion per element of the ground set. -/
def reach (x : α) := layers R x (Fintype.card α)
end

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A cyclic permutation of the neighbours at each vertex, without face labels. -/
structure CyclicMap (G : SimpleGraph V) where
  next : V → V ≃ V
  preserves : ∀ x y, G.Adj x (next x y) ↔ G.Adj x y
  single : ∀ x y z, G.Adj x y → G.Adj x z → ∃ k : ℕ, (next x)^[k] y = z
namespace CyclicMap
variable (G)
def part (x : V) := reach G.Adj x
def components := univ.image (part G)

/-- Connected components containing at least one edge. -/
def active := (darts G univ).image (fun e => part G e.1)
variable {G} (r : CyclicMap G)

/-- The permutation on darts tracing a face. -/
def prev (e : V × V) := (r.next e.1 e.2,e.1)
def step (e f : V × V) := f = r.prev e ∨ e = r.prev f
def orbit (e : V × V) := reach r.step e

/-- Distinct face orbits, counted separately in each nontrivial component. -/
def orbits := (darts G univ).image r.orbit

/-- Euler’s formula summed over the components, including isolated vertices. -/
def Spherical := (reps G univ).card + (components G).card + (active G).card =
  Fintype.card V + r.orbits.card
end CyclicMap

/-- Existence of a rotation system satisfying the spherical Euler equality. -/
def SpherePlanar (G : SimpleGraph V) := ∃ r : CyclicMap G, r.Spherical
end

/-! ## Splitting into blocks, then along separating triangles -/

/-- The two induced sides cover the vertices and edges and intersect in a clique. -/
structure Split (G : SimpleGraph V) (U A B : Finset V) : Prop where
  left : A ⊆ U
  right : B ⊆ U
  cover : ∀ {x : V}, x ∈ U → x ∈ A ∨ x ∈ B
  edges : ∀ {x y : V}, Edge G U x y → Edge G A x y ∨ Edge G B x y
  shared : ∀ {x y : V}, x ∈ A → x ∈ B → y ∈ A → y ∈ B → x ≠ y → G.Adj x y

/-- At least three vertices, connected before and after each vertex deletion. -/
structure TwoConnected (G : SimpleGraph V) (U : Finset V) : Prop where
  size : 3 ≤ U.card
  path : ∀ x ∈ U, ∀ y ∈ U, ∃ l, Walk G U x y l
  delete : ∀ x ∈ U, ∀ y ∈ U.erase x, ∀ t ∈ U.erase x, ∃ l, Walk G (U.erase x) y t l

/-- A plane piece without dual loops or four-cliques, with every triangle facial. -/
structure Terminal (P : Surface V) (G : SimpleGraph V) (U : Finset V) : Prop where
  plane : Plane P G U
  noLoop : ∀ x y, Edge G U x y → P.left x y ≠ P.left y x
  noFour : NoFour G U
  facial : ∀ x y z, Tri G U x y z → Facial P G U x y z ∨ Facial P G U y x z

/-- A decomposition tree with complete or terminal leaves. -/
inductive Pieces (G : SimpleGraph V) : Finset V → Type
  | small {U : Finset V} (cl : Clique G U) (sz : U.card ≤ 4) : Pieces G U
  | leaf {U : Finset V} (P : Surface V) (h : Terminal P G U) : Pieces G U
  | join {U A B : Finset V} (s : Split G U A B) (left : Pieces G A)
      (right : Pieces G B) : Pieces G U

/-- An exempt complete subgraph on at most four vertices. -/
def Small (G : SimpleGraph V) (U : Finset V) := Clique G U ∧ U.card ≤ 4

/-- Relabel faces by q, identifying labels with the same image. -/
def Surface.merged (P : Surface V) (q : ℕ → ℕ) : Surface V :=
  ⟨P.faces.image q, fun x y => q (P.left x y)⟩

/-- The relabelling only identifies faces joined across deleted edges. -/
def Respects (P : Surface V) (G : SimpleGraph V) (U A : Finset V) (q : ℕ → ℕ) :=
  ∀ z : Vector, (∀ x y, Edge G U x y → ¬ Edge G A x y →
    z (P.left x y) = z (P.left y x)) → ∀ i, z (q i) = z i

/-- Delete precisely the edges whose two incident faces are in S. -/
def Removes (P : Surface V) (G : SimpleGraph V) (U A : Finset V) (S : Faces) :=
  ∀ a b, Edge G U a b → (Edge G A a b ↔ ¬ (P.left a b ∈ S ∧ P.left b a ∈ S))
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- Every triangle bounds a face in one of its two orientations. -/
def AllFacial (P : Surface V) (G : SimpleGraph V) (U : Finset V) :=
  ∀ x y z, Tri G U x y z → Facial P G U x y z ∨ Facial P G U y x z

/-- Cut on a nonfacial triangle and cap both sides with opposite triangular faces. -/
structure TriangleCut (P Q R : Surface V) (G : SimpleGraph V) (U A B : Finset V)
    (x y z : V) (S : Faces) : Prop where
  plane : Plane P G U
  block : TwoConnected G U
  triangle : Tri G U x y z
  separates : ¬Facial P G U x y z ∧ ¬Facial P G U y x z
  shore : S ⊆ P.faces
  rim : List.Perm (P.rim G U S) (PW.triangle x y z)
  split : Split G U A B
  overlap : A ∩ B = {x,y,z}
  left : Removes P G U A S
  right : Removes P G U B (P.faces \ S)
  inheritLeft : ∃ q, Respects P G U A q ∧ Q = P.merged q
  inheritRight : ∃ q, Respects P G U B q ∧ R = P.merged q
  capLeft : Facial Q G A x y z
  capRight : Facial R G B y x z

/-- Recursively cut a block until all triangles are facial. -/
inductive Dissection (G : SimpleGraph V) :
    {U : Finset V} → Surface V → Pieces G U → Prop
  | exempt {U : Finset V} {P : Surface V} (p : Plane P G U) (h : TwoConnected G U) (hs : Small G U)
      (hf : AllFacial P G U) : Dissection G P (.small hs.1 hs.2)
  | leaf {U : Finset V} {P : Surface V} (h : TwoConnected G U) (hn : ¬Small G U) (ht : Terminal P G U) :
      Dissection G P (.leaf P ht)
  | cut {U A B : Finset V} {P Q R : Surface V} {x y z : V} {S : Faces} {d : Pieces G A} {e : Pieces G B}
      (c : TriangleCut P Q R G U A B x y z S)
      (left : Dissection G Q d) (right : Dissection G R e) :
      Dissection G P (.join c.split d e)

/-- Count internal nodes of the decomposition tree. -/
def Pieces.splits : {U : Finset V} → Pieces G U → ℕ
  | _, .join _ d e => d.splits + e.splits + 1
  | _, .small _ _ => 0
  | _, .leaf _ _ => 0
end

/-- First split at empty or singleton separators, then dissect the 2-connected blocks. -/
inductive Blocks (G : SimpleGraph V) : {U : Finset V} → Pieces G U → Prop
  | tiny {U : Finset V} (cl : Clique G U) (n : U.card ≤ 2) :
      Blocks G (.small cl (Nat.le.step (Nat.le.step n)))
  | block {U : Finset V} {P : Surface V} {d : Pieces G U}
      (h : Dissection G P d) : Blocks G d
  | split {U A B : Finset V} {d : Pieces G A} {e : Pieces G B}
      (s : Split G U A B) (ha : A ⊂ U) (hb : B ⊂ U) (hs : (A ∩ B).card ≤ 1)
      (left : Blocks G d) (right : Blocks G e) : Blocks G (.join s d e)

/-! ## Dual outdegrees and the partition inequalities -/
def mass (x : Vector) (S : Faces) := ∑ i ∈ S, x i
def touched (a b : ℕ) (S : Faces) : ℤ := if a ∈ S ∨ b ∈ S then 1 else 0
variable {β : Type}

/-- Number of edge indices incident to at least one face in S. -/
def hits (E : Finset β) (L R : β → ℕ) (S : Faces) : ℤ :=
  ∑ e ∈ E, touched (L e) (R e) S

/-- A dual multigraph. Each primal edge has its own index. -/
structure Net (β : Type) where
  F : Faces
  E : Finset β
  L : β → ℕ
  R : β → ℕ
  left : ∀ e ∈ E, L e ∈ F
  right : ∀ e ∈ E, R e ∈ F
namespace Net
variable (D : Net β)
def g := hits D.E D.L D.R
def m : ℤ := D.E.card

/-- The nontriangular faces. -/
def T (W : Faces) := D.F \ W

/-- Total outdegree remaining after the triangular demands have been assigned. -/
def K (W : Faces) (a : Vector) := D.m - mass a W

/-- Incident edge count less the demands on L and the two required incoming edges. -/
def raw (a : Vector) (X L : Faces) := D.g (X ∪ L) - mass a L - 2

/-- Equation (1). Minimize over subsets of W for nonempty proper subsets of T. -/
def bound (W : Faces) (a : Vector) (X : Faces) : ℤ :=
  if X = ∅ then 0 else if X = D.T W then D.K W a else
    W.powerset.inf' ⟨∅,mem_powerset.mpr (empty_subset _)⟩ (D.raw a X)
end Net

/-- A list of nonempty pairwise disjoint parts with the prescribed union. -/
inductive Parts : Faces → List Faces → Prop
  | nil : Parts ∅ []
  | cons {S B : Faces} {l : List Faces} : B.Nonempty → Disjoint B S →
      Parts S l → Parts (B ∪ S) (B :: l)

/-- Equation (2). Test the parts and their complements for every partition of size at least two. -/
def Inequalities (T : Faces) (K : ℤ) (f : Faces → ℤ) :=
  ∀ l, Parts T l → 2 ≤ l.length →
    K ≤ (l.map f).sum ∧ ((l.length : ℤ) - 1) * K ≤ (l.map fun X => f (T \ X)).sum
section
variable {α : Type*} [DecidableEq α]
def dual (E : Finset α) (K : ℤ) (f : Finset α → ℤ) (A : Finset α) := f (E \ A) - K
end
def amount (f : Faces → ℤ) (l : List Faces) := (l.map f).sum

/-- The same two tests on one list, subtracting K once for each complement. -/
def Checks (T : Faces) (K : ℤ) (f : Faces → ℤ) (l : List Faces) :=
  K ≤ amount f l ∧ -K ≤ amount (dual T K f) l
namespace Net
variable (D : Net β)
def partTest (W : Faces) (a : Vector) :=
  Inequalities (D.T W) (D.K W a) (D.bound W a)
end Net
section
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V} {P : Surface V}
omit [DecidableEq V] in
@[simp] theorem mem_reps {e : V × V} :
    e ∈ reps G U ↔ Edge G U e.1 e.2 ∧ ref e.1 e.2 := by simp [reps]
namespace Plane

/-- The two endpoints of a dual edge are the left faces of opposite darts. -/
def net (p : Plane P G U) : Net (V × V) where
  F := P.faces
  E := reps G U
  L e := P.left e.1 e.2
  R e := P.left e.2 e.1
  left _e he := p.incident (mem_reps.mp he).1
  right _e he := p.incident (mem_reps.mp he).1.flip
end Plane
namespace Propagation
abbrev Triple (V : Type) := V × V × V
def value (σ : Signs V) (p : Triple V) := σ p.1 p.2.1 p.2.2
end Propagation
section
open Propagation
open scoped Classical

/-- The ordered triangles traversing the boundary of face i with i on the left. -/
def faceTriples (P : Surface V) (G : SimpleGraph V) (U : Finset V) (i : ℕ) :=
  (univ : Finset (Triple V)).filter fun p => Tri G U p.1 p.2.1 p.2.2 ∧
    List.Perm (P.rim G U {i}) (triangle p.1 p.2.1 p.2.2)

/-- A triangular face needs outdegree two for sign one, otherwise one.
The input here is the decoded descent count. -/
def demands (P : Surface V) (G : SimpleGraph V) (U : Finset V) (σ : Signs V) : Vector :=
  fun i => match (faceTriples P G U i).toList.head? with
    | none => 0
    | some p => 3 - value σ p
end
namespace Paper

/-- Check every terminal leaf with at least two nontriangular faces. -/
def faceTests (s : Signs V) : {U : Finset V} → Pieces G U → Prop
  | _, .small _ _ => True
  | U, .leaf P h =>
    let W := P.W G U
    let N := h.plane.net
    2 ≤ (N.T W).card → N.partTest W (demands P G U (decode s))
  | _, .join _ l r => faceTests s l ∧ faceTests s r

/-- One prescription satisfies the local conditions and all leaf tests. -/
def passes (d : Pieces G U) (s : Signs V) :=
  Cyclic G U s ∧ Diamond G U s ∧ K G U s ∧ faceTests s d
end Paper
end

/-! ## Face weights and the sharpness example -/
abbrev RealVector := ℕ → ℝ
def total (x : RealVector) (S : Faces) := ∑ i ∈ S, x i
def verts (l : Darts V) : List V := l.map Prod.fst

/-- The vertices visited by the walk induce a clique. -/
def Complete (G : SimpleGraph V) (l : Darts V) :=
  ∀ ⦃x y⦄, x ∈ verts l → y ∈ verts l → x ≠ y → G.Adj x y

/-- A closed walk of length at least three, with no repeated starting vertices of darts. -/
def SimpleCycle (G : SimpleGraph V) (U : Finset V) (l : Darts V) :=
  (∃ x, Walk G U x x l) ∧ (verts l).Nodup ∧ 3 ≤ l.length

/-- The absolute sum is at most the length minus two, or minus four for a nonclique. -/
def CycleBound (G : SimpleGraph V) (l : Darts V) (b : ℝ) :=
  |b| ≤ (l.length : ℝ) - 2 ∧ (¬ Complete G l → |b| ≤ (l.length : ℝ) - 4)

/-- Total weight zero, the cycle bounds on the left and absolute weight one on triangles. -/
def LeftWeights (P : Surface V) (G : SimpleGraph V) (U : Finset V) (b : RealVector) :=
  total b P.faces = 0 ∧
  (∀ l, SimpleCycle G U l → ∀ S ⊆ P.faces, List.Perm (P.rim G U S) l →
    CycleBound G l (total b S)) ∧
  (∀ x y z, Tri G U x y z → ∀ S ⊆ P.faces, List.Perm (P.rim G U S) (triangle x y z) →
    |total b S| = 1)
namespace Paper

/-- Theorem 8. The prescribed order passes every smaller test, and the sum over
complements of singletons is exactly one short of the required bound. -/
def Witness {V : Type} [Fintype V] [DecidableEq V] (P : Surface V) (G : SimpleGraph V)
    (t : ℕ) :=
  Nonempty (SphereEmbedding P G univ) ∧
  (∀ x y : V, ∃ l, Walk G univ x y l) ∧
  (∀ v x y : V, x ≠ v → y ≠ v → ∃ l, Walk G (univ.erase v) x y l) ∧
  Fintype.card V = 3*t+1 ∧ (reps G univ).card = 7*t-1 ∧
  NoFour G univ ∧ ¬(∃ w : List V, G.WordRepresents w) ∧
  ∃ (h : Terminal P G univ) (s : Signs V) (a : Vector),
    let N := h.plane.net
    let W := P.W G univ
    let T := N.T W
    let k := N.K W a
    let f := N.bound W a
    T.card = t ∧ Cyclic G univ s ∧ Diamond G univ s ∧ K G univ s ∧
    (∀ i ∈ P.faces, ∀ x y z, Tri G univ x y z →
      List.Perm (P.rim G univ {i}) (triangle x y z) → a i = if s x y z = 1 then 2 else 1) ∧
    (∀ l, Parts T l → 2 ≤ l.length → l.length < t →
      k ≤ (l.map f).sum ∧ ((l.length : ℤ) - 1) * k ≤ (l.map fun X => f (T \ X)).sum) ∧
    (∑ i ∈ T, f (T \ {i})) = ((t : ℤ) - 1) * k - 1 ∧
    ¬ Checks T k f (T.toList.map fun i => {i})
end Paper
end PW

namespace PW
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : Surface V}

namespace Paper

/-- Orient each edge towards its higher rank. A traversal has cost zero
precisely when it follows the orientation. -/
def forward (G : SimpleGraph V) (r : V → ℕ) (x y : V) :=
  Edge G univ x y ∧ desc r x y = 0

/-- The order gives an acyclic orientation. Each directed path on at least four
vertices with an arc from first to last must contain every forward arc. -/
def SemiTransitive (G : SimpleGraph V) (r : V → ℕ) :=
  (∀ v, ¬ Relation.TransGen (forward G r) v v) ∧
  ∀ (n : ℕ) (hn : 4 ≤ n) (a : Fin n → V), Function.Injective a →
    (∀ (i : ℕ) (hi : i + 1 < n),
      forward G r (a ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩) (a ⟨i + 1, hi⟩)) →
    forward G r (a ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 3) hn⟩)
      (a ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 3) hn) (Nat.succ_pos 0)⟩) →
    ∀ i j : Fin n, i < j → forward G r (a i) (a j)

end Paper

/-- Labelling the faces of a spherical rotation and choosing component roots
does not change the class of graphs. -/
theorem sphere_iff : SpherePlanar G ↔ ∃ P, Nonempty (SphereEmbedding P G univ) := by
  sorry

namespace Paper

/-- Theorem 1. A block decomposition exists. For every such decomposition,
a word exists exactly when some prescription passes. The passing signs are
exactly those realized by semi-transitive orientations, independently of the splits. -/
theorem block_partitions (hp : SpherePlanar G) :
    (∃ d : Pieces G univ, Blocks G d) ∧
    (∀ d : Pieces G univ, Blocks G d →
      d.splits ≤ 2 * Fintype.card V - 3 ∧
      ((∃ w : List V, G.WordRepresents w) ↔ ∃ s, passes d s) ∧
      (∀ s, passes d s ↔ ∃ r : V → ℕ, Function.Injective r ∧ SemiTransitive G r ∧
        ∀ ⦃x y z⦄, Tri G univ x y z → s x y z = encode (turn (desc r)) x y z)) ∧
    (∀ d d' : Pieces G univ, Blocks G d → Blocks G d' → ∀ s, passes d s ↔ passes d' s) := by
  sorry

/-- Corollary 7. Real face weights characterize word-representability for
any labelled spherical embedding of the graph. -/
theorem face_weights (e : SphereEmbedding P G univ) :
    (∃ w : List V, G.WordRepresents w) ↔ ∃ b, LeftWeights P G univ b := by
  sorry

/-- Theorem 8. For each t ≥ 3 there is a 2-connected planar graph on 3t + 1
vertices where all tests with fewer than t parts pass for a prescription, yet
the singleton copartition fails by one. The graph admits no representing word. -/
theorem partition_obstructions (t : ℕ) (ht : 3 ≤ t) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (H : SimpleGraph X) (Q : Surface X),
      SpherePlanar H ∧ TwoConnected H univ ∧ Witness Q H t := by
  sorry

end Paper
end PW
