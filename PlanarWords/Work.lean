module
public import PlanarWords.GraphOnly

/-!
# Counting the work of the adjacency-only algorithm

We count a complete tabulated evaluation. Tables are indexed by vertices,
ordered pairs, triples, signed triples, or components. A flood step charges
one relation test for every candidate (old,new) pair, even if a successful
test would end a search early. Lookups and adjacency tests have unit cost.
Every sparse row can be generated entry by entry in constant time per
entry. We charge a full table scan, including unused entries.

The box solver counts arithmetic operations. All sign trials are charged,
including any eliminated by local tests. Arithmetic and relation tests
are counted separately from the bit cost of implementing a machine word.
-/
@[expose] public section
namespace PW.Distance
open Finset Propagation

namespace Work
variable {α : Type} [DecidableEq α] [Fintype α] (R : α → α → Prop) [DecidableRel R]
def layerCost (x : α) : ℕ → ℕ
  | 0 => 1
  | k+1 => layerCost x k + Fintype.card α * ((grow R x k).card + 1)

def floodLimit (n : ℕ) := 1 + n * (n * (n+1))

theorem layerCost_le (x : α) (k : ℕ) : layerCost R x k ≤
    1 + k * (Fintype.card α * (Fintype.card α + 1)) := by
  induction k with
  | zero => simp [layerCost]
  | succ k ih =>
    rw [layerCost,Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.add_le_add (card_le_univ _) le_rfl))

def floodCost (x : α) := layerCost R x (Fintype.card α)
theorem floodCost_le (x : α) : floodCost R x ≤ floodLimit (Fintype.card α) := layerCost_le _ _ _

def triples (n : ℕ) := n * (n*n)
def buildLimit (n : ℕ) := triples n *
  (1 + floodLimit (triples n) + floodLimit (triples n * 2) + triples n + triples n * triples n)
def localLimit (n : ℕ) := triples n * (n+1)
def matrixLimit (n : ℕ) := rowCount n * (dimension n + 1)
def fixedLimit (n : ℕ) := triples n + triples n + localLimit n + matrixLimit n + price n + 1
def polynomial (n : ℕ) := buildLimit n + fixedLimit n
end Work

namespace Work
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (l : Listing V)

/-- For each presentation, test validity, form the two reachability
tables, scan for a representative, and compare the component with all
previous components as bit vectors. -/
def prepare := ∑ p : Triple V,
    (1 + floodCost (linked G) p + floodCost (track G) (p,false) +
      (l.vs ×ˢ (l.vs ×ˢ l.vs)).length + Fintype.card (Triple V) * Fintype.card (Triple V))

/-- Charge one bit per component to enumerate the assignment, then the
sign lookup table, the local tests, the dense system, and its solution. -/
def trial (b : Code V) :=
  (groups G).card + Fintype.card (Triple V) +
    Fintype.card (Triple V) * (l.vs.length + 1) +
    (rows l).length * ((box G l (read G l b)).cols.card + 1) + (box G l (read G l b)).cost + 1

def cost := prepare G l + ∑ b ∈ choices G, trial G l b

omit [DecidableEq V] in
theorem triple_size : Fintype.card (Triple V) = triples (Fintype.card V) := by
  simp [Triple,Fintype.card_prod,triples]

theorem groups_le : (groups G).card ≤ triples (Fintype.card V) := by
  rw [← triple_size]
  exact card_image_le.trans (card_le_univ _)

theorem prepare_le : prepare G l ≤ buildLimit (Fintype.card V) := by
  have hh (p : Triple V) (_ : p ∈ (univ : Finset (Triple V))) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 1)
      (floodCost_le (linked G) p)) (floodCost_le (track G) (p,false)))
      (le_refl ((l.vs ×ˢ (l.vs ×ˢ l.vs)).length)))
      (le_refl (Fintype.card (Triple V) * Fintype.card (Triple V)))
  simpa only [prepare,sum_const,card_univ,smul_eq_mul,buildLimit,List.length_product,l.size,
    Fintype.card_prod,Fintype.card_bool,triple_size,triples] using sum_le_sum hh

theorem trial_le (b : Code V) : trial G l b ≤ fixedLimit (Fintype.card V) := by
  have hs : (box G l (read G l b)).cost ≤ price (Fintype.card V) := price_bound
  have hc : (box G l (read G l b)).cols.card = dimension (Fintype.card V) := col_count
  rw [trial,hc,rows_size,l.size,triple_size]
  unfold fixedLimit matrixLimit localLimit
  have := groups_le G
  omega

theorem cost_le : cost G l ≤ 2 ^ count G * polynomial (Fintype.card V) := by
  have hh := sum_le_sum (s := choices G) (fun b _ => trial_le G l b)
  rw [sum_const,smul_eq_mul,trials] at hh
  rw [cost,polynomial,mul_add]
  exact Nat.add_le_add ((prepare_le G l).trans (Nat.le_mul_of_pos_left _ (by positivity))) hh
end Work
end PW.Distance
