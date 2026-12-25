module
public import PlanarWords.TreeSize
public import PlanarWords.Steps

/-!
# Size and arithmetic cost of recognition

The input decomposition can always be chosen with at most 16n+1 leaves.
The bound counts projected corrections and row scans using a dense matrix
at every leaf, even allowing every code to visit every leaf. The dimensions
and the scale factor are given by explicit polynomials.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset Propagation

namespace Budget
def faces (n : ℕ) := n*n+1
def cases (n : ℕ) := faces n * faces n + 1
def dim (n : ℕ) := cases n * faces n
def tol (n : ℕ) := faces n * dim n
def width (n : ℕ) := tol n + faces n * (3 * tol n) + 1
def perLeaf (n : ℕ) := BoxSystem.expense (dim n) (dim n) (width n)
def polynomial (n : ℕ) := (16 * n + 1) * perLeaf n
end Budget

namespace Net
variable {β : Type} (D : Net β)
theorem scenarios (W : Faces) :
    (D.casesFor W).card = (D.T W).card * (D.T W).card + 1 := by
  rw [casesFor,card_insert_of_notMem (by simp),
    card_image_of_injective _ (fun _ _ h => Option.some.inj h),card_product]

theorem dimensions {n : ℕ} (hf : D.F.card ≤ Budget.faces n)
    (he : D.E.card ≤ Budget.faces n) (W : Faces) (a : Vector) :
    (D.system W a).rows.length ≤ Budget.dim n ∧
    (D.system W a).cols.card ≤ Budget.dim n ∧
    (D.system W a).width ≤ Budget.width n := by
  have ht := (card_le_card (show D.T W ⊆ D.F from sdiff_subset)).trans hf
  have hs : (D.casesFor W).card ≤ Budget.cases n := by
    rw [scenarios]
    exact Nat.add_le_add (Nat.mul_le_mul ht ht) le_rfl
  have hc : (D.columns W).card ≤ Budget.dim n := by
    rw [columns,card_product]; exact Nat.mul_le_mul hs he
  have hr : D.tolerance W ≤ Budget.tol n := Nat.mul_le_mul hf hc
  refine ⟨?_,hc,Nat.add_le_add (Nat.add_le_add hr
    (Nat.mul_le_mul hf (Nat.mul_le_mul_left 3 hr))) le_rfl⟩
  simp only [system,equations,length_toList,card_product]
  exact Nat.mul_le_mul hs hf

theorem rhs_bound {W : Faces} {a : Vector} (h : D.Prescribed W a)
    (r : Row) :
    - (3 * (D.scale W : ℤ)) ≤ (D.system W a).rhs r ∧
      (D.system W a).rhs r ≤ 3 * D.scale W := by
  have ht : ∀ i, 0 ≤ loadAt D.E D.R i ∧ 0 ≤ loadAt D.E D.L i := by
    intro i
    constructor <;> apply sum_nonneg <;> intro e _ <;> unfold mark <;> split <;> omega
  suffices hh : ∃ k : ℤ, -3 ≤ k ∧ k ≤ 3 ∧ (D.system W a).rhs r = (D.scale W : ℤ) * k by
    obtain ⟨k,hl,hu,he⟩ := hh
    rw [he]
    have hn : (0:ℤ) ≤ D.scale W := by omega
    constructor <;> nlinarith
  obtain ⟨q,i⟩ := r
  change ∃ k : ℤ, -3 ≤ k ∧ k ≤ 3 ∧ D.target W a (D.scale W) (q,i) = _ * k
  rcases q with _|⟨s,t⟩
  · by_cases hi : i ∈ W
    · have := h.range i hi; have := ht i; have hh := h.deg i hi
      unfold degree at hh
      exact ⟨a i - loadAt D.E D.R i,by omega,by omega,by simp [target,hi]⟩
    · exact ⟨0,by omega,by omega,by simp [target,hi]⟩
  · refine ⟨move (some (s,t)) i,?_,?_,rfl⟩ <;> simp only [move,mark] <;> split_ifs <;> omega
end Net

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V}

theorem Terminal.cost_le (h : Terminal P G U) (σ : Signs V) :
    (h.checker σ).cost ≤ Budget.perLeaf (Fintype.card V) := by
  let W := P.W G U
  let a := demands P G U σ
  have he : h.plane.net.E.card ≤ Budget.faces (Fintype.card V) :=
    (edge_limit h.plane).trans (Nat.le_succ _)
  obtain ⟨hr,hd,hc⟩ := h.plane.net.dimensions (face_limit h.plane) he W a
  exact (h.checker σ).cost_le.trans (BoxSystem.monotone_expense hr hd hc)

namespace Pieces
def solveCost (σ : Signs V) : {U : Finset V} → Pieces G U → ℕ
  | _, .small _ _ => 0
  | _, .leaf _ h => (h.checker σ).cost
  | _, .join _ l r => solveCost σ l + solveCost σ r

theorem solveCost_le (d : Pieces G U) (σ : Signs V) :
    d.solveCost σ ≤ d.leaves * Budget.perLeaf (Fintype.card V) := by
  induction d with
  | small => simp [solveCost]
  | leaf _ h => simpa [solveCost,leaves] using h.cost_le σ
  | join _ _ _ l r => rw [solveCost,leaves,add_mul]; exact Nat.add_le_add l r

def totalCost (d : Pieces G univ) := ∑ b ∈ codes G, d.solveCost (decode G b)

theorem totalCost_le (d : Pieces G univ) (hd : d.leaves ≤ 16 * Fintype.card V + 1) :
    d.totalCost ≤ 2 ^ Propagation.count G * Budget.polynomial (Fintype.card V) := by
  have hh (b : Code V) (_ : b ∈ codes G) : d.solveCost (decode G b) ≤
      Budget.polynomial (Fintype.card V) :=
    (d.solveCost_le _).trans (Nat.mul_le_mul_right _ hd)
  simpa only [totalCost,sum_const,smul_eq_mul,code_size] using sum_le_sum hh
end Pieces

/-- At most 2^c sign trials. The formula bounds the arithmetic work of
the systems across all trials on a bounded decomposition. -/
theorem recognition_bound [DecidableRel G.Adj] (p : Planar G) :
    ∃ d : Pieces G univ, (d.recognize = true ↔ ∃ w : List V, G.WordRepresents w) ∧
      d.leaves ≤ 16 * Fintype.card V + 1 ∧
      (codes G).card = 2 ^ Propagation.count G ∧
      d.totalCost ≤ 2 ^ Propagation.count G * Budget.polynomial (Fintype.card V) := by
  obtain ⟨_,h⟩ := p
  obtain ⟨d,hd⟩ := h.bounded_pieces
  have hh := hd.trans (quota_le _)
  rw [card_univ] at hh
  exact ⟨d,d.recognize_word,hh,code_size G,d.totalCost_le hh⟩
end PW

