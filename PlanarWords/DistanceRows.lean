module
public import PlanarWords.MetricGap
public import PlanarWords.Steps

/-! A concrete, executable system over the original vertices.
Rows indexed by none are the pair conditions. The other two kinds of
rows are directed triangle inequalities and prescribed triangle sums.
The extra columns hold nonnegative slack variables. -/
@[expose] public section
namespace PW.Distance
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

structure Listing (V : Type) [Fintype V] where
  vs : List V
  complete : ∀ x, x ∈ vs
  size : vs.length = Fintype.card V

def Listing.fin (n : ℕ) : Listing (Fin n) :=
  ⟨List.finRange n,List.mem_finRange,by simp⟩

abbrev Col (V : Type) := Option V × V × V
abbrev Row (V : Type) := Option (Bool × V) × V × V
abbrev Table (V : Type) := Col V → ℤ

def rows (l : Listing V) : List (Row V) :=
  (none :: (([false,true] ×ˢ l.vs).map some)) ×ˢ (l.vs ×ˢ l.vs)

omit [DecidableEq V] in
theorem rows_mem (l : Listing V) (r : Row V) : r ∈ rows l := by
  obtain ⟨_|⟨b,x⟩,y,z⟩ := r
  · simp [rows,l.complete]
  · cases b <;> simp [rows,l.complete]

def dimension (n : ℕ) := (n+1)*(n*n)
def rowCount (n : ℕ) := (2*n+1)*(n*n)

omit [DecidableEq V] in
theorem rows_size (l : Listing V) : (rows l).length = rowCount (Fintype.card V) := by
  simp [rows,rowCount,l.size,List.length_product]
  ring

omit [DecidableEq V] in
theorem col_count : (univ : Finset (Col V)).card = dimension (Fintype.card V) := by
  simp [Col,Fintype.card_prod,dimension]

def pulse (a j : Col V) : ℤ := if j = a then 1 else 0
def varAt (x y : V) : Col V := (none,x,y)
def slack (a b c : V) : Col V := (some a,b,c)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def entry : Row V → Col V → ℤ
  | (none,x,y), j =>
    if x = y then 0 else
      pulse (varAt x y) j + pulse (varAt y x) j -
        (if G.Adj x y then 0 else pulse (slack x x y) j)
  | (some (false,a),b,c), j =>
    if a ≠ b ∧ a ≠ c ∧ G.Adj b c then
      pulse (varAt a b) j + pulse (varAt b c) j - pulse (varAt a c) j - pulse (slack a b c) j
    else 0
  | (some (true,a),b,c), j =>
    if triangleAt G a b c then
      pulse (varAt a b) j + pulse (varAt b c) j + pulse (varAt c a) j
    else 0

def target (σ : Signs V) (C : ℤ) : Row V → ℤ
  | (none,x,y) => if x = y then 0 else if G.Adj x y then C else 2*C
  | (some (false,_),_,_) => 0
  | (some (true,a),b,c) => if triangleAt G a b c then C * σ a b c else 0

def lhs (z : Table V) : Row V → ℤ
  | (none,x,y) =>
    if x = y then 0 else
      z (varAt x y) + z (varAt y x) - (if G.Adj x y then 0 else z (slack x x y))
  | (some (false,a),b,c) =>
    if a ≠ b ∧ a ≠ c ∧ G.Adj b c then
      z (varAt a b) + z (varAt b c) - z (varAt a c) - z (slack a b c)
    else 0
  | (some (true,a),b,c) =>
    if triangleAt G a b c then z (varAt a b) + z (varAt b c) + z (varAt c a) else 0

omit [Fintype V] in
private theorem pulse_pair (x y j : Col V) (h : x ≠ y) :
    0 ≤ pulse x j + pulse y j ∧ pulse x j + pulse y j ≤ 1 := by
  unfold pulse; split_ifs <;> grind

theorem unit (r : Row V) (j : Col V) : -1 ≤ entry G r j ∧ entry G r j ≤ 1 := by
  obtain ⟨_|⟨b,x⟩,y,z⟩ := r
  · rw [entry]; by_cases h : y = z
    · simp [h]
    have := pulse_pair (varAt y z) (varAt z y) j (by simp [varAt,h])
    have : pulse (slack y y z) j = 0 ∨ pulse (slack y y z) j = 1 := by
      unfold pulse; split <;> simp
    split_ifs <;> omega
  · cases b
    · rw [entry]; split
      · rename_i h
        have := pulse_pair (varAt x y) (varAt y z) j (by simp [varAt,h.1])
        have := pulse_pair (varAt x z) (slack x y z) j (by simp [varAt,slack])
        omega
      · omega
    · rw [entry]; split
      · rename_i h
        have t := (triangleAt_iff G x y z).mp h
        have := pulse_pair (varAt x y) (varAt y z) j (by simp [varAt,t.1.ne])
        have := pulse_pair (varAt y z) (varAt z x) j (by simp [varAt,t.2.1.ne])
        have := pulse_pair (varAt z x) (varAt x y) j (by simp [varAt,t.2.2.ne])
        omega
      · omega

def precision (V : Type) [Fintype V] := scale (Fintype.card V) (dimension (Fintype.card V))
def box (l : Listing V) (σ : Signs V) : BoxSystem (Row V) (Col V) where
  rows := rows l
  cols := univ
  width := 4 * precision V
  A := entry G
  rhs := target G σ (precision V)
  unit := fun i _ j _ => unit G i j

omit [Fintype V] in
private theorem pulse_eq (a : Col V) (j : Col V) (z : Table V) :
    pulse a j * z j = if j = a then z j else 0 := by
  unfold pulse; split <;> simp

theorem read_row (l : Listing V) (σ : Signs V) (r : Row V) (z : Table V) :
    (box G l σ).dot (entry G r) z = lhs G z r := by
  obtain ⟨_|⟨b,x⟩,y,w⟩ := r
  · by_cases eq : y = w <;> by_cases he : G.Adj y w <;>
      simp [BoxSystem.dot,box,lhs,entry,eq,he,add_mul,sub_mul,sum_add_distrib,
        sum_sub_distrib,pulse_eq]
  · cases b
    · by_cases h₁ : x = y <;> by_cases h₂ : x = w <;> by_cases h₃ : G.Adj y w <;>
        simp [BoxSystem.dot,box,lhs,entry,h₁,h₂,h₃,add_mul,sub_mul,sum_add_distrib,
          sum_sub_distrib,pulse_eq]
    · by_cases h : triangleAt G x y w <;>
        simp [BoxSystem.dot,box,lhs,entry,h,add_mul,sum_add_distrib,pulse_eq]
end PW.Distance
