module
public import PlanarWords.Result
/-!
# Tabulated execution

Pointwise functions are convenient for proving row correction. Here each
step instead produces a list of the current values, so looking up a
coordinate never re-evaluates the history of earlier steps. We prove
equality of the Boolean results for every initial table and step budget.
-/
@[expose] public section
namespace PW
namespace BoxSystem
variable {ρ κ : Type} [DecidableEq κ]

def atKey (j : κ) : List (κ × ℤ) → ℤ
  | [] => 0
  | (k,x)::t => if j = k then x else atKey j t

def tab (cols : List κ) (f : Point κ) := cols.map fun j => (j,f j)
def view (xs : List (κ × ℤ)) : Point κ := fun j => atKey j xs

theorem at_tab (f : Point κ) (j : κ) {cs : List κ} (hj : j ∈ cs) :
    atKey j (tab cs f) = f j := by
  induction cs with
  | nil => simp at hj
  | cons k cs ih =>
    change (if j = k then f k else atKey j (tab cs f)) = f j
    split
    · subst k; rfl
    · rename_i h; exact ih ((List.mem_cons.mp hj).resolve_left h)

theorem view_tab {cs : List κ} (hc : ∀ j, j ∈ cs) (f : Point κ) :
    view (tab cs f) = f := funext (fun j => at_tab f j (hc j))

variable (B : BoxSystem ρ κ)

def stored (cs : List κ) : ℕ → List (κ × ℤ) → Bool
  | 0, _ => false
  | k+1, xs =>
    match B.scan (view xs) B.rows with
    | none => true
    | some d => stored cs k (tab cs (B.step (view xs) d))

theorem stored_eq {cs : List κ} (hc : ∀ j, j ∈ cs) (k : ℕ) (xs : List (κ × ℤ)) :
    B.stored cs k xs = B.run k (view xs) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [stored,run]
    cases B.scan (view xs) B.rows
    · rfl
    · simp only [ih,view_tab hc]

theorem stored_accepts {cs : List κ} (hc : ∀ j, j ∈ cs) :
    B.stored cs B.rounds [] = B.accepts := B.stored_eq hc _ _
end BoxSystem

namespace Distance
open Propagation BoxSystem
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (l : Listing V)

def cols := (none :: l.vs.map some) ×ˢ (l.vs ×ˢ l.vs)

omit [DecidableEq V] in
theorem cols_full (j : Col V) : j ∈ cols l := by
  obtain ⟨_|x,y,z⟩ := j <;> simp [cols,l.complete]

omit [DecidableEq V] in
theorem cols_size : (cols l).length = dimension (Fintype.card V) := by
  simp [cols,List.length_product,l.size,dimension,add_mul]
  omega

def tabSigns (σ : Signs V) : Signs V :=
  let t := tab (l.vs ×ˢ (l.vs ×ˢ l.vs)) (value σ)
  fun a b c => atKey (a,b,c) t

theorem tabSigns_eq (σ : Signs V) : tabSigns l σ = σ := by
  funext a b c
  exact at_tab (value σ) (a,b,c) (cs := l.vs ×ˢ (l.vs ×ˢ l.vs)) (by simp [l.complete])

def trial (σ : Signs V) : Bool :=
  let s := tabSigns l σ
  let B := box G l s
  localTest G s && B.stored (cols l) B.rounds []

theorem trial_eq (σ : Signs V) : trial G l σ = decideSigns G l σ := by
  simp only [trial,tabSigns_eq,stored_accepts _ (cols_full l),decideSigns]

def run := decide (∃ b ∈ choices G, trial G l (read G l b) = true)
theorem run_eq : run G l = search G l := by
  have he : trial G l = decideSigns G l := funext (trial_eq G l)
  simp only [run,search,he]

def decideGraph {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :=
  run H (Listing.fin n)

theorem decideGraph_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    decideGraph H = recognize H := run_eq H _

theorem decideGraph_correct {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hp : SpherePlanar H) :
    decideGraph H = true ↔ ∃ w : List (Fin n), H.WordRepresents w := by
  rw [decideGraph_eq]; exact (Paper.recognition H hp).1
end Distance
end PW
