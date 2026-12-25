module
public import PlanarWords.Tabulated

/-!
# An explicit exponent for the recognition bound

For polynomials with natural coefficients the sum of coefficients
times (n+1)^degree dominates every value, including n = 0. The cost
used here is the tabulated operation count defined in Work.
-/
@[expose] public section
namespace PW.Distance.Work

structure Growth (f : ℕ → ℕ) (d : ℕ) : Prop where
  bound : ∀ n : ℕ, f n ≤ f 1 * (n+1)^d

namespace Growth
variable {f g : ℕ → ℕ} {d e : ℕ}

theorem cn (c : ℕ) : Growth (fun _ => c) 0 := by constructor; intro n; simp
theorem var : Growth (fun n => n) 1 := by constructor; intro n; simp

theorem times (a : Growth f d) (b : Growth g e) :
    Growth (fun n => f n * g n) (d+e) := by
  constructor; intro n
  have h := Nat.mul_le_mul (a.bound n) (b.bound n)
  rw [pow_add,mul_mul_mul_comm (f 1) (g 1)]
  exact h

theorem up (a : Growth f d) (h : d ≤ e) : Growth f e := by
  constructor; intro n
  exact (a.bound n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) h))

theorem plus (a : Growth f d) (b : Growth g e) :
    Growth (fun n => f n + g n) (max d e) := by
  constructor; intro n
  rw [add_mul]
  exact Nat.add_le_add ((a.up (le_max_left _ _)).bound n) ((b.up (le_max_right _ _)).bound n)

theorem flood (a : Growth f d) : Growth (fun n => floodLimit (f n)) (max 0 (d+(d+max d 0))) :=
  (cn 1).plus (a.times (a.times (a.plus (cn 1))))
end Growth

open Growth

set_option maxHeartbeats 1000000 in
theorem price_growth : Growth price 23 := by
  have d : Growth dimension 3 := (var.plus (cn 1)).times (var.times var)
  have r : Growth rowCount 3 := (((cn 2).times var).plus (cn 1)).times (var.times var)
  have s : Growth square 2 := (var.times var).plus (cn 1)
  have m : Growth (fun n => margin n (dimension n)) 5 := s.times ((cn 4).times d)
  have scaleBound : Growth (fun n => scale n (dimension n)) 7 :=
    (m.plus (s.times ((cn 3).times m))).plus (cn 1)
  have w := (cn 4).times scaleBound
  have t := ((r.times (((cn 2).times d).plus (cn 6))).plus ((cn 4).times d)).plus (cn 2)
  exact ((d.times (w.times w)).plus (cn 1)).times t

set_option maxHeartbeats 1000000 in
theorem polynomial_growth : Growth polynomial 23 := by
  have t : Growth triples 3 := var.times (var.times var)
  have pb : Growth buildLimit 12 :=
    t.times (((((cn 1).plus t.flood).plus (t.times (cn 2)).flood).plus t).plus (t.times t))
  have d : Growth dimension 3 := (var.plus (cn 1)).times (var.times var)
  have r : Growth rowCount 3 := (((cn 2).times var).plus (cn 1)).times (var.times var)
  have loc : Growth localLimit 4 := t.times (var.plus (cn 1))
  have mat : Growth matrixLimit 6 := r.times (d.plus (cn 1))
  have pf : Growth fixedLimit 23 :=
    ((((t.plus t).plus loc).plus mat).plus price_growth).plus (cn 1)
  exact pb.plus pf

theorem power_bound {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : Listing V) :
    cost G l ≤ 2 ^ Propagation.count G * (polynomial 1 * (Fintype.card V + 1)^23) :=
  (cost_le G l).trans (Nat.mul_le_mul_left _ (polynomial_growth.bound _))
end PW.Distance.Work

namespace PW.Paper
open Distance

/-- Recognition from decidable adjacency. The Boolean test requires no
embedding. The planarity hypothesis is used only for correctness. -/
theorem recognition_time {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hp : SpherePlanar H) :
    (decideGraph H = true ↔ ∃ w : List (Fin n), H.WordRepresents w) ∧
    (choices H).card = 2 ^ Propagation.count H ∧
    Work.cost H (Listing.fin n) ≤ 2 ^ Propagation.count H * (Work.polynomial 1 * (n+1)^23) := by
  refine ⟨decideGraph_correct H hp,trials H,?_⟩
  simpa only [Fintype.card_fin] using Work.power_bound H (Listing.fin n)
end PW.Paper

namespace PW.Paper
open Distance Finset

/-- Fixed signs in the paper's convention. The first conjunct links
the executable calculation to the exact partition inequalities. The
second counts tabulating signs, local tests, rows and box corrections. -/
theorem fixed_signs {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hp : SpherePlanar H) (d : Pieces H univ) (s : Signs (Fin n)) (hc : Cyclic H univ s) :
    (Distance.trial H (Listing.fin n) (decode s) = true ↔ passes d s) ∧
    Work.triples n + Work.localLimit n + Work.matrixLimit n +
      (box H (Listing.fin n) (decode s)).cost + 1 ≤ Work.polynomial 1 * (n+1)^23 := by
  constructor
  · rw [trial_eq,decideSigns_iff hp.planar,passes_iff d hc,d.iff_extends]
  · have hh : (box H (Listing.fin n) (decode s)).cost ≤ price (Fintype.card (Fin n)) :=
      price_bound
    rw [Fintype.card_fin] at hh
    refine le_trans ?_ (Work.polynomial_growth.bound n)
    unfold Work.polynomial Work.fixedLimit
    omega
end PW.Paper
