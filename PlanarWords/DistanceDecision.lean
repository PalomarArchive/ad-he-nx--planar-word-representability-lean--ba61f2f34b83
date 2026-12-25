module
public import PlanarWords.DistanceYes
/-! Correctness of the polynomial-size system for fixed signs.
Neither an embedding nor a decomposition is an input to the test. -/
@[expose] public section
namespace PW.Distance
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Listing V} {σ : Signs V} {z : Table V}

theorem close_rows (h : (box G l σ).near z) (r : Row V) :
    target G σ (precision V) r - dimension (Fintype.card V) ≤ lhs G z r ∧
      lhs G z r ≤ target G σ (precision V) r + dimension (Fintype.card V) := by
  have hh := h.2 r (rows_mem l r)
  rw [← read_row G l σ]
  simpa only [box,col_count] using hh

theorem approximate (h : (box G l σ).near z) :
    Approx G σ (precision V) (dimension (Fintype.card V)) (fun a b => z (varAt a b)) := by
  have nonneg (j : Col V) : 0 ≤ z j := (h.1 j (mem_univ _)).1
  refine ⟨by omega,by omega,fun a b => nonneg _,?_,?_,?_,?_⟩
  · intro a b he
    simpa [target,lhs,he.ne,he] using close_rows h (none,a,b)
  · intro a b hn he
    have hh := (close_rows h (none,a,b)).1
    simp [target,lhs,hn,he] at hh
    have := nonneg (slack a a b); omega
  · intro a b c hab hac he
    have hh := (close_rows h (some (false,a),b,c)).1
    simp [target,lhs,hab,hac,he] at hh
    have := nonneg (slack a b c); omega
  · intro a b c he
    have ht := (triangleAt_iff G a b c).mpr he
    simpa [target,lhs,ht,turn] using close_rows h (some (true,a),b,c)

def decideSigns (G : SimpleGraph V) [DecidableRel G.Adj] (l : Listing V) (σ : Signs V) :=
  localTest G σ && (box G l σ).accepts

theorem decideSigns_iff (hp : Planar G) :
    decideSigns G l σ = true ↔ Extends G univ σ := by
  rw [decideSigns,Bool.and_eq_true,localTest_iff]
  constructor
  · rintro ⟨⟨hd,hk⟩,h⟩
    obtain ⟨z,hz⟩ := (box G l σ).sound h (by intro j _; simp)
    exact (approximate hz).exact_of_approx hp hd hk
  · intro h
    obtain ⟨z,hz⟩ := exact_point l h
    exact ⟨⟨h.diamond,h.localOrders⟩,(box G l σ).start hz⟩

def price (n : ℕ) := BoxSystem.expense (rowCount n) (dimension n) (4 * scale n (dimension n))

theorem price_bound : (box G l σ).cost ≤ price (Fintype.card V) := by
  have hh := (box G l σ).cost_le
  simpa only [price,box,rows_size,col_count,precision] using hh

theorem small_rhs (hk : LocalOrders G univ σ) (i : Row V) :
    0 ≤ (box G l σ).rhs i ∧ (box G l σ).rhs i ≤ 2 * precision V := by
  obtain ⟨_|⟨b,x⟩,y,z⟩ := i
  · simp only [box,target]; split_ifs <;> omega
  · cases b
    · simp only [box,target]; omega
    · simp only [box,target]
      split
      · rename_i h
        rcases (hk.triangle ((triangleAt_iff G _ _ _).mp h)).1 with hh|hh <;> rw [hh] <;> omega
      · omega
end PW.Distance
