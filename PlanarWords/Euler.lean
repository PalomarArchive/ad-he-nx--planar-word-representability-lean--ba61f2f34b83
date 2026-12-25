module
public import PlanarWords.Dual
public import PlanarWords.Forest

/-!
# From rotation data and Euler's formula to integral winding numbers

A primal spanning forest leaves a connected dual graph. Euler's count
makes that remaining dual graph a tree. Integrate along it, then use
conservation on the primal forest to recover the omitted edges.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U H : Finset V}
  {P : Surface V} {l : Darts V}

def Orthogonal (G : SimpleGraph V) (U : Finset V) (d : Weight V) :=
  ∀ t : V → ℤ, ∑ e ∈ reps G U, d e.1 e.2 * (t e.1 - t e.2) = 0

def diff (P : Surface V) (z : Vector) : Weight V :=
  fun x y => z (P.left x y) - z (P.left y x)

omit [Fintype V] in
theorem tally (hl : Legal G U l) (w : Weight V) :
    wt w l = ∑ e ∈ darts G U, (l.count e : ℤ) * w e.1 e.2 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    have hh : (x,y) ∈ darts G U := mem_darts.mpr (hl _ (by simp : (x,y) ∈ _))
    have ht := ih (fun i hi => hl _ (List.mem_cons_of_mem _ hi))
    rw [wt_cons,ht]
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
    simp [hh,add_comm]

theorem flux_identity (hl : Legal G U l) (t : V → ℤ) :
    wt (grad t) l = ∑ e ∈ reps G U, flux l e.1 e.2 * (t e.1 - t e.2) := by
  rw [tally hl,pairDarts]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  simp only [flux,grad,Prod.swap,add_mul,neg_mul,← neg_sub (t x) (t y),mul_neg,sub_eq_add_neg]

theorem orth_flux (hl : Legal G U l) (hb : Balanced l) : Orthogonal G U (flux l) :=
  fun t => (flux_identity hl t).symm.trans (hb t)

theorem balance_of_orth (ho : ∀ z, Orthogonal G U (diff P z)) (S : Faces) :
    Balanced (P.rim G U S) := by
  intro t
  rw [flux_identity (P.legal _ _ _)]
  refine Eq.trans ?_ (ho (fun i => mark i S) t)
  apply sum_congr rfl
  intro e he
  rw [flux_rim S (mem_reps.mp he).1]; rfl

omit [DecidableEq V] in
theorem on_edges {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (h : ∀ e ∈ reps G U, R e.1 e.2) :
    ∀ x y, Edge G U x y → R x y := by
  intro a b e
  by_cases hr : ref a b
  · exact h (a,b) (mem_reps.mpr ⟨e,hr⟩)
  · exact sym _ _ (h (b,a) (mem_reps.mpr ⟨e.flip,(revRef e.ne).mpr hr⟩))

/-- A set of roots meeting every component suffices in Euler's formula.
The one-sided count also works because the reverse inequality follows
from the rotation data. -/
theorem winding_of_euler
    (inc : ∀ ⦃x y⦄, Edge G U x y → P.left x y ∈ P.faces)
    (conn : ∀ z : Vector, (∀ x y, Edge G U x y → z (P.left x y) = z (P.left y x)) →
      ∀ i ∈ P.faces, ∀ j ∈ P.faces, z i = z j)
    (ho : ∀ z, Orthogonal G U (diff P z))
    (hf : P.faces.Nonempty) (hs : H ⊆ U)
    (hr : Reaches U H (reps G U) Prod.fst Prod.snd)
    (count : (reps G U).card + 1 + H.card ≤ U.card + P.faces.card)
    (hl : Legal G U l) (hb : Balanced l) :
    ∃ z : Vector, ∀ x y, Edge G U x y → flux l x y = diff P z x y := by
  let E := reps G U
  let L : V × V → ℕ := fun e => P.left e.1 e.2
  let R : V × V → ℕ := fun e => P.left e.2 e.1
  obtain ⟨A,hA,hsize,hfree⟩ := spanning
    (fun e he => (mem_reps.mp he).1.src) (fun e he => (mem_reps.mp he).1.dst) hs hr
  obtain ⟨r,hrr⟩ := hf
  have hconn : Reaches P.faces {r} (E \ A) L R := by
    intro z hz h0 i hi
    have kill : ∀ e ∈ E, diff P z e.1 e.2 = 0 :=
      forest_zero hA hfree (fun e => diff P z e.1 e.2)
        (fun e he => sub_eq_zero.mpr (hz e he)) (ho z)
    have heq : ∀ x y, Edge G U x y → z (P.left x y) = z (P.left y x) :=
      on_edges (R := fun x y => z (P.left x y) = z (P.left y x))
        (fun _ _ h => h.symm) (fun e he => sub_eq_zero.mp (kill e he))
    exact (conn z heq i hi r hrr).trans (h0 r (by simp))
  have hlen : (E \ A).card + 1 ≤ P.faces.card := by
    rw [card_sdiff_of_subset hA]
    have := card_le_card hA
    omega
  have dualFree := free_of_connected
    (fun e he => inc (mem_reps.mp (mem_sdiff.mp he).1).1)
    (fun e he => inc (mem_reps.mp (mem_sdiff.mp he).1).1.flip) hrr hconn hlen
  obtain ⟨z,hz⟩ := dualFree (fun e => flux l e.1 e.2)
  let d : V × V → ℤ := fun e => flux l e.1 e.2 - diff P z e.1 e.2
  have orth : ∀ t : V → ℤ, ∑ e ∈ E, d e * (t e.1 - t e.2) = 0 := by
    intro t
    simp only [E,d,sub_mul,sum_sub_distrib,orth_flux hl hb t,ho z t,sub_self]
  have kill := forest_zero hA hfree d (fun e he => sub_eq_zero.mpr (hz e he).symm) orth
  refine ⟨z,on_edges (R := fun x y => flux l x y = diff P z x y) ?_ ?_⟩
  · intro x y he; unfold flux diff at *; omega
  · exact fun e he => sub_eq_zero.mp (kill e he)
end PW

