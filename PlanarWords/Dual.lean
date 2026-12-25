module
public import PlanarWords.Cuts

/-! Pairing opposite darts turns the sphere map into the dual
multigraph. A forward primal edge selects its left face as dual tail. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {w : Weight V} {t : V × V → ℕ} {S : Faces}

def ref (x y : V) := Fintype.equivFin V x < Fintype.equivFin V y
instance decRef (x y : V) : Decidable (ref x y) := by unfold ref; infer_instance

omit [DecidableEq V] in
theorem revRef {x y : V} (hne : x ≠ y) : ref y x ↔ ¬ ref x y := by
  have hh := (Fintype.equivFin V).injective.ne hne
  unfold ref
  exact ⟨fun h => not_lt_of_ge h.le,fun h => (le_of_not_gt h).lt_of_ne hh.symm⟩

def reps (G : SimpleGraph V) (U : Finset V) :=
  (darts G U).filter fun e => ref e.1 e.2

omit [DecidableEq V] in
@[simp] theorem mem_reps {e : V × V} :
    e ∈ reps G U ↔ Edge G U e.1 e.2 ∧ ref e.1 e.2 := by simp [reps]

omit [DecidableEq V] in
theorem pairDarts (G : SimpleGraph V) (U : Finset V) (c : V × V → ℤ) :
    ∑ e ∈ darts G U, c e = ∑ e ∈ reps G U, (c e + c e.swap) := by
  rw [sum_add_distrib,← sum_filter_add_sum_filter_not (darts G U) (fun e => ref e.1 e.2) c]
  congr 1
  refine sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have hh := mem_darts.mp he
    apply mem_reps.mpr; exact ⟨hh.flip,(revRef hh.ne).mpr h⟩
  · intro e he
    obtain ⟨h,hh⟩ := mem_reps.mp he
    apply mem_filter.mpr; rw [mem_darts]; exact ⟨h.flip, (revRef h.flip.ne).mp hh⟩
  all_goals intros; rfl

namespace Plane
variable (p : Plane P G U)

def net (p : Plane P G U) : Net (V × V) where
  F := P.faces
  E := reps G U
  L e := P.left e.1 e.2
  R e := P.left e.2 e.1
  left _e he := p.incident (mem_reps.mp he).1
  right _e he := p.incident (mem_reps.mp he).1.flip

def Matches (p : Plane P G U) (w : Weight V) (t : V × V → ℕ) :=
  ∀ e ∈ p.net.E, (w e.1 e.2 = 0 ∧ t e = p.net.L e) ∨ (w e.1 e.2 = 1 ∧ t e = p.net.R e)

include p in
theorem tail_of_orient (o : Orient G U w) :
    ∃ t, p.net.tails t ∧ p.Matches w t := by
  let t (e : V × V) := if w e.1 e.2 = 0 then p.net.L e else p.net.R e
  refine ⟨t,?_,?_⟩
  · intro e _; unfold t; split <;> simp
  intro e he
  rcases o.bit (mem_reps.mp he).1 with h|h
  · exact .inl ⟨h,by simp [t,h]⟩
  · exact .inr ⟨h,by simp [t,h]⟩

theorem orient_of_tail (ht : p.net.tails t) : ∃ w, Orient G U w ∧ p.Matches w t := by
  let d (x y : V) : ℤ := if t (x,y) = P.left x y then 0 else 1
  let w : Weight V := fun x y => if ref x y then d x y else 1 - d y x
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro a b _
    unfold w d; split_ifs <;> omega
  · intro a b e
    unfold w
    have := revRef e.ne
    split_ifs <;> grind
  intro e he
  have hr := (mem_reps.mp he).2
  change (_ ∧ t e = P.left e.1 e.2) ∨ (_ ∧ t e = P.left e.2 e.1)
  by_cases hh : t e = P.left e.1 e.2
  · left; exact ⟨by simp [w,hr,d,hh],hh⟩
  · right; exact ⟨by simp [w,hr,d,hh],(ht e he).resolve_left hh⟩

def cost (P : Surface V) (S : Faces) (w : Weight V) (e : V × V) : ℤ :=
  if P.left e.1 e.2 ∈ S ∧ P.left e.2 e.1 ∉ S then w e.1 e.2 else 0

omit [DecidableEq V] in
theorem rim_weight (P : Surface V) (G : SimpleGraph V) (U : Finset V) (S : Faces) (w : Weight V) :
    wt w (P.rim G U S) =
      ∑ e ∈ reps G U, (cost P S w e + cost P S w e.swap) := by
  rw [← pairDarts G U (cost P S w)]
  unfold Surface.rim wt
  rw [sum_map_toList,sum_filter]; rfl

theorem identity (o : Orient G U w) (hm : p.Matches w t) (S : Faces) :
    wt w (P.rim G U S) = p.net.g S - mass (loadAt p.net.E t) S := by
  rw [rim_weight,mass_load,Net.g,hits,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  have h := o.rev (mem_reps.mp he).1
  rcases hm e he with ⟨hw,ht⟩ | ⟨hw,ht⟩
  all_goals
    simp only [cost,Prod.fst_swap,Prod.snd_swap,touched,mark,ht,net] at *
    split_ifs <;> grind

theorem rim_size (S : Faces) : ((P.rim G U S).length : ℤ) = p.net.size S := by
  have ones : ∀ l : Darts V, wt (fun _ _ => 1) l = (l.length : ℤ) := by
    intro l; induction l with
    | nil => simp
    | cons e l ih => obtain ⟨x,y⟩ := e; rw [wt_cons,ih,List.length_cons]; omega
  rw [← ones,rim_weight,Net.size_sum]
  apply sum_congr rfl
  intro e he
  have l := p.net.left e he
  have r := p.net.right e he
  simp only [cost,Net.boundary,touched,Prod.fst_swap,Prod.snd_swap,net,mem_sdiff] at *
  split_ifs <;> grind

theorem degree_eq (i : ℕ) (hn : ∀ x y, Edge G U x y → P.left x y ≠ P.left y x) :
    p.net.degree i = p.net.size {i} := by
  rw [Net.size_sum,Net.degree,loadAt,loadAt,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have l := p.net.left e he
  have r := p.net.right e he
  have h := hn _ _ (mem_reps.mp he).1
  simp only [Net.boundary,touched,mark,net,mem_sdiff,mem_singleton] at *
  split_ifs <;> grind
end Plane
end PW

