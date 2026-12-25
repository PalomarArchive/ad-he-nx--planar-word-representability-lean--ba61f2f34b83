module
public import PlanarWords.WheelCost
public import PlanarWords.WheelData

/-! Eliminating the dual faces in the wheel.
The complement of the set hit by a dual edge counts that edge
exactly when both endpoints lie in the omitted set. -/
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset Vertex
variable {n : ℕ}

theorem internal (S : Faces) :
    (D n).m - (D n).g ((D n).F \ S) =
      ∑ e ∈ reps (graph n) univ, mark (side e.1 e.2) S * mark (side e.2 e.1) S := by
  have hm : (D n).m = ∑ _e ∈ (D n).E, (1 : ℤ) := by simp [Net.m]
  rw [hm,Net.g,hits,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  change 1 - touched ((D n).L e) ((D n).R e) ((D n).F \ S) =
    mark ((D n).L e) S * mark ((D n).R e) S
  simp only [mark,touched,mem_sdiff,(D n).left e he,(D n).right e he,true_and]
  split_ifs <;> grind

theorem internal_minus (S : Faces) :
    (D n).m - (D n).g ((D n).F \ S) - mass values (labels n ∩ S) =
      ∑ i, (disk (selected n S) (fun j => mark (P j) S) (fun j => mark (M j) S)
        (fun j => mark (Q j) S) i + star (selected n S) i) := by
  let c : Pt n → Pt n → ℤ := fun x y => mark (side x y) S * mark (side y x) S
  have hm : mass values (labels n ∩ S) =
      ∑ i : I n, (2 * mark (P i) S + mark (M i) S + 2 * mark (Q i) S) := by
    have hh := labels_sum (n := n) (fun j => if j ∈ S then values j else 0)
    rw [← sum_filter,filter_mem_eq_inter] at hh
    rw [mass,hh]
    apply sum_congr rfl; intro i _
    simp [mark,mul_ite]
  have hc (i : I n) :
      (if i ≠ last n then c (V i) (V (nx i)) else 0) = star (selected n S) i := by
    by_cases h : i = last n
    · simp [star,h]
    have hn := nx_val h
    simp only [star,c,side,ite_eq_left h,ite_eq_left (show i.val < (nx i).val by omega),
      ite_eq_right (show ¬(nx i).val < i.val by omega),bit,selected_mem,mark]
  rw [internal,hm]
  change (∑ e ∈ reps (graph n) univ, c e.1 e.2) - _ = _
  rw [formula c (fun _ _ => mul_comm _ _),← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [hc]
  have hb (j : I n) : bit (selected n S) j = mark (T j) S := by simp [bit,mark]
  simp only [c,side,↓reduceIte,ite_eq_right (pv_ne i).symm,disk,hb]
  exact add_sub_right_comm _ _ _

theorem partition_lower_both {X : Faces} (h : X ⊆ holes n) (hn : X ≠ ∅) (hp : X ≠ holes n) :
    (D n).K (labels n) values - 2*X.card + (if 2 ≤ X.card then 1 else 0) ≤
      (D n).bound (labels n) values (holes n \ X) ∧
    (D n).K (labels n) values - 2 - ((X.card - 2 : ℕ) : ℤ) - ∑ i, star (selected n X) i ≤
      (D n).bound (labels n) values (holes n \ X) := by
  have hn' : holes n \ X ≠ ∅ := by
    intro he
    exact hp (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp he))
  have hp' : holes n \ X ≠ (D n).T (labels n) := by rw [terminals]; fsets
  obtain ⟨L,hL,he⟩ := (D n).attain hn' hp' values
  let S := X ∪ (labels n \ L)
  have heq : (D n).F \ S = (holes n \ X) ∪ L := by
    change (labels n ∪ holes n) \ S = _
    have := disjoint_faces n
    unfold S; fsets
  have hmass : mass values (labels n) = mass values (labels n ∩ S) + mass values L := by
    have := disjoint_faces n
    rw [← mass_union values (show Disjoint (labels n ∩ S) L by unfold S; fsets)]
    congr 1; unfold S; fsets
  have hsel : selected n S = selected n X := by
    ext i
    have hh : T i ∉ labels n := disjoint_left.mp (disjoint_faces n).symm
      (show T i ∈ holes n by simp [holes])
    simp [S,hh]
  have hc := selected_card h
  have hi : (selected n X).Nonempty := by
    rw [← card_pos,hc]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  have hj : selected n X ≠ univ := by
    intro hh
    have := selected_image h
    rw [hh] at this
    exact hp this.symm
  have hmark (i : ℕ) : mark i S = 0 ∨ mark i S = 1 := by unfold mark; split <;> simp
  have hh := cost_le (selected n X) hi hj (fun j => mark (P j) S)
    (fun j => mark (M j) S) (fun j => mark (Q j) S)
    (fun i => hmark _) (fun i => hmark _) (fun i => hmark _)
  have eq := internal_minus (n:=n) S
  rw [heq,hsel] at eq
  rw [← eq,hc] at hh
  have hd := disk_le (selected n X) (fun j => mark (P j) S)
    (fun j => mark (M j) S) (fun j => mark (Q j) S)
    (fun i => hmark _) (fun i => hmark _) (fun i => hmark _)
  have hl := interior_le _ hi hj
  rw [hc] at hl
  rw [sum_add_distrib] at eq
  rw [he,Net.raw,Net.K]; constructor <;> omega

theorem partition_lower {X : Faces} (h : X ⊆ holes n) (hn : X ≠ ∅) (hp : X ≠ holes n) :
    (D n).K (labels n) values - 2*X.card + (if 2 ≤ X.card then 1 else 0) ≤
      (D n).bound (labels n) values (holes n \ X) :=
  (partition_lower_both h hn hp).1

theorem passes_smaller (l : List Faces) (h : Parts (holes n) l) (h₂ : 2 ≤ l.length)
    (ht : l.length < (holes n).card) :
    Checks (holes n) ((D n).K (labels n) values) ((D n).bound (labels n) values) l :=
  shorter (total n) (fun _ => partition_lower) h h₂ ht
end PW.Wheel

