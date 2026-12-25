module
public import PlanarWords.Rotation
public import PlanarWords.Partitions

/-!
# The sharpness family of Theorem 8

Write t = n + 3. Start with the even wheel H A₀ B₀ A₁ B₁ ... .
Add Vᵢ on the outside of Bᵢ₋₁ Aᵢ. Join the new vertices in order
by a path, omitting the final link. This has 3t+1 vertices, 7t−1
edges, and t nontriangular faces.
-/
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset
abbrev I (n : ℕ) := Fin (n+3)

def last (n : ℕ) : I n := ⟨n+2,by omega⟩
variable {n : ℕ}

def nx (i : I n) : I n := ⟨if i.val = n+2 then 0 else i.val+1,by split <;> omega⟩
def pv (i : I n) : I n := ⟨if i.val = 0 then n+2 else i.val-1,by split <;> omega⟩

@[simp] theorem nx_pv (i : I n) : nx (pv i) = i := by
  apply Fin.ext; simp only [nx,pv]; split_ifs <;> omega
@[simp] theorem pv_nx (i : I n) : pv (nx i) = i := by
  apply Fin.ext; simp [nx,pv]; split_ifs <;> omega
@[simp] theorem nx_last : nx (last n) = 0 := by apply Fin.ext; simp [nx,last]
@[simp] theorem pv_zero : pv (0 : I n) = last n := by apply Fin.ext; simp [pv,last]
@[simp] theorem nx_ne (i : I n) : nx i ≠ i := by
  intro h; have := congrArg Fin.val h; simp [nx] at this; split_ifs at * <;> omega
@[simp] theorem pv_ne (i : I n) : pv i ≠ i := by
  intro h; have := congrArg nx h; exact nx_ne i ((nx_pv i).symm.trans this).symm
@[simp] theorem nx_ne_pv (i : I n) : nx i ≠ pv i := by
  intro h; have := congrArg Fin.val h; simp only [nx,pv] at this; split_ifs at * <;> omega
theorem nx_eq {i j : I n} : nx i = j ↔ i = pv j :=
  ⟨fun h => by rw [← h,pv_nx],fun h => by rw [h,nx_pv]⟩

theorem nx_val {i : I n} (hi : i ≠ last n) : (nx i).val = i.val + 1 := by
  have hh : i.val ≠ n + 2 := fun h => hi (Fin.ext h)
  simp [nx,hh]

def shift (n : ℕ) : I n ≃ I n := ⟨nx,pv,pv_nx,nx_pv⟩
theorem sum_nx {M : Type} [AddCommMonoid M] (f : I n → M) :
    (∑ i, f (nx i)) = ∑ i, f i := Equiv.sum_comp (shift n) f
theorem sum_pv {M : Type} [AddCommMonoid M] (f : I n → M) :
    (∑ i, f (pv i)) = ∑ i, f i := Equiv.sum_comp (shift n).symm f

theorem cycle_induction {R : I n → Prop} (h0 : R 0)
    (hs : ∀ i, i ≠ last n → R i → R (nx i)) (i : I n) : R i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact h0
  | succ i ih =>
    let j : I n := ⟨i,by omega⟩
    have hj : j ≠ last n := fun h => by
      have hh : i = n+2 := congrArg Fin.val h; omega
    rw [show (⟨i+1,hi⟩ : I n) = nx j from Fin.ext (nx_val hj).symm]
    exact hs j hj (ih _)

inductive Vertex (n : ℕ)
  | H
  | A (i : I n)
  | B (i : I n)
  | V (i : I n)
  deriving DecidableEq
open Vertex
abbrev Pt (n : ℕ) := Vertex n

instance vertices (n : ℕ) : Fintype (Pt n) where
  elems := {H} ∪ univ.image A ∪ univ.image B ∪ univ.image V
  complete v := by cases v <;> simp

theorem card_vertices (n : ℕ) : (univ : Finset (Pt n)).card = 3*(n+3)+1 := by
  change (({H} : Finset (Pt n)) ∪ univ.image A ∪ univ.image B ∪ univ.image V).card = _
  rw [card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint,
    card_image_of_injective _ (show Function.Injective (@A n) from fun i j h => by cases h; rfl),
    card_image_of_injective _ (show Function.Injective (@B n) from fun i j h => by cases h; rfl),
    card_image_of_injective _ (show Function.Injective (@V n) from fun i j h => by cases h; rfl)]
  · simp [I]; omega
  all_goals simp [Finset.disjoint_left]
  intro a; cases a <;> simp

def link : Pt n → Pt n → Prop
  | H, A _ | A _, H | H, B _ | B _, H => True
  | A i, B j | B j, A i => i = j ∨ i = nx j
  | A i, V j | V j, A i => i = j
  | B j, V i | V i, B j => i = nx j
  | V i, V j => i.val+1 = j.val ∨ j.val+1 = i.val
  | _, _ => False

def graph (n : ℕ) : SimpleGraph (Pt n) where
  Adj := link
  symm := by constructor; intro x y; cases x <;> cases y <;> simp [link,or_comm]
  loopless := by constructor; intro x; cases x <;> simp [link]

@[simp] theorem adj (a b : Pt n) : (graph n).Adj a b ↔ link a b := Iff.rfl
@[simp] theorem edge (a b : Pt n) : Edge (graph n) univ a b ↔ link a b :=
  ⟨fun e => e.adj,fun h => ⟨mem_univ _,mem_univ _,h⟩⟩

-- P and Q read colors 0,1,2. M reads them in reverse.
def P (i : I n) : ℕ := 4*i.val
def M (i : I n) : ℕ := 4*i.val+1
def Q (i : I n) : ℕ := 4*i.val+2
def T (i : I n) : ℕ := 4*i.val+3

def labels (n : ℕ) : Faces :=
  ((univ : Finset (I n)).image P ∪ univ.image (@M n) ∪ univ.image (@Q n))
def holes (n : ℕ) : Faces := univ.image (@T n)
def allFaces (n : ℕ) : Faces := labels n ∪ holes n

def side : Pt n → Pt n → ℕ
  | H, A i => P i
  | A i, H => M i
  | H, B i => M (nx i)
  | B i, H => P i
  | A i, B j => if i = j then P i else Q i
  | B j, A i => if i = j then T i else M i
  | V i, A _ => Q i
  | A i, V _ => T i
  | V _, B j => T j
  | B _, V i => Q i
  | V i, V j => if i.val < j.val then T i else T (last n)
  | _, _ => 0

def surface (n : ℕ) : Surface (Pt n) := ⟨allFaces n,side⟩
theorem inc (x y : Pt n) (e : Edge (graph n) univ x y) : side x y ∈ allFaces n := by
  rw [edge] at e
  cases x <;> cases y <;> simp [link] at e <;>
    simp only [side] <;> (try split_ifs) <;> simp [allFaces,labels,holes]

theorem cases_labels {i : ℕ} (h : i ∈ labels n) :
    (∃ j : I n, P j = i) ∨ (∃ j : I n, M j = i) ∨ (∃ j : I n, Q j = i) := by
  simpa [labels,or_assoc] using h

theorem disjoint_faces (n : ℕ) : Disjoint (labels n) (holes n) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hj
  rcases cases_labels hi with ⟨b,hb⟩|⟨b,hb⟩|⟨b,hb⟩ <;> simp [P,M,Q,T] at hb <;> omega

theorem labels_sum (f : ℕ → ℤ) :
    (∑ j ∈ labels n, f j) = ∑ i : I n, (f (P i) + f (M i) + f (Q i)) := by
  have hd : Disjoint (univ.image (@P n)) (univ.image (@M n)) := by
    simp [disjoint_left,P,M]; intros; omega
  have hd' : Disjoint (univ.image (@P n) ∪ univ.image (@M n)) (univ.image (@Q n)) := by
    rw [disjoint_union_left]
    constructor <;> simp [disjoint_left,P,M,Q] <;> intros <;> omega
  unfold labels
  rw [sum_union hd',sum_union hd,sum_image,sum_image,sum_image,sum_add_distrib,sum_add_distrib]
  all_goals intro i _ j _ h; apply Fin.ext; simp only [P,M,Q] at h; omega

theorem holes_sum (f : ℕ → ℤ) : (∑ j ∈ holes n, f j) = ∑ i : I n, f (T i) := by
  unfold holes; rw [sum_image]
  intro i _ j _ h; apply Fin.ext; unfold T at h; omega

theorem labels_card (n : ℕ) : (labels n).card = 3*(n+3) := by
  have h := labels_sum (n := n) (fun _ => 1)
  simp [I] at h; omega

theorem holes_card (n : ℕ) : (holes n).card = n+3 := by
  have h := holes_sum (n := n) (fun _ => 1)
  simp [I] at h; omega

theorem faces_card (n : ℕ) : (allFaces n).card = 4*(n+3) := by
  rw [allFaces,card_union_of_disjoint (disjoint_faces n),labels_card,holes_card]
  omega
end PW.Wheel

