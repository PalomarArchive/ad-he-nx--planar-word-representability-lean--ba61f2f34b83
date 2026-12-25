module
public import PlanarWords.Simple
public import PlanarWords.Real
public import PlanarWords.Euler

/-! Face weights of total zero evaluate integer boundary chains. Adding
a constant to the winding function does not change this evaluation. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U A : Finset V}
  {l k : Darts V} {P : Surface V} {b : RealVector} {B : Darts V → ℝ}
  {x y : V}

def Circ (G : SimpleGraph V) (U : Finset V) (l : Darts V) := Legal G U l ∧ Balanced l

omit [DecidableEq V] in
theorem Walk.circ (p : Walk G U x x l) : Circ G U l := ⟨p.legal,p.balanced⟩

omit [DecidableEq V] in
theorem Circ.up (p : Circ G A l) (ha : A ⊆ U) : Circ G U l :=
  ⟨fun e he => (p.1 e he).up ha,p.2⟩

omit [DecidableEq V] in
theorem Circ.add (p : Circ G U l) (q : Circ G U k) : Circ G U (l ++ k) :=
  ⟨fun e he => (List.mem_append.mp he).elim (p.1 e) (q.1 e),
    fun t => by rw [wt_append,p.2 t,q.2 t,add_zero]⟩

omit [DecidableEq V] in
theorem Circ.perm (p : Circ G U l) (he : List.Perm l k) : Circ G U k :=
  ⟨fun e h => p.1 e (he.symm.subset h),fun t => (wt_perm he.symm _).trans (p.2 t)⟩

theorem Circ.zero (p : Circ G U l) (hn : ¬ Edge G U x y) : flux l x y = 0 := by
  have ha : (x,y) ∉ l := fun h => hn (p.1 _ h)
  have hb : (y,x) ∉ l := fun h => hn (p.1 _ h).flip
  simp [flux,List.count_eq_zero.mpr ha,List.count_eq_zero.mpr hb]

theorem flux_add (l k : Darts V) (a b : V) : flux (l ++ k) a b = flux l a b + flux k a b := by
  simp only [flux,List.count_append,Nat.cast_add]; omega

structure Coherent (G : SimpleGraph V) (U : Finset V) (B : Darts V → ℝ) : Prop where
  empty : B [] = 0
  add : ∀ ⦃l k⦄, Circ G U l → Circ G U k → B (l ++ k) = B l + B k
  eq : ∀ ⦃l k⦄, Circ G U l → Circ G U k →
    (∀ x y, Edge G U x y → flux l x y = flux k x y) → B l = B k

theorem Coherent.down (h : Coherent G U B) (ha : A ⊆ U) : Coherent G A B := by
  refine ⟨h.empty,fun _ _ p q => h.add (p.up ha) (q.up ha),?_⟩
  intro l k p q he
  apply h.eq (p.up ha) (q.up ha)
  intro x y _
  by_cases ht : Edge G A x y
  · exact he _ _ ht
  rw [p.zero ht,q.zero ht]

theorem Coherent.perm (h : Coherent G U B) (p : Circ G U l) (he : List.Perm l k) :
    B l = B k := h.eq p (p.perm he) (fun u v _ => flux_perm he u v)

def Winds (P : Surface V) (G : SimpleGraph V) (U : Finset V) (l : Darts V) (z : Vector) :=
  ∀ x y, Edge G U x y → flux l x y = diff P z x y

def evaluate (F : Faces) (b : RealVector) (z : Vector) : ℝ := ∑ i ∈ F, (z i : ℝ) * b i

theorem eval_unique (p : Plane P G U) (hb : total b P.faces = 0) {z z' : Vector}
    (h : ∀ x y, Edge G U x y → diff P z x y = diff P z' x y) :
    evaluate P.faces b z = evaluate P.faces b z' := by
  rcases P.faces.eq_empty_or_nonempty with he|⟨r,hr⟩
  · simp [evaluate,he]
  have hc : ∀ i ∈ P.faces, z i - z' i = z r - z' r := by
    intro i hi
    apply p.connected (fun i => z i - z' i) _ i hi r hr
    intro x y e
    have := h x y e
    unfold diff at this; omega
  apply sub_eq_zero.mp
  rw [evaluate,evaluate,← sum_sub_distrib]
  calc
    _ = ∑ i ∈ P.faces, ((z r - z' r : ℤ) : ℝ) * b i := by
      apply sum_congr rfl
      intro i hi
      rw [← hc i hi,Int.cast_sub,sub_mul]
    _ = 0 := by rw [← mul_sum,show (∑ i ∈ P.faces, b i) = 0 from hb,mul_zero]

def Evaluates (P : Surface V) (G : SimpleGraph V) (U : Finset V) (b : RealVector)
    (B : Darts V → ℝ) :=
  ∀ l, Circ G U l → ∀ z, Winds P G U l z → B l = evaluate P.faces b z

theorem evaluation (p : Plane P G U) (hb : total b P.faces = 0) :
    ∃ B, Coherent G U B ∧ Evaluates P G U b B := by
  classical
  let B (l : Darts V) := if h : Circ G U l then
    evaluate P.faces b (p.winding l h.1 h.2).choose else 0
  have ev : Evaluates P G U b B := by
    intro l hl z hz
    unfold B
    rw [dite_eq_left hl]
    apply eval_unique p hb
    intro x y e
    exact ((p.winding l hl.1 hl.2).choose_spec x y e).symm.trans (hz x y e)
  refine ⟨B,⟨?_,?_,?_⟩,ev⟩
  · have h0 : Circ G U [] := ⟨by simp [Legal],by simp [Balanced]⟩
    rw [ev [] h0 (fun _ => 0) (by intro x y _; simp [flux,diff])]
    simp [evaluate]
  · intro l k hl hk
    obtain ⟨z,hz⟩ := p.winding l hl.1 hl.2
    obtain ⟨u,hu⟩ := p.winding k hk.1 hk.2
    have ht : Winds P G U (l ++ k) (fun i => z i + u i) := by
      intro x y e
      rw [flux_add,hz _ _ e,hu _ _ e,diff]; omega
    rw [ev _ (hl.add hk) _ ht,ev _ hl _ hz,ev _ hk _ hu]
    simp [evaluate,add_mul,sum_add_distrib]
  · intro l k hl hk he
    obtain ⟨z,hz⟩ := p.winding l hl.1 hl.2
    rw [ev _ hl _ hz,ev _ hk z (fun x y e => (he x y e).symm.trans (hz _ _ e))]

def facesOf (P : Surface V) (G : SimpleGraph V) (U : Finset V) (B : Darts V → ℝ) :
    RealVector := fun i => B (P.rim G U {i})

theorem Plane.rim_circ (p : Plane P G U) (S : Faces) : Circ G U (P.rim G U S) :=
  ⟨P.legal _ _ _,p.balance S⟩

theorem Coherent.rim (h : Coherent G U B) (p : Plane P G U) (S : Faces) :
    B (P.rim G U S) = total (facesOf P G U B) S := by
  induction S using Finset.induction_on with
  | empty => simp [Surface.rim,h.empty,total]
  | @insert i S hn ih =>
    have hh := h.eq (p.rim_circ (insert i S)) ((p.rim_circ {i}).add (p.rim_circ S)) (by
      intro x y e
      rw [flux_add,flux_rim _ e,flux_rim _ e,flux_rim _ e]
      simp only [mark,mem_insert,mem_singleton]
      split_ifs <;> grind)
    rw [hh,h.add (p.rim_circ _) (p.rim_circ _),ih,total,total,sum_insert hn]
    rfl

theorem Coherent.sum_zero (h : Coherent G U B) (p : Plane P G U) :
    total (facesOf P G U B) P.faces = 0 := by
  rw [← h.rim p]
  have h0 : Circ G U [] := ⟨by simp [Legal],by simp [Balanced]⟩
  rw [h.eq (p.rim_circ _) h0 (by
    intro x y e; rw [flux_rim _ e]; simp [mark,p.incident e,p.incident e.flip,flux]),h.empty]
end PW

