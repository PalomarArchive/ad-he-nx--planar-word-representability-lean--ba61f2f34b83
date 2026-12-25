module
public import PlanarWords.WheelPlane
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset Vertex
variable {n : ℕ}

@[simp] theorem P_inj (i j : I n) : P i = P j ↔ i = j := by
  constructor
  · intro h; apply Fin.ext; unfold P at h; omega
  · rintro rfl; rfl
@[simp] theorem P_ne_M (i j : I n) : P i ≠ M j := by unfold P M; omega
@[simp] theorem P_ne_Q (i j : I n) : P i ≠ Q j := by unfold P Q; omega
@[simp] theorem P_ne_T (i j : I n) : P i ≠ T j := by unfold P T; omega
@[simp] theorem M_ne_P (i j : I n) : M i ≠ P j := by unfold M P; omega
@[simp] theorem M_inj (i j : I n) : M i = M j ↔ i = j := by
  constructor
  · intro h; apply Fin.ext; unfold M at h; omega
  · rintro rfl; rfl
@[simp] theorem M_ne_Q (i j : I n) : M i ≠ Q j := by unfold M Q; omega
@[simp] theorem M_ne_T (i j : I n) : M i ≠ T j := by unfold M T; omega
@[simp] theorem Q_ne_P (i j : I n) : Q i ≠ P j := by unfold Q P; omega
@[simp] theorem Q_ne_M (i j : I n) : Q i ≠ M j := by unfold Q M; omega
@[simp] theorem Q_inj (i j : I n) : Q i = Q j ↔ i = j := by
  constructor
  · intro h; apply Fin.ext; unfold Q at h; omega
  · rintro rfl; rfl
@[simp] theorem Q_ne_T (i j : I n) : Q i ≠ T j := by unfold Q T; omega
@[simp] theorem T_ne_P (i j : I n) : T i ≠ P j := by unfold T P; omega
@[simp] theorem T_ne_M (i j : I n) : T i ≠ M j := by unfold T M; omega
@[simp] theorem T_ne_Q (i j : I n) : T i ≠ Q j := by unfold T Q; omega
@[simp] theorem T_inj (i j : I n) : T i = T j ↔ i = j := by
  constructor
  · intro h; apply Fin.ext; unfold T at h; omega
  · rintro rfl; rfl

theorem different (x y : Pt n) (e : Edge (graph n) univ x y) : side x y ≠ side y x := by
  cases x <;> cases y <;> simp [link] at e <;> simp only [side] <;>
    (try split_ifs) <;> simp [last,Fin.ext_iff] <;> omega

theorem rim_P (i : I n) : List.Perm ((surface n).rim (graph n) univ {P i})
    (triangle H (A i) (B i)) := by
  apply (List.perm_ext_iff_of_nodup ((surface n).nodup _ _ _) (by simp [triangle])).mpr
  rintro ⟨x,y⟩
  cases x <;> cases y <;> simp [surface,link,side,triangle,ite_eq_iff]
  grind [nx_pv,pv_nx,nx_ne,pv_ne]

theorem rim_M (i : I n) : List.Perm ((surface n).rim (graph n) univ {M i})
    (triangle H (B (pv i)) (A i)) := by
  apply (List.perm_ext_iff_of_nodup ((surface n).nodup _ _ _) (by simp [triangle])).mpr
  rintro ⟨x,y⟩
  cases x <;> cases y <;> simp [surface,link,side,triangle,ite_eq_iff] <;>
    grind [nx_pv,pv_nx,nx_ne,pv_ne]

theorem rim_Q (i : I n) : List.Perm ((surface n).rim (graph n) univ {Q i})
    (triangle (V i) (A i) (B (pv i))) := by
  apply (List.perm_ext_iff_of_nodup ((surface n).nodup _ _ _) (by simp [triangle])).mpr
  rintro ⟨x,y⟩
  cases x <;> cases y <;> simp [surface,link,side,triangle,ite_eq_iff] <;>
    grind [nx_pv,pv_nx,nx_ne,pv_ne]

theorem leftP (i : I n) : Facial (surface n) (graph n) univ H (A i) (B i) :=
  ⟨P i,by simp [surface,allFaces,labels],rim_P i⟩

theorem leftM (i : I n) : Facial (surface n) (graph n) univ H (B (pv i)) (A i) :=
  ⟨M i,by simp [surface,allFaces,labels],rim_M i⟩

theorem leftQ (i : I n) : Facial (surface n) (graph n) univ (V i) (A i) (B (pv i)) :=
  ⟨Q i,by simp [surface,allFaces,labels],rim_Q i⟩

theorem not_hole (i : I n) : T i ∉ (surface n).W (graph n) univ := by
  intro hi
  have he : (A i,V i) ∈ (surface n).rim (graph n) univ {T i} := by
    simp [surface,link,side]
  obtain ⟨z,t,h⟩ := face_on_edge (plane n) hi he
  have he' : (B i,A i) ∈ (surface n).rim (graph n) univ {T i} := by
    simp [surface,link,side]
  have hh := h.subset he'
  simp [triangle] at hh
  subst z
  have h' := t.2.1
  simp [link,(nx_ne i).symm] at h'

theorem white (n : ℕ) : (surface n).W (graph n) univ = labels n := by
  ext i
  constructor
  · intro hi
    have hh : i ∈ allFaces n := (mem_W.mp hi).1
    rcases mem_union.mp hh with h|h
    · exact h
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact False.elim (not_hole a hi)
  · intro hi
    refine mem_W.mpr ⟨mem_union_left _ hi,?_⟩
    rcases cases_labels hi with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
    · exact (rim_P a).length_eq
    · exact (rim_M a).length_eq
    · exact (rim_Q a).length_eq

theorem black (n : ℕ) : (surface n).faces \ (surface n).W (graph n) univ = holes n := by
  rw [white]
  change (labels n ∪ holes n) \ labels n = holes n
  have := disjoint_faces n
  fsets

def col : Pt n → ℕ
  | H | V _ => 0
  | A _ => 1
  | B _ => 2
theorem col_bound (x : Pt n) : col x ≤ 2 := by cases x <;> simp [col]

theorem chord (i j : I n) (z : Pt n) : ¬Tri (graph n) univ (V i) (V j) z := by
  intro h
  cases z <;> simp [Tri,link] at h <;> grind

theorem colorful {x y z : Pt n} (t : Tri (graph n) univ x y z) : col x ≠ col y := by
  have h := t.1
  cases x <;> cases y <;> simp [link] at h <;> simp [col]
  exact chord _ _ z t

theorem same_color {x y a b : Pt n} (p : Tri (graph n) univ x y a)
    (q : Tri (graph n) univ x y b) : col a = col b := by
  have := col_bound x; have := col_bound y; have := col_bound a; have := col_bound b
  have := colorful p; have := colorful p.rot; have := colorful p.rot.rot
  have := colorful q.rot; have := colorful q.rot.rot
  omega

theorem no_four (n : ℕ) : NoFour (graph n) univ := by
  intro x y a b p q e
  have t : Tri (graph n) univ a b x := ⟨⟨mem_univ _,mem_univ _,e⟩,q.2.2,p.2.2.flip⟩
  exact colorful t (same_color p q)

def IsFace (x y z : Pt n) : Prop :=
  Facial (surface n) (graph n) univ x y z ∨ Facial (surface n) (graph n) univ y x z

theorem rotate {x y z : Pt n} (h : IsFace x y z) : IsFace y z x := by
  rcases h with ⟨i,hi,h⟩|⟨i,hi,h⟩
  · exact .inl ⟨i,hi,h.trans (triangle_rot _ _ _)⟩
  · exact .inr ⟨i,hi,(h.trans (triangle_rot _ _ _)).trans (triangle_rot _ _ _)⟩
theorem flip {x y z : Pt n} (h : IsFace x y z) : IsFace y x z := h.symm

theorem on_hub {x y : Pt n} (t : Tri (graph n) univ H x y) : IsFace H x y := by
  cases x <;> cases y <;> simp [Tri,link] at t
  · rename_i i j
    rcases t with rfl|rfl
    · exact .inl (leftP _)
    · have h := leftM (nx j)
      rw [pv_nx] at h
      exact rotate (flip (.inl h))
  · rename_i i j
    rcases t with h|h
    · subst j; exact rotate (flip (.inl (leftP i)))
    · subst j; have h := leftM (nx i)
      rw [pv_nx] at h
      exact .inl h

theorem on_mark (i : I n) {x y : Pt n} (t : Tri (graph n) univ (V i) x y) :
    IsFace (V i) x y := by
  have hx (j : I n) : x ≠ V j := by intro h; subst x; exact chord _ _ _ t
  have hy (j : I n) : y ≠ V j := by intro h; subst y; exact chord _ _ _ t.rot.rot
  cases x <;> cases y <;> simp [Tri,link] at hx hy t
  · rename_i j k
    have e : j = i := t.1
    have d : k = pv i := nx_eq.mp t.2.2.symm
    rw [e,d]
    exact .inl (leftQ i)
  · rename_i j k
    have e : k = i := t.2.2
    have d : j = pv i := nx_eq.mp t.1.symm
    rw [e,d]
    exact rotate (flip (.inl (leftQ i)))

theorem facial (x y z : Pt n) (t : Tri (graph n) univ x y z) : IsFace x y z := by
  have zero {a b c : Pt n} (h : col a = 0) (p : Tri (graph n) univ a b c) :
      IsFace a b c := by
    cases a with
    | H => exact on_hub p
    | V i => exact on_mark i p
    | _ => simp [col] at h
  by_cases hx : col x = 0
  · exact zero hx t
  by_cases hy : col y = 0
  · exact rotate (rotate (zero hy t.rot))
  have hz : col z = 0 := by
    have := col_bound x; have := col_bound y; have := col_bound z
    have := colorful t; have := colorful t.rot; have := colorful t.rot.rot
    omega
  exact rotate (zero hz t.rot.rot)

theorem terminal (n : ℕ) : Terminal (surface n) (graph n) univ :=
  ⟨plane n,different,no_four n,facial⟩
end PW.Wheel

