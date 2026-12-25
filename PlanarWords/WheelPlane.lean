module
public import PlanarWords.WheelSum
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset Vertex
variable {n : ℕ}

theorem ortho (z : Vector) : Orthogonal (graph n) univ (diff (surface n) z) := by
  intro r
  let c : Pt n → Pt n → ℤ := fun x y => (z (side x y)-z (side y x))*(r x-r y)
  let f : I n → ℤ := fun i => z (M i) * (r (B (pv i)) - r H)
  let g : I n → ℤ := fun i => z (T i) * (r (B i) - r (V (nx i)))
  let k : I n → ℤ := fun i => z (T (last n)) * r (V i)
  change ∑ e ∈ reps (graph n) univ, c e.1 e.2 = 0
  rw [formula c (by intros; unfold c; ring)]
  have he (i : I n) :
      (if i ≠ last n then c (V i) (V (nx i)) else 0) =
        (z (T i) - z (T (last n))) * (r (V i)-r (V (nx i))) := by
    by_cases h : i = last n
    · simp [h]
    · have h' := nx_val h
      simp only [c,side,ite_eq_left h,ite_eq_left (show i.val < (nx i).val by omega),
        ite_eq_right (show ¬(nx i).val < i.val by omega)]
  calc
    _ = ∑ i, (f i - f (nx i) + (g i - g (pv i)) + (k (nx i)-k i)) := by
      apply sum_congr rfl
      intro i _
      rw [he]
      simp only [f,g,k,c,side,↓reduceIte,ite_eq_right (pv_ne i).symm,pv_nx,nx_pv]
      ring
    _ = 0 := by simp only [sum_add_distrib,sum_sub_distrib,sum_nx f,sum_nx k,sum_pv g]; ring

theorem at_hub (z : Vector)
    (h : ∀ y, Edge (graph n) univ H y → z (side H y) = z (side y H)) (i : I n) :
    z (P i) = z (P (0 : I n)) ∧ z (M i) = z (P (0 : I n)) := by
  have ha (j : I n) : z (P j) = z (M j) := h (A j) (by simp [link])
  have hb (j : I n) : z (M (nx j)) = z (P j) := h (B j) (by simp [link])
  apply cycle_induction (R := fun j => z (P j) = z (P (0 : I n)) ∧ z (M j) = z (P (0 : I n)))
  · exact ⟨rfl,(ha 0).symm⟩
  · intro j _ hj
    exact ⟨(ha _).trans ((hb j).trans hj.1), (hb j).trans hj.1⟩

theorem conn (z : Vector)
    (h : ∀ x y, Edge (graph n) univ x y → z (side x y) = z (side y x)) :
    ∀ i ∈ allFaces n, ∀ j ∈ allFaces n, z i = z j := by
  have hq (i : I n) : z (Q i) = z (P (0 : I n)) := by
    have := h (A i) (B (pv i)) (by simp [link])
    simp [side,(pv_ne i).symm] at this
    exact this.trans (at_hub z (h H) i).2
  have hall (j : ℕ) (hj : j ∈ allFaces n) : z j = z (P (0 : I n)) := by
    rcases mem_union.mp hj with h'|h'
    · rcases cases_labels h' with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
      · exact (at_hub z (h H) i).1
      · exact (at_hub z (h H) i).2
      · exact hq i
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
      exact (h (A i) (V i) (by simp [link])).trans (hq i)
  exact fun i hi j hj => (hall i hi).trans (hall j hj).symm

theorem at_vertex (z : Vector) (x : Pt n)
    (h : ∀ y, Edge (graph n) univ x y → z (side x y) = z (side y x)) :
    ∃ r, ∀ y, Edge (graph n) univ x y → z (side x y) = z r := by
  cases x with
  | H =>
    refine ⟨P (0 : I n),?_⟩
    intro y e
    cases y with
    | A i => exact (at_hub z h i).1
    | B i => exact (at_hub z h (nx i)).2
    | _ => simp [link] at e
  | A i =>
    have h₁ : z (M i) = z (P i) := h H (by simp [link])
    have h₂ : z (P i) = z (T i) := by simpa [side] using h (B i) (by simp [link])
    have h₃ : z (T i) = z (Q i) := h (V i) (by simp [link])
    refine ⟨P i,?_⟩
    intro y e
    cases y <;> simp [link] at e <;> simp [side] <;> (try split) <;> grind
  | B i =>
    have h₁ : z (P i) = z (M (nx i)) := h H (by simp [link])
    have h₂ : z (T i) = z (P i) := by simpa [side] using h (A i) (by simp [link])
    have h₃ : z (Q (nx i)) = z (T i) := h (V (nx i)) (by simp [link])
    refine ⟨P i,?_⟩
    intro y e
    cases y <;> simp [link] at e <;> simp [side] <;> (try split) <;> grind
  | V i =>
    have h₁ : z (Q i) = z (T i) := h (A i) (by simp [link])
    have h₂ : z (T (pv i)) = z (Q i) := h (B (pv i)) (by simp [link])
    refine ⟨Q i,?_⟩
    intro y e
    cases y with
    | H => simp [link] at e
    | A j => rfl
    | B j =>
      have he : pv i = j := by rw [show i = nx j from e.adj,pv_nx]
      exact he ▸ h₂
    | V j =>
      have he := h (V j) e
      simp only [edge,link] at e
      rcases e with e|e
      · simp only [side,ite_eq_left (show i.val < j.val by omega)]; exact h₁.symm
      · rw [he]
        have hj := (linear_step j i).mpr e
        have hj' := nx_eq.mp hj.2
        rw [side,ite_eq_left (show j.val < i.val by omega),hj',h₂]

theorem rooted (n : ℕ) : Reaches univ ({H} : Finset (Pt n))
    (reps (graph n) univ) Prod.fst Prod.snd := by
  intro z hz h0 v _
  have he := on_edges (R := fun x y => z x = z y) (G := graph n) (U := univ)
    (fun _ _ h => h.symm) hz
  have hh := h0 H (by simp)
  cases v with
  | H => exact hh
  | A i => exact (he _ H (by simp [link])).trans hh
  | B i => exact (he _ H (by simp [link])).trans hh
  | V i => exact (he _ (A i) (by simp [link])).trans ((he _ H (by simp [link])).trans hh)

theorem plane (n : ℕ) : Plane (surface n) (graph n) univ where
  incident := fun {x y} e => inc x y e
  balance := balance_of_orth ortho
  link := by
    intro x z h y t e d
    obtain ⟨_,hr⟩ := at_vertex z x h
    exact (hr y e).trans (hr t d).symm
  connected := conn
  winding := by
    intro l hl hb
    apply winding_of_euler (P := surface n) (fun {x y} e => inc x y e) conn ortho
      _ (subset_univ _) (rooted n) _ hl hb
    · exact ⟨P (0 : I n),by simp [surface,allFaces,labels]⟩
    · rw [card_singleton,card_vertices,edge_count]
      change _ ≤ _ + (allFaces n).card
      rw [faces_card]; omega
end PW.Wheel

