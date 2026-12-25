module
public import PlanarWords.Sharpness
public import PlanarWords.LinkOrder
/-! An actual sphere rotation and connectivity after any one vertex
deletion for the sharpness examples. -/
@[expose] public section
noncomputable section
namespace PW.Wheel
open Finset Vertex
variable {n : ℕ}

set_option maxHeartbeats 600000 in
theorem sectors (n : ℕ) : SimpleSectors (surface n) (graph n) univ := by
  intro x y t e d he
  have hn (i j : I n) (h : nx i = nx j) : i = j := by
    simpa using congrArg pv h
  change side x y = side x t at he
  cases x <;> cases y <;> cases t <;> simp [link] at e d <;>
    simp only [side] at he <;> (try split_ifs at he) <;> simp at he ⊢ <;>
    grind [nx_ne,nx_last,last]

theorem embedding (n : ℕ) : Nonempty (SphereEmbedding (surface n) (graph n) univ) := by
  obtain ⟨r⟩ := (plane n).rotation (sectors n) different
  refine ⟨⟨r,{H},subset_univ _,rooted n,?_,(plane n).incident,(plane n).connected,?_⟩⟩
  · exact ⟨P (0 : I n),by simp [surface,allFaces,labels]⟩
  · rw [card_singleton,edge_count,card_vertices]
    change _ = _ + (allFaces n).card
    rw [faces_card]; omega

def Meets (U : Finset (Pt n)) (x y : Pt n) := ∃ l, Walk (graph n) U x y l
variable {U : Finset (Pt n)} {x y z : Pt n}
theorem Meets.symm (h : Meets U x y) : Meets U y x := by
  obtain ⟨l,p⟩ := h
  obtain ⟨k,q,_⟩ := p.backwards (fun _ _ => 0)
  exact ⟨k,q⟩

theorem Meets.trans (h : Meets U x y) (k : Meets U y z) : Meets U x z := by
  obtain ⟨_,p⟩ := h; obtain ⟨_,q⟩ := k
  exact ⟨_,p.append q⟩
theorem step (hx : x ∈ U) (hy : y ∈ U) (e : link x y) : Meets U x y :=
  ⟨_,Walk.one ⟨hx,hy,e⟩⟩

theorem from_ring (hA : ∀ i, A i ∈ U) (hB : ∀ i, B i ∈ U) (h : H ∉ U)
    (hx : x ∈ U) : Meets U (A 0) x := by
  have ra (i : I n) : Meets U (A 0) (A i) := by
    refine cycle_induction (R := fun j => Meets U (A 0) (A j)) ⟨[],.nil (hA 0)⟩ ?_ i
    intro j _ hj
    exact (hj.trans (step (hA j) (hB j) (by simp [link]))).trans
      (step (hB j) (hA (nx j)) (by simp [link]))
  cases x with
  | H => contradiction
  | A i => exact ra i
  | B i => exact (ra i).trans (step (hA i) hx (by simp [link]))
  | V i => exact (ra i).trans (step (hA i) hx (by simp [link]))

theorem from_hub (hh : H ∈ U) (h : ∀ i, A i ∈ U ∨ B (pv i) ∈ U)
    (hx : x ∈ U) : Meets U H x := by
  cases x with
  | H => exact ⟨[],.nil hh⟩
  | A i | B i => exact step hh hx (by simp [link])
  | V i =>
    rcases h i with ha|hb
    · exact (step hh ha (by simp [link])).trans (step ha hx (by simp [link]))
    · exact (step hh hb (by simp [link])).trans (step hb hx (by simp [link]))

theorem connected (n : ℕ) (x y : Pt n) : Meets univ x y := by
  have h (z : Pt n) : Meets univ H z := from_hub (mem_univ _) (by simp) (mem_univ _)
  exact (h x).symm.trans (h y)

theorem deletion (v x y : Pt n) (hx : x ≠ v) (hy : y ≠ v) :
    Meets (univ.erase v) x y := by
  by_cases hv : v = H
  · subst v
    have hh (z : Pt n) (hz : z ≠ H) : Meets (univ.erase H) (A 0) z :=
      from_ring (by simp) (by simp) (by simp) (by simp [hz])
    exact (hh x hx).symm.trans (hh y hy)
  · have hh (z : Pt n) (hz : z ≠ v) : Meets (univ.erase v) H z := by
      apply from_hub (by simp [Ne.symm hv]) _ (by simp [hz])
      intro i; simp; grind
    exact (hh x hx).symm.trans (hh y hy)

end PW.Wheel

