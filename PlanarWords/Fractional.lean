module
public import PlanarWords.Valuation

/-! The fractional condition on simple cycles and its extension to
arbitrary closed walks and mixed cuts. -/
@[expose] public section
noncomputable section
namespace PW
open List
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U A : Finset V}
  {l k : Darts V} {P : Surface V} {B : Darts V → ℝ} {x y : V}

def CycleBound (G : SimpleGraph V) (l : Darts V) (b : ℝ) :=
  |b| ≤ (l.length : ℝ) - 2 ∧ (¬ Complete G l → |b| ≤ (l.length : ℝ) - 4)

structure Fractional (G : SimpleGraph V) (U : Finset V) (B : Darts V → ℝ) : Prop
    extends Coherent G U B where
  bound : ∀ l, SimpleCycle G U l → CycleBound G l (B l)
  tri : ∀ x y z, Tri G U x y z → B (triangle x y z) = 1 ∨ B (triangle x y z) = -1

/-- For a simple cycle, integer winding can be chosen to be 0 or 1
with the value 1 on its left. Total zero makes the normalization irrelevant. -/
def FaceWeights (P : Surface V) (G : SimpleGraph V) (U : Finset V) (b : RealVector) :=
  total b P.faces = 0 ∧
  (∀ l, SimpleCycle G U l → ∀ z, Winds P G U l z → CycleBound G l (evaluate P.faces b z)) ∧
  (∀ x y t, Tri G U x y t → ∀ z, Winds P G U (triangle x y t) z →
      |evaluate P.faces b z| = 1)

theorem fractional_of_weights {b : RealVector} (p : Plane P G U) (h : FaceWeights P G U b) :
    ∃ B, Fractional G U B := by
  obtain ⟨B,hc,he⟩ := evaluation p h.1
  refine ⟨B,hc,?_,?_⟩
  · intro l hl
    obtain ⟨x,q⟩ := hl.1
    obtain ⟨z,hz⟩ := p.winding _ q.legal q.balanced
    rw [he _ q.circ z hz]
    exact h.2.1 _ hl _ hz
  · intro x y t tri
    obtain ⟨z,hz⟩ := p.winding _ tri.walk.legal tri.walk.balanced
    rw [he _ tri.walk.circ z hz]
    have := h.2.2 _ _ _ tri _ hz
    rcases le_total 0 (evaluate P.faces b z) with hp|hn
    · left; rwa [abs_of_nonneg hp] at this
    · right; rw [abs_of_nonpos hn] at this; linarith

theorem Fractional.restrict (h : Fractional G U B) (ha : A ⊆ U) : Fractional G A B := by
  refine ⟨h.toCoherent.down ha,?_,fun _ _ _ t => h.tri _ _ _ (t.up ha)⟩
  rintro l ⟨⟨x,p⟩,hs,hn⟩
  exact h.bound l ⟨⟨x,p.up ha⟩,hs,hn⟩

private def Loss (B : Darts V → ℝ) (l : Darts V) :=
  B l ≤ (l.length : ℝ) - 2 ∧ (4 ≤ l.length → B l ≤ (l.length : ℝ) - 4)

private theorem add_loss (h : Coherent G U B) (hl : Circ G U l) (hk : Circ G U k)
    (bl : Loss B l) (bk : Loss B k) : Loss B (l ++ k) := by
  unfold Loss
  rw [h.add hl hk,length_append,Nat.cast_add]
  have := bl.1; have := bk.1
  constructor
  · linarith
  · intro _; linarith

private theorem closed_loss (h : Fractional G U B) (hn : NoFour G U)
    (p : Walk G U x x l) (hne : l ≠ []) : Loss B l := by
  have hc := h.toCoherent
  apply (reduce_simple (G := G) (U := U) (fun k => Circ G U k ∧ Loss B k)
    ?_ ?_ ?_ x l p hne).2
  · rintro l k he ⟨hk,hh⟩
    refine ⟨hk.perm he.symm,?_⟩
    unfold Loss
    rw [← hc.perm hk he.symm,he.length_eq]
    exact hh
  · rintro l k _ _ ⟨hl,bl⟩ ⟨hk,bk⟩
    exact ⟨hl.add hk,add_loss hc hl hk bl bk⟩
  · intro x k q hs hk
    refine ⟨q.circ,?_⟩
    by_cases h3 : 3 ≤ k.length
    · have hh := h.bound k ⟨⟨x,q⟩,hs,h3⟩
      refine ⟨(le_abs_self _).trans hh.1,fun hl => (le_abs_self _).trans (hh.2 ?_)⟩
      intro he
      have := noFour_length hn q hs he; omega
    cases q with
    | nil => contradiction
    | cons e r =>
      cases r with
      | nil => exact (e.ne rfl).elim
      | cons f s =>
        cases s with
        | cons => simp at h3
        | nil =>
          have he := hc.eq (Walk.cons e (Walk.one f)).circ
            (show Circ G U [] from ⟨by simp [Legal],by simp [Balanced]⟩) (by
              intro i j _
              simp only [flux,count_cons,count_nil,beq_iff_eq,Prod.mk.injEq]
              split_ifs <;> grind)
          simp [Loss,he,hc.empty]

private theorem circ_loss (h : Fractional G U B) (hn : NoFour G U)
    (l : Darts V) (hl : Circ G U l) (he : l ≠ []) : Loss B l := by
  obtain ⟨x,k,m,p,hk,hp⟩ := extractClosed hl.1 hl.2 he
  have hb := closed_loss h hn p hk
  unfold Loss
  rw [h.perm hl hp,hp.length_eq]
  by_cases hm : m = []
  · rw [hm,append_nil]; exact hb
  have hc : Circ G U m := ⟨hl.1.rest hp,hl.2.rest hp p.balanced⟩
  exact add_loss h.toCoherent p.circ hc hb (circ_loss h hn m hc hm)
termination_by l.length
decreasing_by rw [hp.length_eq,length_append]; have := length_pos_iff.mpr hk; omega

theorem Fractional.cut (h : Fractional G U B) (hn : NoFour G U) (hl : Circ G U l)
    (he : 4 ≤ l.length) : B l ≤ (l.length : ℝ) - 4 :=
  (circ_loss h hn l hl (by intro eq; simp [eq] at he)).2 he
end PW

