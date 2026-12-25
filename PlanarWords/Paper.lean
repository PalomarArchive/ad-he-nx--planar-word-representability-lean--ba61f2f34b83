module
public import PlanarWords.PaperSigns
public import PlanarWords.Proposition
public import PlanarWords.Rotation

/-!
# Theorem 1 in the paper's sign and partition conventions

`Cyclic` specifies the two allowed signs. The checks on the whole graph
are `Diamond` and `K`. At each nonexempt leaf with at least two terminals,
`partTest` asks precisely for (2) on partitions with at least two blocks.
-/
@[expose] public section
noncomputable section
namespace PW.Paper
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {s : Signs V} {P : Surface V}

def faceTests (s : Signs V) : {U : Finset V} → Pieces G U → Prop
  | _, .small _ _ => True
  | U, .leaf P h =>
    let W := P.W G U
    let N := h.plane.net
    2 ≤ (N.T W).card → N.partTest W (demands P G U (decode s))
  | _, .join _ l r => faceTests s l ∧ faceTests s r

def passes (d : Pieces G U) (s : Signs V) :=
  Cyclic G U s ∧ Diamond G U s ∧ K G U s ∧ faceTests s d

theorem faceTests_iff (d : Pieces G U) (hd : Diamond G U (decode s))
    (hk : LocalOrders G U (decode s)) :
    faceTests s d ↔ d.faces (decode s) := by
  induction d with
  | small => rfl
  | join sp _ _ hl hr =>
    rw [faceTests,Pieces.faces,hl (hd.down sp.left) (hk.down sp.left),
      hr (hd.down sp.right) (hk.down sp.right)]
  | @leaf U P h =>
    have ha := demands_data P hk
    have hh := h.prescribed hd hk ha
    rw [faceTests,Pieces.faces]
    constructor
    · intro ht
      refine ⟨_,ha,(h.plane.net.partTest_iff hh).mp ?_⟩
      rcases le_or_gt 2 (h.plane.net.T (P.W G U)).card with hi|hi
      · exact ht hi
      · exact Inequalities.vacuous hi
    · rintro ⟨a,hd',ht⟩ _
      exact (h.plane.net.partTest_iff hh).mpr
        ((h.plane.net.test_congr (data_eq h.plane hd' ha)).mp ht)

theorem passes_iff (d : Pieces G U) (hc : Cyclic G U s) :
    passes d s ↔ d.passes (decode s) := by
  constructor
  · rintro ⟨_,hd,hk,hf⟩
    have ho := (hc.rules (tetra_of_k hk)).localOrders
    have hh := decode_diamond hd
    exact ⟨hh,ho,(faceTests_iff d hh ho).mp hf⟩
  · rintro ⟨hd,hk,hf⟩
    refine ⟨hc,?_,?_,(faceTests_iff d hd hk).mpr hf⟩
    · intro x y a b p q e
      rw [← hc.roundtrip p,← hc.roundtrip q,encode_diamond hd p q e]
    · intro C hs cl hn
      obtain ⟨r,hi,hr⟩ := k_of_orders hk _ hs cl hn
      exact ⟨r,hi,fun {_ _ _} p => (hc.roundtrip (p.up hs)).symm.trans (hr p)⟩

/-- Fixed signs, including the resulting topological order. -/
theorem prescription (d : Pieces G univ) (hc : Cyclic G univ s) :
    passes d s ↔ ∃ r : V → ℕ, Function.Injective r ∧
      (direct G univ (desc r)).IsSemiTransitiveOrientationOf G ∧
      ∀ ⦃x y z⦄, Tri G univ x y z → s x y z = encode (turn (desc r)) x y z := by
  rw [passes_iff d hc,PW.prescription]
  constructor
  · rintro ⟨r,hi,ho,hr⟩
    refine ⟨r,hi,ho,?_⟩
    intro x y z p
    have := hc.roundtrip p
    unfold encode at *
    rw [hr p] at this
    exact this.symm
  · rintro ⟨r,hi,ho,hr⟩
    refine ⟨r,hi,ho,?_⟩
    intro x y z p
    have h := hc.roundtrip p
    have he := hr p
    unfold encode at h he
    omega

theorem independent (d d' : Pieces G U) (s : Signs V) : passes d s ↔ passes d' s := by
  by_cases hc : Cyclic G U s
  · rw [passes_iff d hc,passes_iff d' hc]; exact d.independent d' _
  · simp [passes,hc]

theorem theorem_one (d : Pieces G univ) :
    (∃ w : List V, G.WordRepresents w) ↔ ∃ s, passes d s := by
  rw [← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents,characterization d]
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨encode σ,(passes_iff d (cyclic_of_orders h.2.1)).mpr ?_⟩
    rwa [decode_encode]
  · rintro ⟨s,h⟩
    exact ⟨_,(passes_iff d h.1).mp h⟩

/-- Starting with the rotation-system description of a sphere embedding.
Nonemptiness of the set of decompositions is a consequence of the proof. -/
theorem planar (e : SphereEmbedding P G univ) :
    (∃ w : List V, G.WordRepresents w) ↔
      ∃ s, ∀ d : Pieces G univ, passes d s := by
  obtain ⟨d⟩ := e.plane.decompose
  rw [theorem_one d]
  exact ⟨fun ⟨s,h⟩ => ⟨s,fun d' => (independent d d' s).mp h⟩,
    fun ⟨s,h⟩ => ⟨s,h d⟩⟩
end PW.Paper

