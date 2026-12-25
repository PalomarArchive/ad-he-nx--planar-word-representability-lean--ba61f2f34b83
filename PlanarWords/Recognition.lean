module
public import PlanarWords.Reading
public import PlanarWords.LocalTest
/-!
# Recognition using one code bit per diamond component

The top-level routine is parameterized by any certified decomposition.
Its only search over sign assignments is a powerset of the components.
No enumeration of the set partitions occurs in the checker.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset Propagation
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {σ : Signs V}

namespace Pieces
def faceTest (σ : Signs V) : {U : Finset V} → Pieces G U → Bool
  | _, .small _ _ => true
  | _, .leaf _ h => (h.checker σ).accepts
  | _, .join _ l r => faceTest σ l && faceTest σ r

theorem faceTest_iff (d : Pieces G U) (hd : Diamond G U σ) (hk : LocalOrders G U σ) :
    d.faceTest σ = true ↔ d.faces σ := by
  induction d with
  | small => simp [faceTest,faces]
  | leaf _ h => exact h.accepts_iff hd hk
  | join s _ _ hl hr =>
    simp only [faceTest,Bool.and_eq_true,faces,hl (hd.down s.left) (hk.down s.left),
      hr (hd.down s.right) (hk.down s.right)]

variable [DecidableRel G.Adj]
def fixed (d : Pieces G univ) (σ : Signs V) := localTest G σ && d.faceTest σ

theorem fixed_iff (d : Pieces G univ) (σ : Signs V) : d.fixed σ = true ↔ d.passes σ := by
  rw [fixed,Bool.and_eq_true,localTest_iff,passes]
  constructor
  · rintro ⟨⟨hd,hk⟩,ht⟩
    exact ⟨hd,hk,(d.faceTest_iff hd hk).mp ht⟩
  · rintro ⟨hd,hk,ht⟩
    exact ⟨⟨hd,hk⟩,(d.faceTest_iff hd hk).mpr ht⟩

def recognize (d : Pieces G univ) : Bool :=
  (codes G).toList.any (fun b => d.fixed (decode G b))

theorem recognize_iff (d : Pieces G univ) :
    d.recognize = true ↔ G.IsWordRepresentable := by
  simp only [recognize,List.any_eq_true,mem_toList,fixed_iff]
  constructor
  · rintro ⟨b,_,h⟩
    exact (characterization d).mpr ⟨_,h⟩
  · intro h
    obtain ⟨σ,hd,hk,hf⟩ := (characterization d).mp h
    obtain ⟨w,hw,hs⟩ := d.extend (σ := σ) ⟨hd,hk,hf⟩
    refine ⟨encode G σ,encode_mem G σ,d.check ⟨w,hw,?_⟩⟩
    intro x y z t
    rw [recover G hd hk t,hs t]

theorem recognize_word (d : Pieces G univ) :
    d.recognize = true ↔ ∃ w : List V, G.WordRepresents w :=
  d.recognize_iff.trans (SimpleGraph.isWordRepresentable_iff_exists_wordRepresents G)
end Pieces
end PW

