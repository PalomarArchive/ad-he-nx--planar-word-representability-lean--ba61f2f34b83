module
public import PlanarWords.BitSearch
public import PlanarWords.OneBit
/-!
# Recognition directly from adjacency

The algorithm receives no planarity witness. Correctness is proved for
every planar input. The listing may be any permutation of the vertices.
-/
@[expose] public section
namespace PW.Distance
open Finset Propagation
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (l : Listing V) {P : Surface V}

def search :=
  decide (∃ b ∈ choices G, decideSigns G l (read G l b) = true)

theorem trials : (choices G).card = 2 ^ count G := by rw [eq_choices,code_size]

theorem search_correct (hp : Planar G) :
    search G l = true ↔ ∃ w : List V, G.WordRepresents w := by
  rw [search,decide_eq_true_eq,← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents,
    word_iff_good]
  constructor
  · rintro ⟨b,_,h⟩
    obtain ⟨w,hw,_⟩ := (decideSigns_iff hp).mp h
    exact ⟨_,hw⟩
  · rintro ⟨w,hw⟩
    have hh : Extends G univ (turn w) := ⟨_,hw,fun {_ _ _} _ => rfl⟩
    exact ⟨_,code_ok G l,(decideSigns_iff hp).mpr
      ⟨_,hw,read_write G l hh.diamond hh.localOrders⟩⟩

def recognize {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :=
  search H (Listing.fin n)

theorem recognize_correct {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hp : Planar H) : recognize H = true ↔ ∃ w : List (Fin n), H.WordRepresents w :=
  search_correct H _ hp

def localSearch := decide (∃ b ∈ choices G, localTest G (read G l b) = true)
theorem localSearch_correct (hn : Near P G univ) (p : Plane P G univ) :
    localSearch G l = true ↔ ∃ w : List V, G.WordRepresents w := by
  rw [localSearch,decide_eq_true_eq,← SimpleGraph.isWordRepresentable_iff_exists_wordRepresents,
    word_iff_good]
  constructor
  · rintro ⟨b,_,h⟩
    obtain ⟨hd,hk⟩ := (localTest_iff G _).mp h
    obtain ⟨w,hw,_⟩ := hn.realize p hd hk
    exact ⟨_,hw⟩
  · rintro ⟨w,hw⟩
    have hh : Extends G univ (turn w) := ⟨_,hw,fun {_ _ _} _ => rfl⟩
    have ha : Extends G univ (read G l (writeCode G l (turn w))) :=
      ⟨_,hw,read_write G l hh.diamond hh.localOrders⟩
    exact ⟨_,code_ok G l,(localTest_iff G _).mpr ⟨ha.diamond,ha.localOrders⟩⟩

theorem two_trials (hn : Near P G univ) (p : Plane P G univ)
    (h : TwoConnected G univ) (hk : NoFour G univ) : (choices G).card ≤ 2 := by
  rw [eq_choices]
  exact (near_decision hn p h hk).1
end PW.Distance
