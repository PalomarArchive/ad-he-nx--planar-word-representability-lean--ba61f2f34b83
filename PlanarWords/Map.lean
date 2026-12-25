module
public import PlanarWords.Rotation
public import PlanarWords.Reach

/-!
# Planarity via vertex rotations alone

A cyclic permutation of the neighbours is given at each vertex.
The face permutation sends (x,y) to (next x y,x). Its orbits account
for the faces in each component having an edge. Isolated vertices have
no dart orbit. We count the components and the nontrivial components
separately so the Euler test includes the empty graph.

No face labels, roots, dual graph, or homology data are supplied here.
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure CyclicMap (G : SimpleGraph V) where
  next : V → V ≃ V
  preserves : ∀ x y, G.Adj x (next x y) ↔ G.Adj x y
  single : ∀ x y z, G.Adj x y → G.Adj x z → ∃ k : ℕ, (next x)^[k] y = z

namespace CyclicMap
variable (G)
def part (x : V) := reach G.Adj x
def components := univ.image (part G)
def active := (darts G univ).image (fun e => part G e.1)

variable {G} (r : CyclicMap G)
def prev (e : V × V) := (r.next e.1 e.2,e.1)
def step (e f : V × V) := f = r.prev e ∨ e = r.prev f
def orbit (e : V × V) := reach r.step e
def orbits := (darts G univ).image r.orbit

/-- For a connected graph with an edge this is m+2 = n+f.
In general take the sum of those identities, counting each isolated
vertex once on both sides. -/
def Spherical := (reps G univ).card + (components G).card + (active G).card =
  Fintype.card V + r.orbits.card

variable {x y : V} {e f : V × V}

theorem mem_part (x : V) : x ∈ part G x := (reach_iff _).mpr .refl
theorem part_eq (hy : y ∈ part G x) : part G x = part G y :=
  reach_eq G.Adj (fun _ _ h => h.symm) hy

theorem same_part (h : G.Adj x y) : part G x = part G y :=
  part_eq ((reach_iff _).mpr (.single h))

theorem same_orbit (e : V × V) : r.orbit e = r.orbit (r.prev e) :=
  reach_eq r.step (fun _ _ h => Or.symm h) ((reach_iff _).mpr (.single (.inl rfl)))

omit [DecidableEq V] in
theorem prev_iff : r.prev e ∈ darts G univ ↔ e ∈ darts G univ := by
  rw [mem_darts,mem_darts]
  constructor
  · intro h
    exact ⟨h.dst,mem_univ _,(r.preserves _ _).mp h.adj.symm⟩
  · intro h
    exact ⟨mem_univ _,h.src,((r.preserves _ _).mpr h.adj).symm⟩

theorem prev_part (he : e ∈ darts G univ) :
    part G e.1 = part G (r.prev e).1 :=
  same_part ((r.preserves _ _).mpr (mem_darts.mp he).adj)

theorem orbit_part (he : e ∈ darts G univ) (ho : r.orbit e = r.orbit f) :
    part G e.1 = part G f.1 := by
  have hh : f ∈ r.orbit e := by rw [ho]; exact (reach_iff _).mpr .refl
  have h := (reach_iff r.step).mp hh
  clear hh ho
  suffices f ∈ darts G univ ∧ part G e.1 = part G f.1 from this.2
  induction h with
  | refl => exact ⟨he,rfl⟩
  | @tail a b _ hab ih =>
    rcases hab with rfl|rfl
    · exact ⟨r.prev_iff.mpr ih.1,ih.2.trans (r.prev_part ih.1)⟩
    · have hb := r.prev_iff.mp ih.1
      exact ⟨hb,ih.2.trans (r.prev_part hb).symm⟩

end CyclicMap

def SpherePlanar (G : SimpleGraph V) := ∃ r : CyclicMap G, r.Spherical
end PW
