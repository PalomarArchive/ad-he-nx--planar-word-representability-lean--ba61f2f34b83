module
public import PlanarWords.Map

/-! Choose one outer orbit per component that has an edge. Identify
these orbits to obtain the common exterior face of the drawing. -/
@[expose] public section
noncomputable section
namespace PW.CyclicMap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (r : CyclicMap G) {e : V × V}

def outer (A : Finset V) :=
  Classical.epsilon (fun C => ∃ a ∈ darts G univ, part G a.1 = A ∧ r.orbit a = C)
def outside := (active G).image r.outer

theorem outer_spec {A : Finset V} (ha : A ∈ active G) :
    ∃ a ∈ darts G univ, part G a.1 = A ∧ r.orbit a = r.outer A := by
  obtain ⟨a,ha1,rfl⟩ := mem_image.mp ha
  exact Classical.epsilon_spec (p := fun C => ∃ b ∈ darts G univ,
    part G b.1 = part G a.1 ∧ r.orbit b = C) ⟨_,a,ha1,rfl,rfl⟩

theorem sub_orbits : r.outside ⊆ r.orbits := by
  intro C hc
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
  obtain ⟨a,he,_,heq⟩ := r.outer_spec ha
  exact mem_image.mpr ⟨a,he,heq⟩

theorem count_outside : r.outside.card = (active G).card := by
  refine card_image_of_injOn ?_
  intro A ha B hb h
  obtain ⟨a,he,ea,ha'⟩ := r.outer_spec ha
  obtain ⟨b,_,eb,hb'⟩ := r.outer_spec hb
  exact ea.symm.trans ((r.orbit_part he (ha'.trans (h.trans hb'.symm))).trans eb)

def index (C : Finset (V × V)) := (Fintype.equivFin _ C).val + 1
omit [DecidableEq V] in
theorem index_inj : Function.Injective (@index V _) := by
  intro A B h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj h))

def faces := insert 0 ((r.orbits \ r.outside).image index)
def name (C : Finset (V × V)) := if C ∈ r.outside then 0 else index C
def surface : Surface V := ⟨r.faces,fun x y => r.name (r.orbit (x,y))⟩

theorem main : 0 ∈ r.faces := mem_insert_self _ _
theorem faces_size : r.faces.card + (active G).card = r.orbits.card + 1 := by
  have hn : 0 ∉ (r.orbits \ r.outside).image index := by simp [index]
  rw [faces,card_insert_of_notMem hn,card_image_of_injective _ index_inj,
    card_sdiff_of_subset r.sub_orbits]
  have := card_le_card r.sub_orbits
  rw [r.count_outside] at *
  omega

theorem named (he : e ∈ darts G univ) : r.name (r.orbit e) ∈ r.faces := by
  unfold name
  split
  · exact r.main
  · rename_i h
    exact mem_insert_of_mem (mem_image_of_mem index (mem_sdiff.mpr
      ⟨mem_image_of_mem r.orbit he,h⟩))

theorem representative {i : ℕ} (hi : i ∈ r.faces) :
    i = 0 ∨ ∃ e ∈ darts G univ, r.name (r.orbit e) = i := by
  rcases mem_insert.mp hi with h|h
  · left; exact h
  obtain ⟨C,hC,rfl⟩ := mem_image.mp h
  obtain ⟨he,hn⟩ := mem_sdiff.mp hC
  obtain ⟨e,he1,rfl⟩ := mem_image.mp he
  exact .inr ⟨e,he1,by simp [name,hn]⟩

def rotation : Rotation r.surface G univ where
  next := r.next
  preserves := fun _ _ => ⟨fun h => ⟨mem_univ _,mem_univ _,(r.preserves _ _).mp h.adj⟩,
    fun h => ⟨mem_univ _,mem_univ _,(r.preserves _ _).mpr h.adj⟩⟩
  cycle := fun x y t e d => r.single x y t e.adj d.adj
  face := fun x y _ => congrArg r.name (r.same_orbit (x,y))

end PW.CyclicMap
