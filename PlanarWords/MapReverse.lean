module
public import PlanarWords.Genus
/-!
# Recovering the orbit criterion from a labelled sphere embedding

Form a bipartite graph on nontrivial components and face labels.
Every dart orbit joins its component to its face. Connectivity bounds
how many labels can remain after gluing the separate embeddings.
-/
@[expose] public section
noncomputable section
namespace PW
open CyclicMap Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : Surface V}
namespace SphereEmbedding
variable (s : SphereEmbedding P G univ)

def raw : CyclicMap G where
  next := s.next
  preserves := fun _ _ => ⟨fun h => ((s.preserves _ _).mp ⟨mem_univ _,mem_univ _,h⟩).adj,
    fun h => ((s.preserves _ _).mpr ⟨mem_univ _,mem_univ _,h⟩).adj⟩
  single := fun _ _ _ a b => s.cycle _ _ _
    ⟨mem_univ _,mem_univ _,a⟩ ⟨mem_univ _,mem_univ _,b⟩

theorem root_count : (components G).card ≤ s.roots.card := by
  suffices hh : components G ⊆ s.roots.image (part G) from (card_le_card hh).trans card_image_le
  intro A ha
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  by_contra hb
  let f (v : V) : ℤ := if part G v = part G x then 1 else 0
  have he : ∀ a ∈ reps G univ, f a.1 = f a.2 := by
    intro a h; simp only [f,same_part (mem_reps.mp h).1.adj]
  have h₀ (v : V) (hv : v ∈ s.roots) : f v = 0 := by
    exact ite_eq_right (fun h => hb (mem_image.mpr ⟨v,hv,h⟩))
  have := s.meets f he h₀ x (mem_univ _)
  simp [f] at this

theorem orbit_face {e f : V × V} (he : e ∈ darts G univ)
    (ho : s.raw.orbit e = s.raw.orbit f) : P.left e.1 e.2 = P.left f.1 f.2 := by
  have hh : f ∈ s.raw.orbit e := by rw [ho]; exact (reach_iff _).mpr .refl
  have h := (reach_iff s.raw.step).mp hh
  clear hh ho
  suffices f ∈ darts G univ ∧ P.left e.1 e.2 = P.left f.1 f.2 from this.2
  induction h with
  | refl => exact ⟨he,rfl⟩
  | @tail a b _ hab ih =>
    rcases hab with rfl|rfl
    · exact ⟨s.raw.prev_iff.mpr ih.1,ih.2.trans (s.face _ _ (mem_darts.mp ih.1))⟩
    · have hb := s.raw.prev_iff.mp ih.1
      exact ⟨hb,ih.2.trans (s.face _ _ (mem_darts.mp hb)).symm⟩

def ends (C : Finset (V × V)) :=
  Classical.epsilon (fun z : Finset V × ℕ => ∃ e ∈ darts G univ,
    s.raw.orbit e = C ∧ z = (part G e.1,P.left e.1 e.2))

theorem ends_eq (e : V × V) (he : e ∈ darts G univ) :
    s.ends (s.raw.orbit e) = (part G e.1,P.left e.1 e.2) := by
  have hh : ∃ f ∈ darts G univ, s.raw.orbit f = s.raw.orbit e ∧
      s.ends (s.raw.orbit e) = (part G f.1,P.left f.1 f.2) :=
    Classical.epsilon_spec (p := fun z : Finset V × ℕ => ∃ f ∈ darts G univ,
      s.raw.orbit f = s.raw.orbit e ∧ z = (part G f.1,P.left f.1 f.2)) ⟨_,e,he,rfl,rfl⟩
  obtain ⟨f,hf,ho,h⟩ := hh
  rw [h,s.raw.orbit_part hf ho,s.orbit_face hf ho]

theorem incidence : (active G).card + P.faces.card ≤ s.raw.orbits.card + 1 := by
  let U := (active G).disjSum P.faces
  let L : Finset (V × V) → (Finset V ⊕ ℕ) := fun C => .inl (s.ends C).1
  let R : Finset (V × V) → (Finset V ⊕ ℕ) := fun C => .inr (s.ends C).2
  obtain ⟨i,hi⟩ := s.hasFace
  have hL : ∀ C ∈ s.raw.orbits, L C ∈ U := by
    intro C hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    simp only [L,s.ends_eq e he]
    exact mem_disjSum.mpr (.inl ⟨_,mem_image_of_mem (fun a : V × V => part G a.1) he,rfl⟩)
  have hR : ∀ C ∈ s.raw.orbits, R C ∈ U := by
    intro C hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    simp only [R,s.ends_eq e he]
    exact mem_disjSum.mpr (.inr ⟨_,s.incident (mem_darts.mp he),rfl⟩)
  have hi' : Sum.inr i ∈ U := mem_disjSum.mpr (.inr ⟨i,hi,rfl⟩)
  have conn : Reaches U {Sum.inr i} s.raw.orbits L R := by
    intro z hz h₀ v hv
    have eq (x y : V) (e : Edge G univ x y) :
        z (.inl (part G x)) = z (.inr (P.left x y)) := by
      have hh : (x,y) ∈ darts G univ := mem_darts.mpr e
      simpa only [L,R,s.ends_eq _ hh] using hz _ (mem_image_of_mem s.raw.orbit hh)
    have hface (j : ℕ) (hj : j ∈ P.faces) : z (.inr j) = 0 := by
      refine (s.dualConnected (fun k => z (.inr k)) ?_ j hj i hi).trans (h₀ _ (by simp))
      intro x y e
      rw [← eq x y e,← eq y x e.flip,same_part e.adj]
    rcases mem_disjSum.mp hv with ⟨C,hC,rfl⟩|⟨j,hj,rfl⟩
    · obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hC
      exact (eq x y (mem_darts.mp he)).trans (hface _ (s.incident (mem_darts.mp he)))
    · exact hface j hj
  obtain ⟨A,hA,hsize,_⟩ := spanning hL hR (singleton_subset_iff.mpr hi') conn
  rw [card_singleton,card_disjSum] at hsize
  have := card_le_card hA; omega

theorem spherical : s.raw.Spherical := by
  have he := s.euler
  rw [card_univ] at he
  have := s.root_count
  have := s.incidence
  exact le_antisymm (by omega) s.raw.euler_bound

include s in
theorem spherePlanar : SpherePlanar G := ⟨s.raw,s.spherical⟩
end SphereEmbedding

theorem sphere_iff : SpherePlanar G ↔ ∃ P, Nonempty (SphereEmbedding P G univ) :=
  ⟨SpherePlanar.embedding,fun ⟨_,⟨e⟩⟩ => e.spherePlanar⟩
end PW
