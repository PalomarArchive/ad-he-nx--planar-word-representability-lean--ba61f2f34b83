module
public import PlanarWords.MapFaces
/-! Euler's characteristic and the cyclic orders suffice to construct
the sphere input. This also covers zero vertices and isolated vertices. -/
@[expose] public section
noncomputable section
namespace PW.CyclicMap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def roots := univ.filter (fun v => (part G v).toList.head? = some v)

theorem root_of_part (v : V) : ∃ t ∈ roots G, part G t = part G v := by
  have hh : v ∈ (part G v).toList := mem_toList.mpr (mem_part v)
  cases he : (part G v).toList with
  | nil => simp [he] at hh
  | cons t l =>
    have ht : t ∈ part G v := mem_toList.mp (by simp [he])
    refine ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,(part_eq ht).symm⟩
    rw [← part_eq ht,he]; rfl

theorem roots_size : (roots G).card = (components G).card := by
  have hs : (roots G).image (part G) = components G := by
    refine Subset.antisymm (image_mono _ (subset_univ _)) ?_
    intro A ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr (root_of_part G v)
  rw [← hs]
  apply Eq.symm
  apply card_image_of_injOn
  intro u hu v hv he
  have hh := (mem_filter.mp hu).2
  rw [he,(mem_filter.mp hv).2] at hh
  exact Option.some.inj hh.symm

theorem root_reach : Reaches univ (roots G) (reps G univ) Prod.fst Prod.snd := by
  intro z hz h₀ x _
  obtain ⟨y,hy,he⟩ := root_of_part G x
  have hw : y ∈ part G x := he ▸ mem_part y
  have step : ∀ a b, Edge G univ a b → z a = z b :=
    on_edges (fun _ _ h => h.symm) hz
  have hf {u v} (h : Relation.ReflTransGen G.Adj u v) : z u = z v := by
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (step _ _ ⟨mem_univ _,mem_univ _,e⟩)
  exact (hf ((reach_iff _).mp hw)).trans (h₀ y hy)

variable {G} (r : CyclicMap G) {z : Vector}

theorem face_zero (hz : ∀ x y, Edge G univ x y →
    z (r.surface.left x y) = z (r.surface.left y x)) (i : ℕ) (hi : i ∈ r.faces) :
    z i = z 0 := by
  have path (x y : V) (e : Edge G univ x y) {a b}
      (h : Relation.ReflTransGen G.Adj x a) (d : Edge G univ a b) :
      z (r.surface.left x y) = z (r.surface.left a b) := by
    induction h generalizing b with
    | refl => exact r.rotation.link _ _ (hz _) _ _ e d
    | @tail u v _ g ih =>
      have f : Edge G univ u v := ⟨mem_univ _,mem_univ _,g⟩
      exact (ih f).trans ((hz _ _ f).trans (r.rotation.link _ _ (hz _) _ _ f.flip d))
  rcases r.representative hi with rfl|⟨⟨x,y⟩,he,rfl⟩
  · rfl
  have hc : part G x ∈ active G := mem_image_of_mem (fun (e : V × V) => part G e.1) he
  obtain ⟨⟨a,b⟩,hd,hp,ho⟩ := r.outer_spec hc
  change part G a = part G x at hp
  have hw : a ∈ part G x := hp ▸ mem_part a
  have hh := path x y (mem_darts.mp he) ((reach_iff _).mp hw) (mem_darts.mp hd)
  refine hh.trans ?_
  change z (r.name (r.orbit (a,b))) = _
  rw [ho,name,ite_eq_left (show r.outer (part G x) ∈ r.outside from mem_image_of_mem _ hc)]

def sphere (h : r.Spherical) : SphereEmbedding r.surface G univ where
  toRotation := r.rotation
  roots := roots G
  sub := subset_univ _
  meets := root_reach G
  hasFace := ⟨0,r.main⟩
  incident := fun {_ _} e => r.named (mem_darts.mpr e)
  dualConnected := fun _ hz i hi j hj => (r.face_zero hz i hi).trans (r.face_zero hz j hj).symm
  euler := by
    rw [roots_size,card_univ]
    change _ = _ + r.faces.card
    have := r.faces_size
    unfold Spherical at h; omega

end PW.CyclicMap
namespace PW
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem SpherePlanar.embedding (h : SpherePlanar G) :
    ∃ P, Nonempty (SphereEmbedding P G univ) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨_,⟨r.sphere hr⟩⟩

theorem SpherePlanar.planar (h : SpherePlanar G) : Planar G := by
  obtain ⟨_,⟨e⟩⟩ := h.embedding
  exact e.planar
end PW
