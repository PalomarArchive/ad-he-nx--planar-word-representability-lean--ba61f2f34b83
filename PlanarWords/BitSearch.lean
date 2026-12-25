module
public import PlanarWords.DistanceDecision
/-!
# Executable propagation of diamond signs

All enumeration here uses an explicit listing of the input vertices.
The unlabelled components and the two-state reachability relation
agree with the abstract versions in Propagation.
-/
@[expose] public section
namespace PW.Distance
open Finset Propagation

section
variable {α : Type} [DecidableEq α] [Fintype α] (R : α → α → Prop) [DecidableRel R]
def grow (x : α) : ℕ → Finset α
  | 0 => {x}
  | k+1 =>
    let S := grow x k
    S ∪ univ.filter (fun y => ∃ a ∈ S, R a y)
def flood (x : α) := grow R x (Fintype.card α)

theorem grow_correct (x : α) (k : ℕ) : grow R x k = layers R x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [grow,layers,← ih]
    ext y; simp [spread]

theorem flood_correct (x : α) : flood R x = reach R x := grow_correct _ _ _
end

variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (l : Listing V)

instance decValid (p : Triple V) : Decidable (valid G p) :=
  decidable_of_iff (triangleAt G p.1 p.2.1 p.2.2) (triangleAt_iff G _ _ _)

instance decParallel (p q : Triple V) : Decidable (parallel G p q) := by
  unfold parallel; infer_instance

instance decLink : DecidableRel (linked G) := by
  intro p q; unfold linked; infer_instance

instance decTrack : DecidableRel (track G) := by
  intro p q; unfold track; infer_instance

def groupOf (p : Triple V) := flood (linked G) p
def groups : Code V := (univ.filter (valid G)).image (groupOf G)
def choices := (groups G).powerset
def roster (C : Finset (Triple V)) :=
  (l.vs ×ˢ (l.vs ×ˢ l.vs)).filter (fun p => decide (p ∈ C))
def first (p : Triple V) := (roster l (groupOf G p)).headD p

def read (b : Code V) : Signs V := fun x y z =>
  let p := (x,y,z)
  let v : ℤ := if groupOf G p ∈ b then 1 else 2
  if (first G l p,false) ∈ flood (track G) (p,false) then v else 3-v

theorem eq_group (p : Triple V) : groupOf G p = component G p := flood_correct _ _
theorem eq_groups : groups G = components G := by
  have he : groupOf G = component G := funext (eq_group G)
  rw [groups,he]
  congr 1
  ext p; simp [triangles]
theorem eq_choices : choices G = codes G := by rw [choices,eq_groups]; rfl

theorem mem_first (p : Triple V) : first G l p ∈ component G p := by
  have hh (t : Triple V) : t ∈ roster l (groupOf G p) ↔ t ∈ component G p := by
    obtain ⟨x,y,z⟩ := t; simp [roster,l.complete,eq_group]
  have h := (hh p).mpr (mem_component G p)
  rw [← hh]
  unfold first
  cases he : roster l (groupOf G p) <;> rw [he] at h <;> simp [List.headD] at *

def writeCode (σ : Signs V) : Code V :=
  (groups G).filter fun C => (roster l C).head?.map (value σ) = some 1

variable {σ : Signs V}
theorem code_ok : writeCode G l σ ∈ choices G := mem_powerset.mpr (filter_subset _ _)
theorem write_iff (p : Triple V) (hp : valid G p) :
    groupOf G p ∈ writeCode G l σ ↔ value σ (first G l p) = 1 := by
  have hm : groupOf G p ∈ groups G := by rw [eq_groups,eq_group]; exact comp_mem G hp
  have h : p ∈ roster l (groupOf G p) := by
    obtain ⟨x,y,z⟩ := p; simp [roster,l.complete,eq_group,mem_component]
  rw [writeCode,mem_filter,and_iff_right hm]
  unfold first
  cases he : roster l (groupOf G p) <;> simp [he,List.headD] at *

theorem read_write (hd : Diamond G univ σ) (hk : LocalOrders G univ σ) :
    ∀ ⦃x y z⦄, Tri G univ x y z → read G l (writeCode G l σ) x y z = σ x y z := by
  intro x y z ht
  let p := (x,y,z)
  have hp : valid G p := ht
  have hv : value σ p = 1 ∨ value σ p = 2 := (hk.triangle ht).1
  change (if (first G l p,false) ∈ flood (track G) (p,false) then
    (if groupOf G p ∈ writeCode G l σ then 1 else 2) else
    3 - (if groupOf G p ∈ writeCode G l σ then 1 else 2)) = value σ p
  simp only [write_iff G l p hp,flood_correct]
  split
  next h =>
    have hh := preserves hd hk h
    simp [readSign] at hh
    split <;> omega
  next h =>
    obtain ⟨b,hb⟩ := tracked G (mem_first G l p)
    cases b
    · contradiction
    · have hh := preserves hd hk hb
      simp [readSign] at hh
      split <;> omega
end PW.Distance
