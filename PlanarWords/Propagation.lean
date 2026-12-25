module
public import PlanarWords.Reach
public import PlanarWords.Signs

/-!
# Components of the diamond relations

A triangle is stored as a triple. Cyclic shifts and reversing two
vertices identify the six presentations of the same triangle. A
diamond connects two presentations along their common ordered edge.
The second reachability graph carries one extra bit for reversal.
-/
@[expose] public section
noncomputable section
namespace PW.Propagation
open Finset Relation
open scoped Classical

abbrev Triple (V : Type) := V × V × V
abbrev Code (V : Type) := Finset (Finset (Triple V))
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def valid (p : Triple V) := Tri G univ p.1 p.2.1 p.2.2
def triangles := univ.filter (valid G)

def rot (p : Triple V) : Triple V := (p.2.1,p.2.2,p.1)
def flip (p : Triple V) : Triple V := (p.2.1,p.1,p.2.2)
def parallel (p q : Triple V) :=
  q = rot p ∨ p = rot q ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ ¬G.Adj p.2.2 q.2.2)
def linked (p q : Triple V) :=
  valid G p ∧ valid G q ∧ (parallel G p q ∨ q = flip p)

def track (u v : Triple V × Bool) :=
  valid G u.1 ∧ valid G v.1 ∧
    ((parallel G u.1 v.1 ∧ u.2 = v.2) ∨ (v.1 = flip u.1 ∧ u.2 ≠ v.2))

def component (p : Triple V) := reach (linked G) p
def components : Code V := (triangles G).image (component G)
def count := (components G).card


omit [DecidableEq V] in
theorem linked_symm (p q : Triple V) (h : linked G p q) : linked G q p := by
  obtain ⟨hp,hq,h⟩ := h
  refine ⟨hq,hp,?_⟩
  rcases h with (h|h|⟨h₁,h₂,h₃⟩)|h
  · exact .inl (.inr (.inl h))
  · exact .inl (.inl h)
  · exact .inl (.inr (.inr ⟨h₁.symm,h₂.symm,fun e => h₃ e.symm⟩))
  · right; rw [h]; rfl

theorem component_eq {p q : Triple V} (h : q ∈ component G p) :
    component G q = component G p := (reach_eq (linked G) (linked_symm G) h).symm

theorem mem_component (p : Triple V) : p ∈ component G p :=
  (reach_iff _).mpr .refl

theorem comp_mem {p : Triple V} (hp : valid G p) : component G p ∈ components G :=
  mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

theorem tracked {p q : Triple V} (h : q ∈ component G p) :
    ∃ b, (q,b) ∈ reach (track G) (p,false) := by
  have hh := (reach_iff _).mp h
  clear h
  induction hh with
  | refl => exact ⟨false,(reach_iff _).mpr .refl⟩
  | tail _ e ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨h₁,h₂,h₃|h₃⟩ := e
    · exact ⟨b,(reach_iff _).mpr (((reach_iff _).mp hb).tail
        ⟨h₁,h₂,.inl ⟨h₃,rfl⟩⟩)⟩
    · exact ⟨!b,(reach_iff _).mpr (((reach_iff _).mp hb).tail
        ⟨h₁,h₂,.inr ⟨h₃,by cases b <;> simp⟩⟩)⟩

def value (σ : Signs V) (p : Triple V) := σ p.1 p.2.1 p.2.2
def readSign (σ : Signs V) (u : Triple V × Bool) :=
  if u.2 then 3 - value σ u.1 else value σ u.1

variable {G} {σ : Signs V}


theorem same (hd : Diamond G univ σ) (hk : LocalOrders G univ σ)
    (p q : Triple V) (hp : valid G p) (hq : valid G q) (h : parallel G p q) :
    value σ p = value σ q := by
  rcases h with rfl|rfl|⟨h₁,h₂,h₃⟩
  · exact (hk.triangle hp).2.2
  · exact (hk.triangle hq).2.2.symm
  · unfold valid at hp hq; unfold value
    rw [h₁,h₂] at hp ⊢
    exact hd hp hq h₃

theorem preserves (hd : Diamond G univ σ) (hk : LocalOrders G univ σ)
    {u v : Triple V × Bool} (h : v ∈ reach (track G) u) : readSign σ u = readSign σ v := by
  have hh := (reach_iff _).mp h
  clear h
  induction hh with
  | refl => rfl
  | @tail x y _ e ih =>
    refine ih.trans ?_
    obtain ⟨p,b⟩ := x
    obtain ⟨q,c⟩ := y
    change valid G p ∧ valid G q ∧
      ((parallel G p q ∧ b = c) ∨ (q = flip p ∧ b ≠ c)) at e
    obtain ⟨hp,hq,⟨e,rfl⟩|⟨rfl,e⟩⟩ := e
    · simp [readSign,same hd hk p q hp hq e]
    · have h' : value σ p + value σ (flip p) = 3 := (hk.triangle hp).2.1
      cases b <;> cases c <;> simp [readSign] at * <;> omega

variable (G)
def seed (p : Triple V) := (component G p).toList.headD p
def encode (σ : Signs V) : Code V :=
  (components G).filter fun C => (C.toList.head?.map (value σ)) = some 1

def decode (b : Code V) : Signs V := fun x y z =>
  let p := (x,y,z)
  let v : ℤ := if component G p ∈ b then 1 else 2
  if (seed G p,false) ∈ reach (track G) (p,false) then v else 3-v

theorem seed_mem (p : Triple V) : seed G p ∈ component G p := by
  have h := mem_toList.mpr (mem_component G p)
  rw [← mem_toList]
  unfold seed
  cases he : (component G p).toList <;> rw [he] at h <;> simp [List.headD] at *

theorem encode_iff (p : Triple V) (hp : valid G p) :
    component G p ∈ encode G σ ↔ value σ (seed G p) = 1 := by
  have h := mem_toList.mpr (mem_component G p)
  simp only [encode,mem_filter,comp_mem G hp,true_and,seed]
  cases he : (component G p).toList <;> simp [he,List.headD] at *

theorem recover (hd : Diamond G univ σ) (hk : LocalOrders G univ σ) :
    ∀ ⦃x y z⦄, Tri G univ x y z → decode G (encode G σ) x y z = σ x y z := by
  intro x y z ht
  let p := (x,y,z)
  have hp : valid G p := ht
  have hv : value σ p = 1 ∨ value σ p = 2 := (hk.triangle ht).1
  change (if (seed G p,false) ∈ reach (track G) (p,false) then
    (if component G p ∈ encode G σ then 1 else 2) else
    3 - (if component G p ∈ encode G σ then 1 else 2)) = value σ p
  simp only [encode_iff G p hp]
  split
  next h =>
    have hh := preserves hd hk h
    simp [readSign] at hh
    split <;> omega
  next h =>
    obtain ⟨b,hb⟩ := tracked G (seed_mem G p)
    cases b
    · contradiction
    · have hh := preserves hd hk hb
      simp [readSign] at hh
      split <;> omega

def codes := (components G).powerset
theorem code_size : (codes G).card = 2 ^ count G := card_powerset _
theorem encode_mem (σ : Signs V) : encode G σ ∈ codes G :=
  mem_powerset.mpr (filter_subset _ _)
end PW.Propagation

