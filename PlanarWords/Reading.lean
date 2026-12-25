module
public import PlanarWords.Propagation
public import PlanarWords.Existence
public import PlanarWords.Matrix
/-! Reading each triangular demand from the prescribed cyclic signs. -/
@[expose] public section
noncomputable section
namespace PW
open Finset Propagation
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V} {σ : Signs V}

def faceTriples (P : Surface V) (G : SimpleGraph V) (U : Finset V) (i : ℕ) :=
  (univ : Finset (Triple V)).filter fun p => Tri G U p.1 p.2.1 p.2.2 ∧
    List.Perm (P.rim G U {i}) (triangle p.1 p.2.1 p.2.2)

def demands (P : Surface V) (G : SimpleGraph V) (U : Finset V) (σ : Signs V) : Vector :=
  fun i => match (faceTriples P G U i).toList.head? with
    | none => 0
    | some p => 3 - value σ p

omit [Fintype V] in
theorem order_perm (hk : LocalOrders G U σ) {x y z a b c : V} (t : Tri G U x y z)
    (s : Tri G U a b c) (hp : List.Perm (triangle x y z) (triangle a b c)) :
    σ x y z = σ a b c := by
  let C := ({x,y,z} : Finset V)
  have hc : C ⊆ U := by
    have := t.1.src; have := t.1.dst; have := t.2.1.dst
    unfold C; fsets
  have hn : C.card ≤ 4 := by simp [C,t.1.ne,t.2.1.ne,t.2.2.ne.symm]
  have cl : Clique G C := tri_clique t
  obtain ⟨r,_,h⟩ := hk _ hc cl hn
  have hm (u v : V) (he : (u,v) ∈ triangle a b c) : u ∈ C := by
    have := hp.symm.subset he
    simp [triangle] at this
    simp [C]; grind
  have hh {d e f} (u : Tri G U d e f) (hd : d ∈ C) (he : e ∈ C) (hf : f ∈ C) :
      σ d e f = wt (desc r) (triangle d e f) := by
    rw [wt_triangle]
    exact h ⟨⟨hd,he,u.1.adj⟩,⟨he,hf,u.2.1.adj⟩,⟨hf,hd,u.2.2.adj⟩⟩
  rw [hh t (by simp [C]) (by simp [C]) (by simp [C]),wt_perm hp,
    hh s (hm a b (by simp [triangle])) (hm b c (by simp [triangle])) (hm c a (by simp [triangle]))]

theorem demands_data (P : Surface V) (hk : LocalOrders G U σ) :
    TriangleData P G U σ (demands P G U σ) := by
  intro i _ x y z t hp
  have ht : (x,y,z) ∈ (faceTriples P G U i).toList :=
    mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,t,hp⟩)
  unfold demands
  cases h : (faceTriples P G U i).toList with
  | nil => rw [h] at ht; simp at ht
  | cons p l =>
    have hh : p ∈ faceTriples P G U i := mem_toList.mp (by rw [h]; simp)
    obtain ⟨_,s,hs⟩ := mem_filter.mp hh
    simp [value,order_perm hk s t (hs.symm.trans hp)]

omit [Fintype V] in
theorem data_eq {a b : Vector} (h : Plane P G U) (ha : TriangleData P G U σ a)
    (hb : TriangleData P G U σ b) : ∀ i ∈ P.W G U, a i = b i := by
  intro i hi
  obtain ⟨x,y,z,t,hp⟩ := face_triangle h hi
  rw [ha i (mem_W.mp hi).1 x y z t hp,hb i (mem_W.mp hi).1 x y z t hp]

namespace Net
variable {β : Type} (D : Net β)
theorem test_congr {W : Faces} {a b : Vector} (h : ∀ i ∈ W, a i = b i) :
    D.Test W a ↔ D.Test W b := by
  have hk : D.K W a = D.K W b := by rw [K,K,mass_eq h]
  have hb : D.bound W a = D.bound W b := by
    funext X
    by_cases hn : X = ∅
    · simp [hn,bound]
    by_cases hp : X = D.T W
    · simp [hp,bound,hk]
    have hh (L : Faces) (hl : L ⊆ W) : D.raw a X L = D.raw b X L := by
      rw [raw,raw,mass_eq (show ∀ i ∈ L, a i = b i from fun _ hi => h _ (hl hi))]
    obtain ⟨L,hl,e⟩ := D.attain hn hp a
    obtain ⟨M,hm,f⟩ := D.attain hn hp b
    have h₁ := D.le_raw hn hp b hl
    have h₂ := D.le_raw hn hp a hm
    rw [hh L hl] at e
    rw [hh M hm] at h₂
    omega
  rw [Test,Test,hb,hk]
end Net

def Terminal.checker (h : Terminal P G U) (σ : Signs V) :=
  h.plane.net.system (P.W G U) (demands P G U σ)

theorem Terminal.accepts_iff (h : Terminal P G U) (hd : Diamond G U σ) (hk : LocalOrders G U σ) :
    (h.checker σ).accepts = true ↔ h.Pass σ := by
  have ha := demands_data P hk
  unfold checker
  rw [Net.accepts_iff _ (h.prescribed hd hk ha)]
  exact ⟨fun ht => ⟨_,ha,ht⟩,fun ⟨_,hb,hb'⟩ =>
    (h.plane.net.test_congr (data_eq h.plane hb ha)).mp hb'⟩
end PW

