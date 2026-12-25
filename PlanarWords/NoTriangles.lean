module
public import PlanarWords.Between

/-! Section 5. When W is empty both partition tests reduce to counting
the dual edges between blocks. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {l : List Faces}
namespace Net
variable {β : Type} (D : Net β) (a : Vector)
theorem bound_empty {X : Faces} (hn : X ≠ ∅) (hp : X ≠ D.F) :
    D.bound ∅ a X = D.g X - 2 := by
  obtain ⟨L,hL,h⟩ := D.attain hn (show X ≠ D.T ∅ by simp [T,hp]) a
  simpa [raw,mass,subset_empty.mp hL] using h

theorem empty_criterion (h : Parts D.F l) (h₂ : 2 ≤ l.length) :
    (D.K ∅ a ≤ amount (D.bound ∅ a) l ↔ 2 * (l.length : ℤ) ≤ D.between l) ∧
    (((l.length:ℤ)-1)*D.K ∅ a ≤ amount (fun X => D.bound ∅ a (D.F \ X)) l ↔
      2 * (l.length : ℤ) ≤ D.between l) := by
  have hh (b : Bool) :
      amount (fun X => D.bound ∅ a (shoreFor D.F b X)) l =
      amount (fun X => D.g (shoreFor D.F b X)) l - (l.length:ℤ) * 2 := by
    have he (X : Faces) (hx : X ∈ l) :=
      D.bound_empty a (h.shores h₂ b hx).1 (h.shores h₂ b hx).2
    rw [amount_eq he,amount_sub,amount_const]
  have he := hh false
  have hf := hh true
  simp only [shoreFor,↓reduceIte,Bool.false_eq_true] at he hf
  have hk : D.K ∅ a = D.m := by simp [K,mass]
  rw [hk,he,hf,(D.between_sums h).1,(D.between_sums h).2.1]
  omega

theorem between_bound (h : Parts D.F l) (h₂ : 2 ≤ l.length)
    (hc : ∀ S ⊆ D.F, S ≠ ∅ → S ≠ D.F → 4 ≤ D.size S) :
    2 * (l.length : ℤ) ≤ D.between l := by
  have hh : amount (fun _ => 4) l ≤ amount D.size l := by
    apply amount_mono
    intro X hx
    exact hc X (h.block hx).2.1 (h.shores h₂ false hx).1 (h.shores h₂ false hx).2
  rw [amount_const,(D.between_sums h).2.2] at hh
  omega
end Net

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {P : Surface V}
theorem no_triangles_cut (p : Plane P G U) (ht : ∀ x y z, ¬Tri G U x y z)
    (S : Faces) (hs : S ⊆ P.faces) (hn : S ≠ ∅) (hp : S ≠ P.faces) :
    4 ≤ p.net.size S := by
  rw [← p.rim_size]
  by_contra! h
  obtain ⟨x,y,z,t,_⟩ := small_cut (p.balance _) (p.nonempty hs hn hp) (by omega)
  exact ht _ _ _ t

theorem no_triangles_partitions (p : Plane P G U) (ht : ∀ x y z, ¬Tri G U x y z)
    (a : Vector) : P.W G U = ∅ ∧ p.net.partTest (P.W G U) a := by
  have he : P.W G U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨x,y,z,t,_⟩ := face_triangle p hi
    exact ht _ _ _ t
  rw [he]; refine ⟨rfl,?_⟩
  rw [Net.partTest,Net.T,sdiff_empty]
  intro l hl h₂
  have hh := p.net.between_bound hl h₂ (no_triangles_cut p ht)
  have hc := p.net.empty_criterion a hl h₂
  exact ⟨hc.1.mpr hh,hc.2.mpr hh⟩
end PW
