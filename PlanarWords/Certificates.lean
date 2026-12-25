module
public import PlanarWords.Result
/-!
# Sound and complete rejection certificates

The negative certificates of Section 8 name one partition, a bit to
select complements, and one triangular shore per part. Checking them
does not require verifying that the chosen shores minimize (1).
-/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {T X : Faces} {l : List Faces}

theorem amount_mono {f g : Faces → ℤ}
    (h : ∀ X ∈ l, f X ≤ g X) : amount f l ≤ amount g l := by
  induction l with
  | nil => exact le_rfl
  | cons X l ih =>
    exact add_le_add (h X (by simp)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

def shoreFor (T : Faces) (b : Bool) (X : Faces) := if b then T \ X else X
def threshold (k : ℤ) (s : ℕ) (b : Bool) := if b then ((s:ℤ)-1)*k else k

theorem Parts.shores (h : Parts T l) (h₂ : 2 ≤ l.length)
    (b : Bool) (hx : X ∈ l) : shoreFor T b X ≠ ∅ ∧ shoreFor T b X ≠ T := by
  obtain ⟨hn,hs,hc⟩ := h.block hx
  have hp : X ≠ T := by intro he; rw [he] at hc; omega
  have hh := hn.ne_empty
  cases b
  · exact ⟨hh,hp⟩
  · simp only [shoreFor,↓reduceIte]
    refine ⟨fun he => hp (Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp he)),?_⟩
    obtain ⟨i,hi⟩ := hn
    intro he
    have ht : i ∈ T \ X := he.symm ▸ hs hi
    exact (mem_sdiff.mp ht).2 hi

namespace Net
variable {β : Type} (D : Net β) (W : Faces) (a : Vector)

/-- One bit, one finite partition, and a table of triangular shores.
Only table entries indexed by actual parts are used. -/
def Rejection :=
  ∃ (l : List Faces) (b : Bool) (L : Faces → Faces),
    Parts (D.T W) l ∧ 2 ≤ l.length ∧ (∀ X ∈ l, L X ⊆ W) ∧
    amount (fun X => D.raw a (shoreFor (D.T W) b X) (L X)) l <
      threshold (D.K W a) l.length b

theorem rejection_iff : D.Rejection W a ↔ ¬D.partTest W a := by
  constructor
  · rintro ⟨l,b,L,h,h₂,hl,hlt⟩ hp
    have hh := hp l h h₂
    have hs : threshold (D.K W a) l.length b ≤
        amount (fun X => D.bound W a (shoreFor (D.T W) b X)) l := by
      cases b
      · exact hh.1
      · exact hh.2
    exact hlt.not_ge (hs.trans (amount_mono fun X hx =>
      D.le_raw (h.shores h₂ b hx).1 (h.shores h₂ b hx).2 a (hl X hx)))
  · intro hn
    unfold partTest Inequalities at hn
    push Not at hn
    obtain ⟨l,hl,h₂,hfail⟩ := hn
    have bad : ∃ b, amount (fun X => D.bound W a (shoreFor (D.T W) b X)) l <
        threshold (D.K W a) l.length b := by
      by_cases h : D.K W a ≤ (l.map (D.bound W a)).sum
      · exact ⟨true,hfail h⟩
      · exact ⟨false,lt_of_not_ge h⟩
    obtain ⟨b,hb⟩ := bad
    have hh (X : Faces) : ∃ L, L ⊆ W ∧
        (X ∈ l → D.bound W a (shoreFor (D.T W) b X) = D.raw a (shoreFor (D.T W) b X) L) := by
      by_cases hx : X ∈ l
      · obtain ⟨L,hL,he⟩ := D.attain (hl.shores h₂ b hx).1 (hl.shores h₂ b hx).2 a
        exact ⟨L,hL,fun _ => he⟩
      · exact ⟨∅,empty_subset _,fun h => False.elim (hx h)⟩
    choose L hs he using hh
    exact ⟨l,b,L,hl,h₂,fun X _ => hs X,lt_of_le_of_lt
      (amount_mono (fun X hx => (he X hx).symm.le)) hb⟩
end Net

namespace Paper
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}

def rejected (s : Signs V) : {U : Finset V} → Pieces G U → Prop
  | _, .small _ _ => False
  | U, .leaf P t => t.plane.net.Rejection (P.W G U) (demands P G U (decode s))
  | _, .join _ A B => rejected s A ∨ rejected s B

theorem rejected_iff (d : Pieces G U) (s : Signs V) : rejected s d ↔ ¬faceTests s d := by
  induction d with
  | small => simp [rejected,faceTests]
  | join _ _ _ l r => rw [rejected,l,r,faceTests,not_and_or]
  | @leaf U P t =>
    rw [rejected,faceTests,Net.rejection_iff]
    by_cases h : 2 ≤ (t.plane.net.T (P.W G U)).card
    · simp [h]
    · have hp : t.plane.net.partTest (P.W G U) (demands P G U (decode s)) :=
        Inequalities.vacuous (lt_of_not_ge h)
      simp [hp]

theorem certificate (d : Pieces G univ) (s : Signs V)
    (hc : Cyclic G univ s) (hd : Diamond G univ s) (hk : K G univ s) :
    rejected s d ↔ ¬∃ r : V → ℕ, Function.Injective r ∧
      (direct G univ (desc r)).IsSemiTransitiveOrientationOf G ∧
      ∀ ⦃x y z⦄, Tri G univ x y z → s x y z = encode (turn (desc r)) x y z := by
  rw [← realization d s,rejected_iff]
  simp [passes,hc,hd,hk]
end Paper
end PW
