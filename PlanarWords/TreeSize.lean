module
public import PlanarWords.Recognition

/-! A linear bound on the number of pieces and a quadratic bound on
the size of each dual, with no restriction on the input degrees. -/
@[expose] public section
noncomputable section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U A B : Finset V}
  {P : Surface V}

def Pieces.leaves : {U : Finset V} → Pieces G U → ℕ
  | _, .small _ _ => 1
  | _, .leaf _ _ => 1
  | _, .join _ l r => leaves l + leaves r

def quota (n : ℕ) := if n = 0 then 1 else if n = 1 then 2 else
  if n = 2 then 4 else if n = 3 then 8 else 16 * (n - 3)

theorem quota_ge (n : ℕ) : 1 ≤ quota n := by unfold quota; split_ifs <;> omega
theorem quota_le (n : ℕ) : quota n ≤ 16 * n + 1 := by unfold quota; split_ifs <;> omega
private theorem quota_split {a b n : ℕ} (ha : a < n) (hb : b < n) (h : a+b ≤ n+3) :
    quota a + quota b ≤ quota n := by
  unfold quota; split_ifs <;> omega

omit [Fintype V] in
theorem Plane.bounded_pieces (p : Plane P G U) : ∃ d : Pieces G U, d.leaves ≤ quota U.card := by
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    by_cases sm : Small G U
    · exact ⟨.small sm.1 sm.2,quota_ge _⟩
    by_cases at' : Atom G U
    · exact ⟨.leaf P (at'.terminal sm p),quota_ge _⟩
    obtain ⟨A,B,ha,hb,s,hs⟩ := split_of_not_atom at'
    obtain ⟨pa,hpa⟩ := p.restrict s.left
    obtain ⟨pb,hpb⟩ := p.restrict s.right
    obtain ⟨da,ha'⟩ := ih A ha hpa
    obtain ⟨db,hb'⟩ := ih B hb hpb
    refine ⟨.join s da db,(Nat.add_le_add ha' hb').trans
      (quota_split (card_lt_card ha) (card_lt_card hb) ?_)⟩
    have := card_union_add_card_inter A B
    have := card_le_card (union_subset s.left s.right)
    omega

theorem edge_limit (p : Plane P G U) :
    p.net.E.card ≤ Fintype.card V * Fintype.card V := by
  simpa only [Fintype.card_prod] using card_le_univ p.net.E

theorem face_limit (p : Plane P G U) :
    p.net.F.card ≤ Fintype.card V * Fintype.card V + 1 := by
  rcases P.faces.eq_empty_or_nonempty with h|⟨r,hr⟩
  · change P.faces.card ≤ _
    simp [h]
  let S := (darts G U).image (fun e => P.left e.1 e.2)
  have hh : P.faces ⊆ insert r S := by
    intro i hi
    by_contra hn
    have he (x y : V) (e : Edge G U x y) : i ≠ P.left x y := by
      intro hx
      exact hn (mem_insert.mpr (.inr (mem_image.mpr ⟨(x,y),mem_darts.mpr e,hx.symm⟩)))
    have eq := p.connected (fun j => mark j {i}) (fun x y e => by
      simp [mark,(he x y e).symm,(he y x e.flip).symm]) i hi r hr
    simp [mark,Ne.symm (show i ≠ r from fun h => hn (mem_insert.mpr (.inl h)))] at eq
  have hd : (darts G U).card ≤ Fintype.card V * Fintype.card V := by
    simpa only [Fintype.card_prod] using card_le_univ (darts G U)
  exact (card_le_card hh).trans ((card_insert_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hd) le_rfl))
end PW

