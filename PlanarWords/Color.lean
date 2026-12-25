module
public import PlanarWords.Corollary

/-! A direct three-colour construction and the quadrilateral identity. -/
@[expose] public section
namespace PW
open Finset
variable {V : Type} {G : SimpleGraph V} {U : Finset V} {x y z t : V} {w : Weight V}

theorem three_color {r : V → ℕ} (hr : ∀ i ∈ U, r i ≤ 2)
    (hp : ∀ a b, Edge G U a b → r a ≠ r b) : Good G U (desc r) := by
  have hpath {a b} {l : Darts V} (p : Walk G U a b l) :
      (l.length : ℤ) ≤ r b - (r a : ℤ) + 3 * wt (desc r) l := by
    induction p with
    | nil => simp
    | @cons a b c l e q ih =>
      have h : (1:ℤ) ≤ r b - (r a : ℤ) + 3 * desc r a b := by
        have := hr a e.src
        unfold desc; split <;> omega
      rw [List.length_cons,wt_cons]
      omega
  constructor
  · constructor
    · intro a b e; unfold desc; split <;> omega
    · intro a b e; have := hp a b e; unfold desc; split_ifs <;> omega
  · intro a b l k hn p q h
    have := hpath p
    have := hpath q
    have := p.nonempty hn
    have := q.nonempty hn.symm
    refine ⟨by omega,?_⟩
    by_contra hb
    have := p.two hn hb
    have := q.two hn.symm (fun e => hb e.symm)
    omega

theorem three_color_word [Fintype V] {r : V → ℕ} (hr : ∀ i, r i ≤ 2)
    (hp : ∀ a b, G.Adj a b → r a ≠ r b) : G.IsWordRepresentable :=
  (word_iff_good _).mpr ⟨_,three_color (fun i _ => hr i) (fun a b e => hp a b e.adj)⟩

theorem Good.quad (h : Good G U w) (a : Edge G U x y) (b : Edge G U y z)
    (c : Edge G U z t) (d : Edge G U t x) (hn : x ≠ z) (he : ¬ G.Adj x z) :
    w x y + w y z + w z t + w t x = 2 := by
  have hb (v : Weight V) (hv : Good G U v) :
      2 ≤ v x y + v y z + v z t + v t x := by
    have hh := fun h' => he (hv.circuit hn (.cons a (.one b)) (.cons c (.one d)) h').2
    simp only [wt_cons,wt_nil] at hh
    by_contra! hlt; exact hh (by omega)
  have := hb w h
  have hh := hb (back w) h.backwards
  unfold back at hh
  have := h.rev a; have := h.rev b; have := h.rev c; have := h.rev d
  omega

end PW
