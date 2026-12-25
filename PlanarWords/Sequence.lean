module
public import PaperLib.Combinatorics.WordRepresentable.Characterization
public import PlanarWords.Walk
@[expose] public section
namespace PW
variable {V : Type} {G : SimpleGraph V} {U : Finset V} {x y : V} {w : Weight V}
def direct (G : SimpleGraph V) (U : Finset V) (w : Weight V) : Digraph V :=
  ⟨fun x y => Edge G U x y ∧ w x y = 0⟩

open Relation
theorem zeroPath (a : x ∈ U) (p : ReflTransGen (direct G U w).Adj x y) :
    ∃ l, Walk G U x y l ∧ wt w l = 0 := by
  induction p with
  | refl => exact ⟨[], .nil a,rfl⟩
  | tail _ e ih =>
    obtain ⟨k,q,hk⟩ := ih
    exact ⟨_,q.append (.one e.1),by simp [e.2,hk]⟩

theorem Good.acyclic (h : Good G U w) : (direct G U w).IsAcyclic := by
  intro x hx
  obtain ⟨y,e,q⟩ := TransGen.head'_iff.mp hx
  obtain ⟨l,p,hp⟩ := zeroPath e.1.dst q
  have := h.lower (Walk.one e.1) p e.1.ne
  simp [hp,e.2] at this

theorem Good.number [Fintype V] (h : Good G U w) :
    ∃ r : V → ℕ, Function.Injective r ∧
      ∀ a b, Edge G U a b → (w a b = 0 ↔ r a < r b) := by
  obtain ⟨r,hr⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp h.acyclic
  refine ⟨fun x => (r x).val, Fin.val_injective.comp r.injective, ?_⟩
  intro a b e
  constructor
  · intro h0; exact hr (u := a) (v := b) ⟨e,h0⟩
  · intro hlt
    by_contra h0
    have := h.rev e
    have := h.bit e
    exact (not_lt_of_ge (le_of_lt hlt)) (hr (u := b) (v := a) ⟨e.flip, by omega⟩)

end PW


namespace PW
open Relation
variable {V : Type} {D : Digraph V} {a b c x y : V}

-- A finite directed sequence with both endpoints.
structure Seq (D : Digraph V) (x y : V) where
  n : ℕ
  f : ℕ → V
  start : f 0 = x
  last : f n = y
  step : ∀ i, i < n → D.Adj (f i) (f (i+1))

namespace Seq
theorem reach (h : ReflTransGen D.Adj a b) : Nonempty (Seq D a b) := by
  induction h with
  | refl => exact ⟨⟨0,fun _ => _,rfl,rfl,by simp⟩⟩
  | @tail b c _ e ih =>
    obtain ⟨p⟩ := ih
    refine ⟨⟨p.n+1, fun i => if i ≤ p.n then p.f i else c, by simp [p.start],
      by simp, ?_⟩⟩
    intro i hi
    by_cases h : i < p.n
    · simpa [h.le,show i+1 ≤ p.n by omega] using p.step i h
    · have h' : i = p.n := by omega
      simp [h',p.last,e]

theorem segment (p : Seq D a b) (i j : ℕ) (hij : i < j) (hj : j ≤ p.n) :
    TransGen D.Adj (p.f i) (p.f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst j; exact .single (p.step i hj)
    exact .tail (ih (by omega) (by omega)) (p.step j hj)

def join (p : Seq D a b) (q : Seq D b c) : Seq D a c where
  n := p.n + q.n
  f i := if i < p.n then p.f i else q.f (i-p.n)
  start := by
    split
    · exact p.start
    · rename_i h
      rw [Nat.zero_sub,q.start,← p.last,show p.n = 0 by omega,p.start]
  last := by simp [q.last]
  step := by
    intro i hi
    by_cases h : i+1 < p.n
    · simp [h,show i < p.n by omega,p.step i (by omega)]
    by_cases h' : i < p.n
    · have hh := p.step i h'
      rw [show i+1 = p.n by omega,p.last] at hh
      simp [h,h',show i+1-p.n = 0 by omega,q.start,hh]
    simp [h,h',show i+1-p.n=i-p.n+1 by omega, q.step (i-p.n) (by omega)]

theorem left (p : Seq D a b) (q : Seq D b c) (i : ℕ) (hi : i ≤ p.n) :
    (p.join q).f i = p.f i := by
  change (if i < p.n then _ else _) = _
  split
  · rfl
  · rw [show i=p.n by omega,Nat.sub_self,p.last,q.start]

theorem right (p : Seq D a b) (q : Seq D b c) (i : ℕ) :
    (p.join q).f (p.n + i) = q.f i := by simp [join]

theorem short (h : D.IsSemiTransitive) (p : Seq D a b) (e : D.Adj a b)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.n) : D.Adj (p.f i) (p.f j) := by
  by_cases hn : 3 ≤ p.n
  · let f : Fin (p.n+1) → V := fun i => p.f i.val
    have hinj : Function.Injective f := by
      intro i j hh
      rcases lt_trichotomy i.val j.val with hl|hl|hl
      · exact (h.1.ne_of_transGen (p.segment _ _ hl (by omega)) hh).elim
      · exact Fin.ext hl
      · exact (h.1.ne_of_transGen (p.segment _ _ hl (by omega)) hh.symm).elim
    have hc := h.2 (p.n+1) (by omega) f hinj (fun k hk => p.step k (by omega))
      (by change D.Adj (p.f 0) (p.f (p.n+1-1)); simpa [p.start,p.last])
    exact hc ⟨i,by omega⟩ ⟨j,by omega⟩ hij
  by_cases hx : j = i+1
  · rw [hx]; exact p.step i (by omega)
  rw [show i = 0 by omega, show j=p.n by omega,p.start,p.last]; exact e
end Seq

theorem shortcut (h : D.IsSemiTransitive) (e : D.Adj a b)
    (p : ReflTransGen D.Adj a x) (q : ReflTransGen D.Adj x y)
    (r : ReflTransGen D.Adj y b) (hn : x ≠ y) : D.Adj x y := by
  obtain ⟨p⟩ := Seq.reach p
  obtain ⟨q⟩ := Seq.reach q
  obtain ⟨r⟩ := Seq.reach r
  have hn' : 0 < q.n := by
    by_contra! hh
    exact hn (q.start.symm.trans (by simpa [show q.n = 0 by omega] using q.last))
  have h' := (p.join (q.join r)).short h e (i := p.n+0) (j := p.n+q.n)
    (by omega) (by change p.n + q.n ≤ p.n + (q.n + r.n); omega)
  rw [Seq.right,Seq.right,Seq.left q r 0 (by omega),Seq.left q r q.n (by omega)] at h'
  simpa [q.start,q.last] using h'

end PW

