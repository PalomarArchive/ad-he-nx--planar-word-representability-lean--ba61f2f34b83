module
public import PlanarWords.LocalTest
public import PlanarWords.Reading

/-!
# Signs in the notation of the preprint

Here the two input signs really are +1 and −1. A forward cyclic
traversal has one descent and a reversed one has two. The tetrahedral
test admits both the common-order and the two-plus-sign formulations.
-/
@[expose] public section
noncomputable section
namespace PW.Paper
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {U C : Finset V}
  {s σ : Signs V}

def encode (σ : Signs V) : Signs V := fun x y z => 3 - 2 * σ x y z
def decode (s : Signs V) : Signs V := fun x y z => (3 - s x y z) / 2
omit [Fintype V] [DecidableEq V] in
theorem decode_encode (σ : Signs V) : decode (encode σ) = σ := by
  funext x y z; simp only [decode,encode]; omega

def Cyclic (G : SimpleGraph V) (U : Finset V) (s : Signs V) :=
  ∀ ⦃x y z⦄, Tri G U x y z →
    (s x y z = 1 ∨ s x y z = -1) ∧ s x y z = -s y x z ∧ s x y z = s y z x

def K (G : SimpleGraph V) (U : Finset V) (s : Signs V) :=
  ∀ C ⊆ U, Clique G C → C.card = 4 → ∃ r : V → ℕ, Function.Injective r ∧
    ∀ ⦃x y z⦄, Tri G C x y z → s x y z = encode (turn (desc r)) x y z

/-- Label the four vertices x,y,z,t. Use the face order (yzt),(xtz),(xyt),(xzy)
from Lemma 2. A sum of zero for four signs means exactly two are positive. -/
def Tetrahedral (G : SimpleGraph V) (U : Finset V) (s : Signs V) :=
  ∀ ⦃x y z t⦄, Tri G U x y z → Tri G U x z t → Tri G U x y t → Tri G U y z t →
    s y z t + s x t z + s x y t + s x z y = 0

omit [Fintype V] [DecidableEq V] in
theorem Cyclic.roundtrip (h : Cyclic G U s) {x y z} (p : Tri G U x y z) :
    encode (decode s) x y z = s x y z := by
  have := (h p).1; unfold encode decode; omega

omit [Fintype V] [DecidableEq V] in
theorem Cyclic.swap (h : Cyclic G U s) {x y z} (p : Tri G U x y z) :
    s x z y = -s x y z := by
  have := (h p.rev).2.2
  have := (h p).2.1
  omega

omit [Fintype V] [DecidableEq V] in
theorem Cyclic.rules (h : Cyclic G U s) (k : Tetrahedral G U s) : SignRules G U (decode s) := by
  constructor
  · intro x y z p; have := (h p).1; unfold decode; omega
  · intro x y z p; have := (h p).1; have := (h p).2.1; unfold decode; omega
  · intro x y z p; unfold decode; rw [(h p).2.2]
  · intro x y z t p q r u
    have := k p q r u
    have := h.swap p; have := h.swap q
    have ha := h.roundtrip p; have hb := h.roundtrip q
    have hc := h.roundtrip r; have hd := h.roundtrip u
    unfold encode at ha hb hc hd
    omega

omit [Fintype V] in
theorem cyclic_of_orders (h : LocalOrders G U σ) : Cyclic G U (encode σ) := by
  intro x y z p
  have := h.triangle p; unfold encode; omega

omit [Fintype V] [DecidableEq V] in
theorem k_of_orders (h : LocalOrders G U σ) : K G U (encode σ) := by
  intro C hc cl hn
  obtain ⟨r,hi,hs⟩ := h C hc cl hn.le
  refine ⟨r,hi,?_⟩
  intro x y z t
  unfold encode; rw [hs t]

omit [Fintype V] in
theorem tetra_of_k (h : K G U s) : Tetrahedral G U s := by
  intro x y z t p q r u
  let C := ({x,y,z,t} : Finset V)
  have hc : C ⊆ U := by
    have := p.1.src; have := p.1.dst; have := p.2.1.dst; have := q.2.1.dst
    unfold C; fsets
  have cl : Clique G C := by
    have := p.1.adj; have := p.2.1.adj; have := p.2.2.adj
    have := q.2.1.adj; have := q.2.2.adj; have := r.2.1.adj
    intro a b ha hb he
    simp only [C,mem_insert,mem_singleton] at ha hb
    grind [SimpleGraph.Adj.symm]
  have hn : C.card = 4 := by
    simp [C,p.1.ne,p.2.1.ne,p.2.2.ne.symm,q.2.1.ne,q.2.2.ne.symm,r.2.1.ne]
  obtain ⟨f,hf,hs⟩ := h C hc cl hn
  have tri {a b c} (u : Tri G U a b c) (ha : a ∈ C) (hb : b ∈ C) (hc' : c ∈ C) :
      s a b c = encode (turn (desc f)) a b c :=
    hs (cl.triangle (Subset.refl C) ha hb hc' u.1.ne u.2.1.ne u.2.2.ne)
  rw [tri u (by simp [C]) (by simp [C]) (by simp [C]),
      tri q.rev.rot (by simp [C]) (by simp [C]) (by simp [C]),
      tri r (by simp [C]) (by simp [C]) (by simp [C]),
      tri p.rev.rot (by simp [C]) (by simp [C]) (by simp [C])]
  have o : Orient G U (desc f) := descOrient hf
  have := o.rev p.1; have := o.rev p.2.1; have := o.rev p.2.2
  have := o.rev q.2.1; have := o.rev q.2.2; have := o.rev r.2.1
  unfold encode turn; omega

theorem lemma_two_tetrahedron (h : Cyclic G U s) : K G U s ↔ Tetrahedral G U s := by
  refine ⟨tetra_of_k,fun t => ?_⟩
  have hk := k_of_orders (h.rules t).localOrders
  intro C hc cl hn
  obtain ⟨r,hi,hs⟩ := hk _ hc cl hn
  exact ⟨r,hi,fun {_ _ _} p => (h.roundtrip (p.up hc)).symm.trans (hs p)⟩

omit [Fintype V] [DecidableEq V] in
theorem decode_diamond (h : Diamond G U s) : Diamond G U (decode s) := by
  intro x y a b p q e; unfold decode; rw [h p q e]

omit [Fintype V] [DecidableEq V] in
theorem encode_diamond (h : Diamond G U σ) : Diamond G U (encode σ) := by
  intro x y a b p q e; unfold encode; rw [h p q e]

omit [Fintype V] [DecidableEq V] in
theorem facial_value (h : Cyclic G U s) {x y z} (p : Tri G U x y z) :
    3 - decode s x y z = if s x y z = 1 then 2 else 1 := by
  have := (h p).1; unfold decode; split <;> omega
end PW.Paper

