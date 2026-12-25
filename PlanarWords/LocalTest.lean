module
public import PlanarWords.ChainOrders

/-! A direct test of the signs using only triples and quadruples. -/
@[expose] public section
namespace PW
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {σ : Signs V}

theorem LocalOrders.rules (h : LocalOrders G U σ) : SignRules G U σ := by
  refine ⟨fun {_ _ _} t => (h.triangle t).1,
    fun {_ _ _} t => (h.triangle t).2.1,fun {_ _ _} t => (h.triangle t).2.2,?_⟩
  intro x y z t p q r s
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
  have hn : C.card ≤ 4 := by
    simp [C,p.1.ne,p.2.1.ne,p.2.2.ne.symm,q.2.1.ne,q.2.2.ne.symm,r.2.1.ne]
  obtain ⟨f,hf,hs⟩ := h C hc cl hn
  have tri {a b c} (u : Tri G U a b c) (ha : a ∈ C) (hb : b ∈ C) (hc' : c ∈ C) :
      σ a b c = turn (desc f) a b c :=
    hs (cl.triangle (Subset.refl C) ha hb hc' u.1.ne u.2.1.ne u.2.2.ne)
  rw [tri p (by simp [C]) (by simp [C]) (by simp [C]),
      tri q (by simp [C]) (by simp [C]) (by simp [C]),
      tri r (by simp [C]) (by simp [C]) (by simp [C]),
      tri s (by simp [C]) (by simp [C]) (by simp [C])]
  have := (descOrient hf).rev p.2.2
  have := (descOrient hf).rev s.2.2
  unfold turn; omega

variable [Fintype V] (G) [DecidableRel G.Adj] (σ)

def triangleAt (x y z : V) := G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
instance (x y z : V) : Decidable (triangleAt G x y z) := by
  unfold triangleAt; infer_instance

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem triangleAt_iff (x y z : V) : triangleAt G x y z ↔ Tri G univ x y z := by
  constructor
  · rintro ⟨p,q,r⟩
    exact ⟨⟨mem_univ _,mem_univ _,p⟩,⟨mem_univ _,mem_univ _,q⟩,⟨mem_univ _,mem_univ _,r⟩⟩
  · exact fun h => ⟨h.1.adj,h.2.1.adj,h.2.2.adj⟩

def localTest : Bool :=
  decide (∀ x y z : V,
    triangleAt G x y z →
    (σ x y z = 1 ∨ σ x y z = 2) ∧ σ x y z + σ y x z = 3 ∧ σ x y z = σ y z x ∧
    ∀ t : V, (triangleAt G x y t → ¬G.Adj z t → σ x y z = σ x y t) ∧
      (triangleAt G x z t → triangleAt G x y t → triangleAt G y z t →
        σ x y z + σ x z t = σ x y t + σ y z t))

theorem localTest_iff : localTest G σ = true ↔ Diamond G univ σ ∧ LocalOrders G univ σ := by
  simp only [localTest,decide_eq_true_eq,triangleAt_iff]
  constructor
  · intro h
    refine ⟨?_,SignRules.localOrders ⟨?_,?_,?_,?_⟩⟩
    · exact fun {x y z t} p => ((h x y z p).2.2.2 t).1
    · exact fun {x y z} p => (h x y z p).1
    · exact fun {x y z} p => (h x y z p).2.1
    · exact fun {x y z} p => (h x y z p).2.2.1
    · exact fun {x y z t} p => ((h x y z p).2.2.2 t).2
  · rintro ⟨hd,hk⟩ x y z p
    have hh := hk.rules
    exact ⟨hh.binary p,hh.reverse p,hh.rotate p,fun _ => ⟨hd p,hh.four p⟩⟩
end PW

