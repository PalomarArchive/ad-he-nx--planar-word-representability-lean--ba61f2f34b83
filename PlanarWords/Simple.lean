module
public import PlanarWords.Triangle

/-! Reduction from arbitrary integral circulations to simple circuits. -/
@[expose] public section
namespace PW
open List
variable {V : Type} {G : SimpleGraph V} {U : Finset V} {w : Weight V}
  {l m : Darts V} {x y u v : V}

def verts (l : Darts V) : List V := l.map Prod.fst

def Complete (G : SimpleGraph V) (l : Darts V) :=
  ∀ ⦃x y⦄, x ∈ verts l → y ∈ verts l → x ≠ y → G.Adj x y

def SimpleCycle (G : SimpleGraph V) (U : Finset V) (l : Darts V) :=
  (∃ x, Walk G U x x l) ∧ (verts l).Nodup ∧ 3 ≤ l.length

theorem Walk.split (p : Walk G U x y l) (hu : u ∈ verts l) :
    ∃ a b, l = a ++ b ∧ Walk G U x u a ∧ Walk G U u y b ∧ b ≠ [] := by
  induction p with
  | nil => simp [verts] at hu
  | @cons x z y l e q ih =>
    change u ∈ x :: verts l at hu
    rcases mem_cons.mp hu with rfl|hu
    · exact ⟨[],_,rfl,.nil e.src,.cons e q,by simp⟩
    obtain ⟨a,b,rfl,r,s,h⟩ := ih hu
    exact ⟨_,_,rfl,.cons e r,s,h⟩

theorem Walk.repeatVertex (p : Walk G U x y l) (hn : ¬ (verts l).Nodup) :
    ∃ u a b c, l = a ++ (b ++ c) ∧ Walk G U x u a ∧ Walk G U u u b ∧
      Walk G U u y c ∧ b ≠ [] ∧ c ≠ [] := by
  induction p with
  | nil => simp [verts] at hn
  | @cons x z y l e q ih =>
    change ¬ (x :: verts l).Nodup at hn
    by_cases h : x ∈ verts l
    · obtain ⟨a,b,rfl,r,s,hb⟩ := q.split h
      exact ⟨x,[],_,_,rfl,.nil e.src,.cons e r,s,by simp,hb⟩
    obtain ⟨u,a,b,c,rfl,pa,pb,pc,hb,hc⟩ := ih fun h' => hn (nodup_cons.mpr ⟨h,h'⟩)
    exact ⟨u,_,_,_,rfl,.cons e pa,pb,pc,hb,hc⟩

theorem Walk.between (p : Walk G U x x l) (hu : u ∈ verts l) (hv : v ∈ verts l) :
    ∃ a b, l ~ a ++ b ∧ Walk G U u v a ∧ Walk G U v u b := by
  obtain ⟨a,b,rfl,pa,pb,_⟩ := p.split hu
  have hh : v ∈ verts (b ++ a) := (perm_append_comm.map Prod.fst).subset hv
  obtain ⟨c,d,he,pc,pd,_⟩ := (pb.append pa).split hh
  exact ⟨c,d,by rw [← he]; exact perm_append_comm,pc,pd⟩

theorem Good.complete (h : Good G U w) (p : Walk G U x x l) (hc : wt w l ≤ 1) :
    Complete G l := by
  intro u v hu hv hn
  obtain ⟨a,b,he,pa,pb⟩ := p.between hu hv
  rw [wt_perm he,wt_append] at hc
  exact (h.circuit hn pa pb hc).2

theorem noFour_length (hn : NoFour G U) (p : Walk G U x x l)
    (hs : (verts l).Nodup) (hc : Complete G l) : l.length ≤ 3 := by
  by_contra! hlen
  cases p with
  | nil => simp at hlen
  | @cons _ b _ _ ab q =>
    cases q with
    | nil => simp at hlen
    | @cons _ c _ _ bc r =>
      cases r with
      | nil => simp at hlen
      | @cons _ d _ m cd s =>
        cases s with
        | nil => simp at hlen
        | @cons _ e _ k de t =>
          simp only [verts,map_cons,nodup_cons,mem_cons] at hs hc
          have h₀ : G.Adj x c := hc (by simp [verts]) (by simp [verts]) (by grind)
          have h₁ : G.Adj b d := hc (by simp [verts]) (by simp [verts]) (by grind)
          have h₂ : G.Adj d x := hc (by simp [verts]) (by simp [verts]) (by grind)
          exact hn ⟨ab,bc,⟨bc.dst,ab.src,h₀.symm⟩⟩
            ⟨ab,⟨ab.dst,cd.dst,h₁⟩,⟨cd.dst,ab.src,h₂⟩⟩ cd.adj

def WalkClosed (G : SimpleGraph V) (U : Finset V) (l : Darts V) :=
  ∃ x, Walk G U x x l ∧ l ≠ []

theorem reduce_simple (R : Darts V → Prop) (hperm : ∀ l k, l ~ k → R k → R l)
    (hadd : ∀ l k, WalkClosed G U l → WalkClosed G U k → R l → R k → R (l ++ k))
    (hstep : ∀ x l, Walk G U x x l → (verts l).Nodup → l ≠ [] → R l)
    (x : V) (l : Darts V) (p : Walk G U x x l) (hne : l ≠ []) : R l := by
  by_cases hs : (verts l).Nodup
  · exact hstep x l p hs hne
  obtain ⟨u,a,b,c,he,pa,pb,pc,hb,hc⟩ := p.repeatVertex hs
  have hn := length_pos_iff.mpr hc
  have hn' := length_pos_iff.mpr hb
  have h₁ := reduce_simple R hperm hadd hstep u b pb hb
  have h₂ := reduce_simple R hperm hadd hstep x (a ++ c) (pa.append pc) (by simp [hc])
  have hp : l ~ b ++ (a ++ c) := by
    rw [he,← append_assoc,← append_assoc]
    exact perm_append_comm.append_right c
  exact hperm _ _ hp (hadd b _ ⟨_,pb,hb⟩ ⟨_,pa.append pc,by simp [hc]⟩ h₁ h₂)
termination_by l.length
decreasing_by all_goals rw [he]; simp only [length_append]; omega

end PW

