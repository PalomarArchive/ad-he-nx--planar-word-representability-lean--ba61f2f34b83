module
public import PlanarWords.Circular

/-! The shortest bad cycle argument (Lemma 3). -/
@[expose] public section
namespace PW
open List
variable {V : Type} {G : SimpleGraph V} {U : Finset V}
  {l a b : Darts V} {x y u v : V} {r : V → ℕ}

theorem Walk.start_mem (p : Walk G U x y a) (hn : x ≠ y) : x ∈ verts a := by
  cases p <;> simp [verts] at *

theorem Walk.compress (hi : Function.Injective r) (p : Walk G U x y a)
    (hu : u ∈ verts a) (ha : Complete G (a ++ [(y,x)])) (hx : u ≠ x) (hy : u ≠ y) :
    Walk G U x y [(x,u),(u,y)] ∧ wt (desc r) [(x,u),(u,y)] ≤ wt (desc r) a := by
  obtain ⟨b,c,h,hb,hc,_⟩ := p.split hu
  have hx' : x ∈ verts a := by
    rw [h]; simpa [verts] using (mem_append_left (verts c) (hb.start_mem hx.symm))
  have ex : Edge G U x u := ⟨p.src,hb.dst,ha (by simp [verts] at hx' ⊢; exact .inl hx')
    (by simp [verts] at hu ⊢; exact .inl hu) hx.symm⟩
  have ey : Edge G U u y := ⟨hb.dst,p.dst,ha (by simp [verts] at hu ⊢; exact .inl hu)
    (by simp [verts]) hy⟩
  refine ⟨.cons ex (.one ey),?_⟩
  have := desc_lower hi hb hx.symm
  have := desc_lower hi hc hy
  rw [h,wt_append,wt_cons,wt_cons,wt_nil]; omega

private theorem missing_across (p : Walk G U x y a) (q : Walk G U y x b)
    (he : x ≠ y) (ha : Complete G (a ++ [(y,x)])) (hb : Complete G (b ++ [(x,y)]))
    (hn : ¬Complete G (a ++ b)) :
    ∃ u v, u ∈ verts a ∧ v ∈ verts b ∧ u ≠ x ∧ u ≠ y ∧ v ≠ y ∧ v ≠ x ∧
      u ≠ v ∧ ¬G.Adj u v := by
  have hx := p.start_mem he
  have hy := q.start_mem he.symm
  have hd {c : Darts V} {s t : V} (h : Complete G (c ++ [(s,t)])) :
      ∀ i j, (i ∈ verts c ∨ i = s) → (j ∈ verts c ∨ j = s) → i ≠ j → G.Adj i j := by
    intro i j hi hj ne; apply h _ _ ne <;> simp [verts] at * <;> assumption
  have h₁ := hd ha
  have h₂ := hd hb
  unfold Complete at hn
  push Not at hn
  obtain ⟨u,v,hu,hv,huv,hn⟩ := hn
  have hh : verts (a ++ b) = verts a ++ verts b := map_append
  rw [hh,mem_append] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact (hn (h₁ u v (.inl hu) (.inl hv) huv)).elim
  · refine ⟨u,v,hu,hv,?_,?_,?_,?_,huv,hn⟩ <;> grind
  · refine ⟨v,u,hv,hu,?_,?_,?_,?_,huv.symm,fun e => hn e.symm⟩ <;> grind
  · exact (hn (h₂ u v (.inl hu) (.inl hv) huv)).elim

theorem four_across (hi : Function.Injective r) (p : Walk G U x y a) (q : Walk G U y x b)
    (he : x ≠ y) (ha : Complete G (a ++ [(y,x)])) (hb : Complete G (b ++ [(x,y)]))
    (hn : ¬Complete G (a ++ b)) (hc : wt (desc r) a + wt (desc r) b ≤ 1) :
    ∃ k, Bad G U r k ∧ k.length = 4 := by
  obtain ⟨u,v,hu,hv,hux,huy,hvy,hvx,ne,h⟩ := missing_across p q he ha hb hn
  obtain ⟨pa,hpa⟩ := p.compress hi hu ha hux huy
  obtain ⟨pb,hpb⟩ := q.compress hi hv hb hvy hvx
  have pp : Walk G U u v [(u,y),(y,v)] := by
    cases pa with | cons _ f =>
      cases pb with | cons g _ => exact f.append (Walk.one g)
  have qq : Walk G U v u [(v,x),(x,u)] := by
    cases pb with | cons _ f =>
      cases pa with | cons g _ => exact f.append (Walk.one g)
  refine ⟨_,bad_of_pair hi pp qq ne h ?_,rfl⟩
  simp only [wt_cons,wt_nil] at hpa hpb ⊢
  omega

private theorem shorten (hi : Function.Injective r) (h : Bad G U r l)
    (hn : ¬Chordless G U l) :
    (∃ k, Bad G U r k ∧ k.length < l.length) ∨ ∃ k, Bad G U r k ∧ k.length = 4 := by
  unfold Chordless at hn
  push Not at hn
  obtain ⟨x,y,a,b,p,q,hp,he,h₁,h₂⟩ := hn
  have e : Edge G U x y := ⟨p.src,p.dst,he⟩
  have hc := h.2.1
  rw [wt_perm hp,wt_append] at hc
  have hl := hp.length_eq; rw [length_append] at hl
  have pa := p.append (Walk.one e.flip)
  have pb := q.append (Walk.one e)
  have ha := desc_closed hi pa (by simp)
  have hb := desc_closed hi pb (by simp)
  have hh : wt (desc r) (a ++ [(y,x)]) + wt (desc r) (b ++ [(x,y)]) = 2 := by
    have := (descOrient hi).rev e
    simp only [wt_append,wt_cons,wt_nil]
    omega
  by_cases ca : Complete G (a ++ [(y,x)])
  · by_cases cb : Complete G (b ++ [(x,y)])
    · right
      have hn' : ¬ Complete G (a ++ b) := by
        intro c
        have hpp : verts l ~ verts (a ++ b) := hp.map Prod.fst
        exact h.2.2 (fun _ _ i j => c (hpp.subset i) (hpp.subset j))
      exact four_across hi p q he.ne ca cb hn' hc.le
    · left
      exact ⟨_,⟨⟨⟨_,pb⟩,desc_nodup hi pb (by omega),by simp; omega⟩,by omega,cb⟩,by simp; omega⟩
  · left
    exact ⟨_,⟨⟨⟨_,pa⟩,desc_nodup hi pa (by omega),by simp; omega⟩,by omega,ca⟩,by simp; omega⟩

theorem lemma_three (hi : Function.Injective r) (h : ¬Good G U (desc r)) :
    ∃ l, Bad G U r l ∧ (l.length = 4 ∨ 5 ≤ l.length ∧ Chordless G U l) := by
  classical
  rw [valid_iff hi,not_not] at h
  have ex : ∃ n : ℕ, ∃ l, Bad G U r l ∧ l.length = n := by
    obtain ⟨l,hl⟩ := h; exact ⟨_,l,hl,rfl⟩
  obtain ⟨l,hl,he⟩ := Nat.find_spec ex
  by_cases hc : Chordless G U l
  · have := hl.four
    exact ⟨l,hl,by by_cases h4 : l.length = 4; exact .inl h4; exact .inr ⟨by omega,hc⟩⟩
  rcases shorten hi hl hc with ⟨k,hk,hlt⟩|⟨k,hk,h4⟩
  · have := Nat.find_min' ex (show ∃ l, Bad G U r l ∧ l.length = k.length from ⟨k,hk,rfl⟩)
    omega
  · exact ⟨k,hk,.inl h4⟩
end PW

