import Kernels.SparseAttention.OutputTraceSite

/-! # Extracting one batch of output actions and values -/

namespace Lachesis.SparseAttention.Tree.Trace
open Front Output

variable {k : KLaunch} {t : Thread k} {r s j m n a : Nat}
  {live : Bool} {xs : List Tree.Item} {acc : Nat → Nat} {q : Tree}

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.maxSteps 220

private theorem oLoad (tr : Trace m (Tree.oBatch t r s j live a q) xs n .done) :
    ∃ pre ys acc, xs = pre ++ ys ∧ pre.length = loads live ∧
      (live = true → Soft.Site pre 0 m (readSite t j) (fun x => acc = Soft.tensorWord x.told x.pick)) ∧
      (live = true → Soft.Site pre 1 (m+1) (tcWait t (loadPC j+1) false .done)) ∧
      (live = false → acc = fun _ => 0) ∧
      Trace (m+loads live) (oWrite t s j (factor live a) acc (oBarrier t j (oSend t r s j q))) ys n .done := by
  cases live
  · exact ⟨[],xs,fun _ => 0,rfl,rfl,by simp,by simp,fun _ => rfl,tr⟩
  · unfold Tree.oBatch at tr
    simp only [↓reduceIte] at tr
    obtain ⟨x0,xs,rfl,h0,tr⟩ := tr.uncons
    obtain ⟨x1,xs,rfl,h1,tr⟩ := tr.uncons
    exact ⟨[x0,x1],xs,Soft.tensorWord x0.told x0.pick,rfl,rfl,
      fun _ => ⟨x0,rfl,h0,rfl⟩,fun _ => ⟨x1,rfl,h1,trivial⟩,by simp,tr⟩

private theorem oVectors (tr : Trace m (oWrite t s j a acc q) xs n .done) :
    ∃ pre ys, ∃ vs : Nat → Nat, xs = pre ++ ys ∧ pre.length = 8 ∧
      (∀ v < 8, Soft.Site pre v m (vectorSite t s j v a acc)
        (fun x => x.recd = vectorRecord t s j v (vs v))) ∧
      (∀ v < 8, Words (fun z => acc (8*v+z)) a (vs v)) ∧
      Trace m q ys n .done := by
  obtain ⟨x0,xs,rfl,h0,tr⟩ := tr.uncons
  obtain ⟨x1,xs,rfl,h1,tr⟩ := tr.uncons
  obtain ⟨x2,xs,rfl,h2,tr⟩ := tr.uncons
  obtain ⟨x3,xs,rfl,h3,tr⟩ := tr.uncons
  obtain ⟨x4,xs,rfl,h4,tr⟩ := tr.uncons
  obtain ⟨x5,xs,rfl,h5,tr⟩ := tr.uncons
  obtain ⟨x6,xs,rfl,h6,tr⟩ := tr.uncons
  obtain ⟨x7,xs,rfl,h7,tr⟩ := tr.uncons
  obtain ⟨v0,w0,e0⟩ := h0.effect
  obtain ⟨v1,w1,e1⟩ := h1.effect
  obtain ⟨v2,w2,e2⟩ := h2.effect
  obtain ⟨v3,w3,e3⟩ := h3.effect
  obtain ⟨v4,w4,e4⟩ := h4.effect
  obtain ⟨v5,w5,e5⟩ := h5.effect
  obtain ⟨v6,w6,e6⟩ := h6.effect
  obtain ⟨v7,w7,e7⟩ := h7.effect
  let vs := fun v => [v0,v1,v2,v3,v4,v5,v6,v7].getD v 0
  refine ⟨[x0,x1,x2,x3,x4,x5,x6,x7],xs,vs,rfl,rfl,?_,?_,tr⟩
  · intro v hv
    interval_cases v
    · exact ⟨x0,rfl,h0,e0⟩
    · exact ⟨x1,rfl,h1,e1⟩
    · exact ⟨x2,rfl,h2,e2⟩
    · exact ⟨x3,rfl,h3,e3⟩
    · exact ⟨x4,rfl,h4,e4⟩
    · exact ⟨x5,rfl,h5,e5⟩
    · exact ⟨x6,rfl,h6,e6⟩
    · exact ⟨x7,rfl,h7,e7⟩
  · intro v hv
    interval_cases v
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6
    · exact w7

private theorem oPublish (tr : Trace m (oBarrier t j q) xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ pre.length = 2+extra j ∧
      Soft.Site pre 0 m (fence (.proxy (.sp .shared)) .done) ∧
      (j = 3 → Soft.Site pre 1 m (fence .tcBefore .done)) ∧
      Soft.Site pre (1+extra j) m (bar t (syncPC j) .all .done) ∧
      Trace (m+1) q ys n .done := by
  unfold oBarrier at tr
  obtain ⟨x0,xs,rfl,h0,tr⟩ := tr.uncons
  by_cases hj : j = 3
  · subst j
    obtain ⟨x1,xs,rfl,h1,tr⟩ := tr.uncons
    obtain ⟨x2,xs,rfl,h2,tr⟩ := tr.uncons
    exact ⟨[x0,x1,x2],xs,rfl,rfl,⟨x0,rfl,h0,trivial⟩,fun _ => ⟨x1,rfl,h1,trivial⟩,
      ⟨x2,rfl,h2,trivial⟩,tr⟩
  · rw [ite_eq_right hj] at tr
    obtain ⟨x1,xs,rfl,h1,tr⟩ := tr.uncons
    rw [extra,ite_eq_right hj]
    exact ⟨[x0,x1],xs,rfl,rfl,⟨x0,rfl,h0,trivial⟩,fun h => (hj h).elim,⟨x1,rfl,h1,trivial⟩,tr⟩

private theorem oSend (tr : Trace m (Tree.oSend t r s j q) xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ pre.length = elects t + sends t ∧
      (wp t < 2 → Soft.Site pre 0 m (elect t (electPC j) .done)) ∧
      (wp t < 2 → elected t → Soft.Site pre 1 (m+1) (oStore k t.1 r s (Output.strip (wp t) j) .done)) ∧
      Trace (m+elects t) q ys n .done := by
  unfold Tree.oSend at tr
  by_cases hw : wp t < 2
  · rw [ite_eq_left hw] at tr
    obtain ⟨x,xs,rfl,hx,tr⟩ := tr.uncons
    by_cases win : elected t
    · rw [ite_eq_left win] at tr
      obtain ⟨y,xs,rfl,hy,tr⟩ := tr.uncons
      simp only [elects,sends,ite_eq_left hw,ite_eq_left (And.intro hw win)]
      exact ⟨[x,y],xs,rfl,rfl,fun _ => ⟨x,rfl,hx,trivial⟩,fun _ _ => ⟨y,rfl,hy,trivial⟩,tr⟩
    · rw [ite_eq_right win] at tr
      rw [elects,sends,ite_eq_left hw,ite_eq_right (by simp [win])]
      exact ⟨[x],xs,rfl,rfl,fun _ => ⟨x,rfl,hx,trivial⟩,fun _ he => (win he).elim,tr⟩
  · rw [ite_eq_right hw] at tr
    rw [elects,sends,ite_eq_right hw,ite_eq_right (by simp [hw])]
    exact ⟨[],xs,rfl,rfl,fun h => (hw h).elim,fun h => (hw h).elim,tr⟩

theorem oSegment (tr : Trace m (Tree.oBatch t r s j live a q) xs n .done) :
    ∃ pre ys acc vs, xs = pre ++ ys ∧ pre.length = period t live + extra j ∧
      Batch t r s j a m 0 live pre acc vs ∧ Trace (m+meetings t live) q ys n .done := by
  obtain ⟨d,xs,u,rfl,hd,load,ready,zero,tr⟩ := oLoad tr
  obtain ⟨v,xs,vs,rfl,hv,write,words,tr⟩ := oVectors tr
  obtain ⟨f,xs,rfl,hf,proxy,before,sync,tr⟩ := oPublish tr
  obtain ⟨p,xs,rfl,hp,elect,send,tr⟩ := oSend tr
  rw [show m+loads live+1+elects t = m+meetings t live by unfold meetings; omega] at tr
  refine ⟨d ++ (v ++ (f ++ p)),xs,u,vs,by simp only [List.append_assoc],?_,?_,tr⟩
  · simp only [List.length_append,hd,hv,hf,hp,period]
    omega
  refine ⟨fun h => (load h).append _,fun h => (ready h).append _,zero,
    fun z hz => ((write z hz).append _).after _ (by omega),words,?_,?_,?_,?_,?_⟩
  · exact ((proxy.append _).after v (j := 8) (by omega)).after d (by omega)
  · intro h
    exact (((before h).append _).after v (j := 9) (by omega)).after d (by omega)
  · exact ((sync.append _).after v (j := 9+extra j) (by omega)).after d (by omega)
  · intro hw
    exact (((elect hw).after f (j := 2+extra j) (by omega)).after v
      (j := 10+extra j) (by omega)).after d (by omega)
  · intro hw win
    exact (((send hw win).after f (j := 3+extra j) (by omega)).after v
      (j := 11+extra j) (by omega)).after d (by omega)

end Lachesis.SparseAttention.Tree.Trace
