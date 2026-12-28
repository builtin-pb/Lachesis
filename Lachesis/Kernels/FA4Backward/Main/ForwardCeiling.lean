import Kernels.FA4Backward.Main.ForwardCount
import Kernels.FA4Backward.Main.ForwardRange

/-! # A lane with a pending poll blocks the next warp meeting

The first meeting that would surpass the stopped lane cannot be
the exceptional grant. In the issuer warp that slot was already
passed, so all 32 distinct lanes would have to arrive. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Exec Named Warp

set_option maxRecDepth 12288
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k : Nat}

variable (emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))

include emb in
theorem limit (h : Active D t) (poll : PollAt D t i)
    (cur : Stopped σ D t (pos t) i) (pres : σ.H.Present t (pos t j)) : j ≤ i := by
  obtain ⟨_,_,_,_,_,_,ha⟩ := poll
  obtain ⟨b,v,wait,_,ev⟩ := cur.poll _ _ _ _ ha
  obtain ⟨e,_,_,past⟩ := pres
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  have done := σ.hp.own_iff.mp past
  have issued : σ.X.IsThread e.val := ⟨_,_,_,_,done⟩
  by_contra! lt
  exact (σ.hang.2.1.2 _ issued).mpr
    (.inl ⟨σ.hang.2.1.1.1 _ issued e.property,_,wait.1,
      .inr (Prog.po_own ro ev done (.inl ((emb t h).mono lt)))⟩) e.property

include emb in
theorem ceiling (before : σ.Earlier 1) (h : Active D t) (poll : PollAt D t i)
    (cur : Stopped σ D t (pos t) i) (same : SameWarp t u)
    (pres : σ.H.Present u (pos u j)) : slot D u j ≤ slot D t i := by
  by_contra! lt
  have hu : Active D u := ⟨same.1.symm.trans h.launch⟩
  obtain ⟨k,hk,a,p,ha,hp,eq⟩ := slot_before lt
  have back : SameWarp u t := ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩
  have ok : Named.line p ≠ 761 := by
    intro bad
    obtain ⟨s,b,hb,bp,m⟩ := Named.peer ha hp back
    have hn : ordinaryPC p = false := by
      cases p <;> simp [Named.line] at bad <;> simp [ordinaryPC,bad]
    obtain ⟨hw,⟨rfl,_⟩|⟨_,_,line⟩|⟨_,_,line⟩⟩ := identify hb bp hn
    · have bound : atTake D t ≤ i :=
        le_of_not_gt fun e => prior_common h before _ e cur.pending
      rcases bound.lt_or_eq with low|rfl
      · exact (slot_lt hb bp low).ne (m.trans eq)
      exact allocated h before hw cur.pending
    · omega
    omega
  obtain ⟨s,b,hb,bp,m,ps⟩ := Forward.saw_all emb hu ha hp ok pres hk back
  rcases (limit emb h poll cur ps).lt_or_eq with low|rfl
  · exact (slot_lt hb bp low).ne (m.trans eq)
  obtain ⟨_,_,_,_,_,_,act⟩ := poll
  cases Option.some.inj (hb.symm.trans act)
  cases bp

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.ceiling
