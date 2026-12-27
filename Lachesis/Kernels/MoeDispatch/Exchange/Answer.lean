import Kernels.MoeDispatch.Exchange.Order

/-!
# Every successful poll reads its own exchange

First bound the age of its source using earlier polls of the same word.
Then use the intervening exchange on the other word in the opposite
direction to bound the sender's lead. Neither induction assumes the
whole execution or even the polling thread has finished.
-/

namespace Lachesis.Dispatch.Exchange.Flags
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (F : Flags H)
  {i j s r : Nat} {w e : H.E}

private theorem cause (hr : r < 8) {k : Nat} {p : H.E} (hw : F.sent j s r w)
    (hp : F.poll k s r p) (he : F.poll i s r e) (src : H.X.ReadsFrom w p)
    (par : j%2 = k%2) (lt : k < i) : H.X.Cause w e := by
  have obs : H.X.Obs w p := .inl (.single ⟨src, F.strong hr hw hp par⟩)
  exact .inr (.inl ⟨p, obs, F.seen hr hp he lt⟩)

theorem lower (hs : s < 8) (hr : r < 8) (he : F.poll i s r e) :
    ∃ j w, i ≤ j ∧ j%2 = i%2 ∧ F.sent j s r w ∧ H.X.ReadsFrom w e := by
  induction i using Nat.strong_induction_on generalizing e with
  | ind i ih =>
    have prior (two : 2 ≤ i) :
        ∃ k v, i-2 ≤ k ∧ k%2 = i%2 ∧ F.sent k s r v ∧ H.X.Cause v e := by
      obtain ⟨t,_,_,_,tgrid,ev⟩ := F.polls he
      have lt : i-2 < i := by omega
      obtain ⟨p,hp⟩ := F.prior (b := e) hs hr lt tgrid (by simp [thOf,ev])
      obtain ⟨k,v,hk,par,hv,src⟩ := ih _ lt hp
      exact ⟨k,v,hk,by omega,hv,F.cause hr hv hp he src par lt⟩
    obtain ⟨rd,nw⟩ := F.read he
    have fp := F.poll_fp hr he
    have at_e : H.X.In e (byte r (offset C.capacity i s)) := by
      rw [In,fp]
      exact AllReduce.globalBytes.mem.mpr ⟨0,by decide,rfl⟩
    have at_v {k v} (par : k%2 = i%2) (hv : F.sent k s r v) :
        H.X.In v (byte r (offset C.capacity i s)) := by
      rw [In,F.post_fp hr hv,same par]
      exact AllReduce.globalBytes.mem.mpr ⟨0,by decide,rfl⟩
    rcases F.source hs hr he with ⟨two,init⟩ | ⟨j,w,par,hw,src,eq⟩
    · obtain ⟨k,v,_,same,hv,cause⟩ := prior two
      obtain ⟨a,rf⟩ := H.ok.wf.rf_total _ _ rd at_e
      obtain ⟨wr,ni,_⟩ := F.post hv
      exact (H.ok.no_read_init rf (init _ _ rf) wr (at_v same hv) ni
        (fun e => nw (e ▸ wr)) cause).elim
    · refine ⟨j,w,?_,par,hw,src⟩
      by_contra! old
      have diff : i ≠ j+2 := by
        rintro rfl
        exact tag_next _ _ eq.symm
      obtain ⟨k,v,hk,same,hv,cause⟩ := prior (by omega)
      have co := F.co hs hr hw hv (by omega) (par.trans same.symm)
      have wr := (F.post hv).1
      exact H.ok.no_read_overwritten (src.2 _ at_e) wr (at_v same hv)
        (fun e => H.ok.wf.co_irrefl _ (e ▸ co)) (fun e => nw (e ▸ wr)) cause co

/-- A later use of the same flag requires an intervening poll in the
opposite direction. -/
theorem crossed (hs : s < 8) (hr : r < 8) (hw : F.sent j s r w) (le : i+2 ≤ j) :
    ∃ k v, i < k ∧ F.sent k r s v ∧ H.X.Before v w := by
  obtain ⟨t,_,_,tgrid,ev⟩ := F.posts hw
  have lt : i+1 < j := le
  obtain ⟨p,hp⟩ := F.prior (b := w) hr hs lt tgrid (by simp [thOf,ev])
  obtain ⟨k,v,hk,_,hv,src⟩ := F.lower hr hs hp
  exact ⟨k,v,hk,hv,.head (.inr (.inr src.1)) (F.passed hs hp hw lt)⟩

theorem answer (hs : s < 8) (hr : r < 8) (he : F.poll i s r e) :
    ∃ w, F.sent i s r w ∧ H.X.ReadsFrom w e := by
  obtain ⟨j,w,le,par,hw,src⟩ := F.lower hs hr he
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨w,hw,src⟩
  obtain ⟨k,v,ik,hv,bef⟩ := F.crossed hs hr hw (i := i) (by omega)
  obtain ⟨l,rf⟩ := src.1
  exact (H.ok.time.2 _ _ _ rf ((F.passed hr he hv ik).trans bef)).elim

theorem observes (hs : s < 8) (hr : r < 8) (hw : F.sent i s r w)
    (he : F.poll i s r e) : H.X.Obs w e := by
  obtain ⟨_,ha,src⟩ := F.answer hs hr he
  rw [F.once hw ha]
  exact .inl (.single ⟨src, F.strong hr ha he rfl⟩)

end Lachesis.Dispatch.Exchange.Flags
#print axioms Lachesis.Dispatch.Exchange.Flags.answer
