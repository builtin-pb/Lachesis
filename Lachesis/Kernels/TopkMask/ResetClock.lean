import Kernels.TopkMask.LaneSuffix
import Kernels.TopkMask.LaneFinish
import Kernels.TopkMask.SignalTime
import Kernels.TopkMask.LaneOne

/-! # The last two mandatory barriers and the conditional third

A read of the flag already implies an arrival at the second barrier
by thread zero. The proof does not require a complete execution or
a value yet for the returning increment. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t u : S.Thread}
    {i j k n : Nat} {e : H.E} {x : Ev (Option Nat × Loc)}

theorem leader_exists (H : History S) (t : S.Thread) :
    ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧ u.2.2.val = 0 := by
  obtain ⟨_,hc⟩ := H.call t.1
  exact ⟨⟨t.1,t.2.1,⟨0,by rw [hc.nthreads]; decide⟩⟩,rfl,rfl,rfl⟩

namespace Trace
variable (T : H.Trace t) (U : H.Trace u)

noncomputable def lastBar := Sites.start S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count

theorem lastBar_eq (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val) : T.lastBar = U.lastBar := by
  unfold lastBar
  rw [T.same_rows U hk (congrArg (·/3) hc)]
  exact Radix.same_start _ hk hc

theorem reset_clock (clean : ¬H.X.Failed)
    (seen : T.seq.endPos+j < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos (T.seq.endPos+j)) k x)
    (hw : weight (T.seq.done.take j) = n) (hn : n ≤ 3) :
    H.barIndex t (T.path.pos (T.seq.endPos+j)) = T.lastBar + n := by
  have h := T.reset_time seen he
  rw [hw,limitMeet,T.counted seen he] at h
  have bd : n ≤ Sites.width S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count := by
    rw [T.reset_width]; exact hn
  rw [T.clock clean seen he,h,Sites.sites,Sites.within bd]
  unfold lastBar Sites.elapsed
  omega

theorem reset_prior (clean : ¬H.X.Failed) (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (he : H.X.ev e = .own u (u,i) k x) (lt : U.lastBar+n < H.barIndex u i)
    {pc : Nat} {z : Record} {b l : Nat} {y : Ev (Option Nat × Loc)}
    (get : T.seq.done[j]? = some (pc,z)) (q : Lane.Quiet z)
    (own : (z.own[b]?).bind (·[l]?) = some y) (hw : weight (T.seq.done.take j) = n)
    (hn : n ≤ 3) :
    T.seq.endPos+j < T.path.count ∧
      ∃ f, H.X.ev f = .own t (t,T.path.pos (T.seq.endPos+j)) b y := by
  rw [←T.lastBar_eq U hk hc] at lt
  obtain ⟨a⟩ := T.reached he hk hc lt
  have lim := (T.counters le_rfl fun d hd => a.limits clean hd
    (le_trans ((Sites.start_strict _ _ hd).le) (Nat.le_add_right T.lastBar n))).2
  have time : Lane.barriersBefore (Sites.sites t)
      (weight (T.seq.full.take (T.seq.endPos+j))) ≤ T.lastBar+n := by
    have bd : n ≤ Sites.width S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count := by
      rw [T.reset_width]; exact hn
    rw [T.exit_weight,lim,hw,Sites.sites,Sites.within bd]
    unfold lastBar Sites.elapsed
    omega
  have earlier := a.prior clean time (T.reset_get get) q
  obtain ⟨f,hf,_⟩ := T.prior a.seen a.event (.inl earlier) (T.reset_get get) own
  exact ⟨earlier.trans a.seen,f,hf⟩

namespace Finish
variable {T U} (F : T.Finish) (G : U.Finish)

theorem stored (lead : t.2.2.val = 0) (clean : ¬H.X.Failed)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (he : H.X.ev e = .own u (u,i) 0 (.acc ⟨Reset.flag u,.read .weak .ret (G.reply.1.own 0)⟩)) :
    T.seq.endPos+3 < T.path.count ∧
    ∃ f, H.X.ev f = .own t (t,T.path.pos (T.seq.endPos+3)) 0
      (.acc ⟨Reset.flag t,.write .weak F.value⟩) := by
  obtain ⟨_,⟨_,_,_,bad⟩|⟨rfl,seen,_⟩⟩ := G.flag_cases he
  · cases bad
  have h := U.reset_clock clean seen he G.read_weight (by decide)
  have lt : U.lastBar+1 < H.barIndex u (U.path.pos (U.seq.endPos+G.flagPos)) := by rw [h]; omega
  exact T.reset_prior U clean hk hc he lt (F.store_get lead) Lane.Quiet.writes (l := 0)
    (by simp [Action.writes,value,resetFlag]) (F.write_weight lead) (by decide)

end Finish
end Trace
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Trace.Finish.stored
