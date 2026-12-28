import Kernels.MoeDispatch.Finish.Side

/-! # Reconstructing the phase and the flag from a dispatch walk -/

namespace Lachesis.Dispatch
open Front Exec Finish Exchange

namespace Finish

theorem count_after (base n u : Nat) : shuffleAt base n u < countAt base n u := by
  unfold countAt passAt
  omega

theorem post_after (base n u : Nat) : countAt base n u < postAt base n u := by
  unfold postAt flagAt
  split <;> omega

theorem post_lower (base n u : Nat) : base < postAt base n u := by
  have a := count_after base n u
  have b := post_after base n u
  unfold shuffleAt at a
  split at a <;> omega

end Finish

namespace Send.Plan

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)}
    {j r n z u i k : Nat} {x : Ev Location} {e : H.E} (p : Plan P j r n z u)

theorem past_grid : ∃ g < p.triggerAt, P.recd g = ⟨[[.asyncWait .grid]],[]⟩ := by
  let g := if n = 0 then entry t.1.val+Site.emptyGrid else entry t.1.val+15
  obtain ⟨-,lt,hg⟩ := p.enter.path.record (k:=g) (r:=⟨[[.asyncWait .grid]],[]⟩)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  exact ⟨g,lt.trans_le p.send.path.le,hg⟩

theorem flag_value {b : Nat} (K : Clock H) (pa : P.Aligned)
    (hr : r < 8) (idx : t.1.val = launch b 1 r) (hu : u < 32) (yes : p.last.bid.chosen)
    (he : H.X.ev e = .own t (t,i) k x) (lt : postAt p.triggerAt n u+3 < i) :
    p.last.flag.value = tag C.before (2*b) := by
  obtain ⟨g,ga,grid⟩ := p.past_grid
  have value := K.reply_before hr idx (by decide) (by decide) pa he grid
    (show g < postAt p.triggerAt n u+3 from ga.trans ((post_lower p.triggerAt n u).trans (by omega)))
    (flag_phase_at p.post.path hu yes) lt p.last.flag.phase.pick
  rw [Flag.value, AllReduce.VectorRead.get, value]
  unfold tag
  omega

theorem count_bank {b : Nat} (K : Clock H) (pa : P.Aligned)
    (hr : r < 8) (idx : t.1.val = launch b 1 r) (hu : u < 8) (yes : p.last.bid.chosen)
    (he : H.X.ev e = .own t (t,i) k x) (lt : countAt p.triggerAt n u+4 < i) :
    bank (p.last.count.phase.get 0) = (C.before+b)%2 := by
  obtain ⟨g,ga,grid⟩ := p.past_grid
  have gl : g < countAt p.triggerAt n u+4 := by
    have l := count_after p.triggerAt n u
    unfold shuffleAt at l
    split at l <;> omega
  have tag := K.reply_before hr idx (by decide) (by decide) pa he grid gl
    (count_phase_at p.post.path hu yes) lt p.last.count.phase.pick
  rw [AllReduce.VectorRead.get,tag,even_bank]

theorem signal_word (hu : u < 8) (yes : p.last.bid.chosen) :
    (P.recd (postAt p.triggerAt n u+14)).own[0]? =
      some [.acc ⟨heapBytes t.1.val u (At.dispatch r) 4,
        .write (.strong .relaxed .sys) (p.last.flag.value%2^32)⟩] := by
  rw [triggerAt,signal_at p.post.path hu yes]
  rfl

theorem poll_word (hu : u < 8) (yes : p.last.bid.chosen) :
    (P.recd (postAt p.triggerAt n u+24)).own[1]? =
      some [.acc ⟨heapBytes t.1.val r (At.dispatch u) 4,
        .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true p.last.flag.value true))
          (p.last.flag.spin.own 1)⟩] := by
  rw [triggerAt,spin_at p.post.path hu yes]
  rfl

end Send.Plan
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.Send.Plan.flag_value
#print axioms Lachesis.Dispatch.Send.Plan.count_bank
