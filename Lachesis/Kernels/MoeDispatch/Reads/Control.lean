import Kernels.MoeDispatch.Reads.All

/-! # Readers of the control words

Use the byte position to identify the sender, even for a read of
the last byte of a word. The only read on the done counter is the
increment itself. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {route : Combine.Router}
    (D : H.Sends) (R : H.Ready) (A : Combine.Replay H route)
    {r q s b i : Nat} {l : Location}
include D R A

theorem traffic : Traffic D where
  writes hr hs hb wr ni hit := by
    cases D.by_area R (Area.at_count hr hs hb) wr ni hit with
    | count act => exact ⟨_,_,_,act⟩
  reads hr hs hb rd ni hit := by
    cases D.load_by_area R A (Area.at_count hr hs hb) rd ni hit with
    | count _ _ _ _ act => exact ⟨_,_,_,act⟩

theorem phase_read (U : Prepares H) (cov : TickCoverage H)
    (hr : r < 8) (hl : l ∈ globalBytes r 0 4) :
    ∀ {e}, H.X.Reads e → ¬H.X.IsInit e → H.X.In e l → (U.clock cov).PhaseRead r e := by
  intro e rd ni hit
  obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp hl
  rw [Nat.zero_add] at hit
  cases D.load_by_area R A (Area.at_clock hr hb) rd ni hit with
  | phase _ _ h => exact h U cov

theorem test_read (hs : s < 8) (hr : r < 8)
    (hl : l ∈ globalBytes r (Exchange.offset C.capacity i s) 4) :
    ∀ {e}, H.X.Reads e → ¬H.X.IsInit e → H.X.In e l →
      Test H r (Exchange.offset C.capacity i s) e := by
  intro e rd ni hit
  obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp hl
  unfold Exchange.offset at hit ⊢
  split at hit
  · rename_i even
    rw [ite_eq_left even]
    cases D.load_by_area R A (Area.at_dispatch hr hs hb) rd ni hit with
    | @dispatch q y _ _ hy pos test =>
      have eq : s=q := by unfold At.dispatch at pos; omega
      rwa [eq]
  rename_i odd
  rw [ite_eq_right odd]
  cases D.load_by_area R A (Area.at_combine hr hs hb) rd ni hit with
  | @combine q y _ _ hy pos test =>
    have eq : s=q := by unfold At.combine at pos; omega
    rwa [eq]

theorem done_read (hr : r < 8) (hb : b < 4) :
    ∀ ⦃e⦄, H.X.Reads e → ¬H.X.Writes e → H.X.In e (byte r (At.done+b)) → False := by
  intro e rd nw hit
  cases D.load_by_area R A (Area.at_done hr hb) rd rd.not_init hit with
  | done _ _ wr => exact nw wr

theorem sent_read (hr : r < 8) (hq : q < 8) (hb : b < 4) :
    ∀ ⦃e⦄, H.X.Reads e → ¬H.X.Writes e → H.X.In e (byte r (At.sent q+b)) →
      ∃ t : S.Thread, ∃ hk, t.1.val%8 = r ∧ t.2.2.val = q ∧
        (D.plan t hk).last.bid.chosen ∧
        H.X.ev e = .own t (t,Finish.countAt (D.plan t hk).triggerAt (C.rows (t.1.val/48) r) q+19) 0
          (.acc ⟨heapBytes t.1.val r (At.sent q) 4,
            .read .weak .ret ((D.plan t hk).last.count.value.told.own 0)⟩) := by
  intro e rd nw hit
  cases D.load_by_area R A (Area.at_sent hr hq hb) rd rd.not_init hit with
  | add _ _ _ _ wr => exact (nw wr).elim
  | @sent t hk y rank lane hy pos won ev =>
    obtain rfl : q=t.2.2.val := by unfold At.sent at pos; omega
    exact ⟨t,hk,rank,rfl,won,ev⟩

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.traffic
#print axioms Lachesis.Dispatch.History.Sends.sent_read
