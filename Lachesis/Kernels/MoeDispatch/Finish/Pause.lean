import Kernels.MoeDispatch.Finish.Quiet
import Kernels.MoeDispatch.Finish.Positions
import Kernels.MoeDispatch.Send.Schedule

/-! # Possible waits in a dispatch thread

The rank is a common order on sites, even when lanes execute a
different number of instructions. Each CTA barrier occupies two ranks,
first for the warp arrival and then for the whole CTA. -/

namespace Lachesis.Dispatch.Send.Plan
open Front Finish

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u i k : Nat} {rc : Record}

inductive Pause (p : Plan P j r n z u) : Nat → Nat → Nat → Prop where
  | vote {m : Nat} (hn : n ≠ 0) (hu : u < 32) (hm : m < 4) : Pause p m (p.offerAt m) 1
  | route (hn : n ≠ 0) : Pause p 4 p.gate 1
  | gate (hn : n ≠ 0) : Pause p 5 p.gate 3
  | copy (hn : n ≠ 0) : Pause p 6 p.sent 1
  | sent (hn : n ≠ 0) : Pause p 7 p.sent 3
  | shuffle (hu : u < 32) : Pause p 8 (shuffleAt p.triggerAt n u) 1
  | pass (hu : u < 32) (yes : p.last.bid.chosen) : Pause p 9 (passAt p.triggerAt n u) 1
  | poll (hu : u < 8) (yes : p.last.bid.chosen) : Pause p 10 (postAt p.triggerAt n u+24) 1

def Blocks (rc : Record) (k : Nat) : Prop :=
  ∃ st, rc.own[k]? = some st ∧ ∃ a : Lachesis.Access Location Empty .thread, .acc a ∈ st ∧ a.op.blocks

theorem Blocks.not_quiet (bl : Blocks rc k) (q : Quiet rc) : False := by
  obtain ⟨st,eq,a,mem,yes⟩ := bl
  rw [q st (List.mem_of_getElem? eq) a mem] at yes
  contradiction

private theorem Blocks.meet {pc m x : Nat} {v : Told} {ord : Bool} (bad : Bool)
    (bl : Blocks ⟨rendezvous (S:=S) t m pc x v ord ++ if bad then [[.fail]] else [],[]⟩ k) :
    k = 1 := by
  rcases k with _|_|_|k <;> cases bad <;>
    simp [Blocks,rendezvous,Op.blocks] at bl ⊢

private theorem Blocks.bar {pc m : Nat} {v : Told}
    (bl : Blocks (barrier (S:=S) t m pc v) k) : k = 1 ∨ k = 3 := by
  rcases k with _|_|_|_|k <;> simp [Blocks,barrier,rendezvous,barEvs,Op.blocks] at bl ⊢

private theorem Blocks.spin {ls : List Location} {phase : Nat} {v : Told}
    (bl : Blocks (Dispatch.spin ls phase v) k) : k = 1 := by
  rcases k with _|_|k <;> simp [Blocks,Dispatch.spin,Op.blocks] at bl ⊢

variable (p : Plan P j r n z u)

private theorem batch_pause (bl : Blocks rc k)
    (mem : (i,rc) ∈ p.a.records (S:=S) t C (rowAt t.1.val n) j r n u z) :
    ∃ d, Pause p d i k := by
  rw [Batch.records] at mem
  split at mem
  case isTrue => contradiction
  rename_i hn
  simp only [List.mem_append] at mem
  rcases mem with ((((row|width)|pre)|gate)|fan)|sent
  case isFalse.inr =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp sent)
    rcases bl.bar with rfl|rfl
    · exact ⟨_,.copy hn⟩
    · exact ⟨_,.sent hn⟩
  case isFalse.inl.inr => exact (bl.not_quiet (Quiet.columns _ _ _ fan)).elim
  case isFalse.inl.inl.inr =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp gate)
    rcases bl.bar with rfl|rfl
    · exact ⟨_,.route hn⟩
    · exact ⟨_,.gate hn⟩
  case isFalse.inl.inl.inl.inr => exact (bl.not_quiet (Quiet.inputs _ _ _ pre)).elim
  case isFalse.inl.inl.inl.inl.inr => exact (bl.not_quiet (Quiet.widths _ _ width)).elim
  rw [Lane.records] at row
  split at row
  case isFalse => contradiction
  rename_i hu
  simp only [List.mem_append] at row
  rcases row with (rd|votes)|pub
  · rw [idRead] at rd
    split at rd
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp rd)
      exact (bl.not_quiet (Quiet.load _ _ _)).elim
    contradiction
  case isTrue.inr =>
    split at pub
    · exact (bl.not_quiet (Quiet.publish _ _ pub)).elim
    contradiction
  simp only [ballots,sampleBit,List.mem_append,List.mem_singleton,Prod.mk.injEq] at votes
  rcases votes with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  all_goals
    have step : k = 1 := by rcases k with _|_|k <;> simp [Blocks,ballot,rendezvous,Op.blocks] at bl ⊢
    subst k
  · exact ⟨0,.vote hn hu (by decide)⟩
  · exact ⟨1,.vote hn hu (by decide)⟩
  · exact ⟨2,.vote hn hu (by decide)⟩
  · exact ⟨3,.vote hn hu (by decide)⟩

private theorem flag_pause (bl : Blocks rc k) (yes : p.last.bid.chosen)
    (mem : (i,rc) ∈ p.last.flag.records (S:=S) t.1 C (postAt p.triggerAt n u) r u) :
    ∃ d, Pause p d i k := by
  simp only [Flag.records,List.mem_append] at mem
  rcases mem with (init|pair)|acq
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at init
    rcases init with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact (bl.not_quiet (Quiet.parameter _ _ _ _ _)).elim
    · exact (bl.not_quiet (Quiet.load _ _ _)).elim
    · exact (bl.not_quiet (Quiet.fence _)).elim
  · split at pair
    case isFalse => contradiction
    rename_i hu
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
    rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨rfl,rfl⟩
    · exact (bl.not_quiet (Quiet.parameter _ _ _ _ _)).elim
    · exact (bl.not_quiet (Quiet.store _ _ _ _)).elim
    · exact (bl.not_quiet (Quiet.parameter _ _ _ _ _)).elim
    obtain rfl := bl.spin
    exact ⟨_,.poll hu yes⟩
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp acq)
    exact (bl.not_quiet (Quiet.fence _)).elim

private theorem post_pause (bl : Blocks rc k)
    (mem : (i,rc) ∈ p.last.records (S:=S) t C p.triggerAt j r n u (beforeDone n u)) :
    ∃ d, Pause p d i k := by
  simp only [Data.records,List.mem_append] at mem
  rcases mem with (start|body)|exit
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp start)
    exact (bl.not_quiet (by simp [Quiet])).elim
  case inr =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp exit)
    exact (bl.not_quiet (by simp [Quiet])).elim
  rw [Data.body] at body
  split at body
  case isFalse => contradiction
  rename_i hu
  rcases List.mem_append.mp body with bid|win
  · rw [Bid.records] at bid
    rcases List.mem_append.mp bid with ticket|pick
    · rw [arrival] at ticket
      split at ticket
      case isTrue => contradiction
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ticket
      rcases ticket with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact (bl.not_quiet (Quiet.parameter _ _ _ _ _)).elim
      · exact (bl.not_quiet (Quiet.ticket _ _ _ _ _)).elim
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp pick)
    rw [shuffle] at bl
    have step : k = 1 := by
      split at bl
      · exact Blocks.meet (t:=t) (ord:=false) (m:=beforeDone n u) (pc:=Site.lastWarp)
          (v:=p.last.bid.offers) (x:=Finish.vote n u p.last.bid.done) false bl
      · exact Blocks.meet (t:=t) (ord:=false) (m:=beforeDone n u) (pc:=Site.lastWarp)
          (v:=p.last.bid.offers) (x:=Finish.vote n u p.last.bid.done) true bl
    subst k
    exact ⟨_,.shuffle hu⟩
  split at win
  case isFalse => contradiction
  rename_i yes
  simp only [handoff,List.mem_append] at win
  rcases win with ((fence|pass)|count)|flag
  · split at fence
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp fence)
      exact (bl.not_quiet (Quiet.fence _)).elim
    contradiction
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp pass)
    obtain rfl := Blocks.meet (t:=t) (ord:=true) (m:=beforeDone n u+1)
      (pc:=Site.passCount) (v:=p.last.warp) (x:=0) false bl
    exact ⟨_,.pass hu yes⟩
  · exact (bl.not_quiet (Quiet.counts _ _ count)).elim
  exact p.flag_pause bl yes flag

theorem pause (bl : Blocks rc k) (mem : (i,rc) ∈ p.records) : ∃ d, Pause p d i k := by
  rw [records] at mem
  rcases List.mem_append.mp mem with pre|last
  · rcases List.mem_append.mp pre with enter|batch
    · exact (bl.not_quiet (Quiet.enter _ enter)).elim
    exact p.batch_pause bl batch
  exact p.post_pause bl last

end Lachesis.Dispatch.Send.Plan
#print axioms Lachesis.Dispatch.Send.Plan.pause
