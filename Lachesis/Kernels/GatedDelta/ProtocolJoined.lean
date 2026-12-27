import Kernels.GatedDelta.ProtocolLast
import Kernels.GatedDelta.ProtocolSupply

/-! # Which returns are shared across a warp

Warp-wide elections precede every product commit and every loader
expectation. For a value tile the lane-zero return immediately follows
a full-mask warp barrier. All other uses below are local to one lane.
-/

namespace Lachesis.GatedDelta.Protocol

open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {J : Journal H c} {s t : Place k c} {x y : MbWord} {m p n : Nat}

def across (w : Nat) (x : Channel) (b : Bool) (p : Nat) : Prop :=
  w = 8 ∨ w = 10 ∨ w = 9 ∧ p = 0 ∨ x = .value ∧ b = true

def Journal.Joined (J : Journal H c) : Prop :=
  ∀ ⦃s t : Place k c⦄ ⦃a x m y n p⦄, J.atEvent t a → t.op = .arrive y n p →
    across t.w y.channel y.back p → s.Selected J.lead → s.op = .wait x m →
    s.w = t.w → s.i = t.i → s.tick.rank < t.tick.rank → ∃ q, J.atEvent s q

theorem Journal.localWait (sel : s.Selected J.lead) (hs : s.op = .wait x m)
    {a : H.E} (active : J.atEvent t a) (w : s.w = t.w) (l : s.lane = t.lane)
    (lt : Earlier s.i s.tick t.i t.tick) : ∃ q, J.atEvent s q := by
  have elect : s.elect = t.elect := by rw [sel.2,active.selected.2,w,l]
  obtain ⟨u,i,hc,hw,hl,he,ht,e⟩ := active
  rw [← w] at hw
  rw [← l] at hl
  rw [← elect] at he
  have front : (J.xs u).filterMap Tree.mark <+: trace k c s.w s.lane s.elect := by
    rw [← hw,← hl,← he]
    exact J.front hc
  rw [← w,← l,← elect] at ht
  obtain ⟨j,hj,pos⟩ := ht.prior s.lt front s.mem lt
  have mark : J.markAt u j (.wait x m) := by rw [← hs]; exact ⟨hc,pos.item⟩
  obtain ⟨_,_,_,origin,_⟩ := position_issuer e
  obtain ⟨q,hq,_⟩ := mark.record.prior origin hj
  rw [← hs] at hq
  exact ⟨q,u,j,hc,hw,hl,he,pos,hq⟩

theorem Journal.Joined.passed (joins : J.Joined)
    (sel : s.Selected J.lead) (hs : s.op = .wait x m)
    (sel' : t.Selected J.lead) (ht : t.op = .arrive y n p)
    (warp : s.w = t.w) (task : s.i = t.i) (rank : s.tick.rank < t.tick.rank)
    (same : s.lane = t.lane ∨ across t.w y.channel y.back p)
    (filled : J.Filled y n) : ∃ q, J.atEvent s q := by
  obtain ⟨a,h⟩ := filled p (t.mem.update t.lt ht).2.2
  obtain ⟨u,active,hu⟩ := h.locate
  obtain rfl := sameArrival ht sel' hu active.selected
  rcases same with l | cross
  · exact J.localWait sel hs active warp l (.inr ⟨task,rank⟩)
  · exact joins active ht cross sel hs warp task rank

namespace Schedule

variable {w lane p n u : Nat} {x : Channel} {b : Bool}
    {lead : Nat → Nat}

/-- Pick an opposite-direction contributor in the observing warp.
The observer itself is chosen when there is no collective. -/
private def Candidate (w lane u : Nat) (lead : Nat → Nat) (x : Channel) (b : Bool)
    (p l : Nat) : Prop :=
  p < (MbWord.mk x (!b) 0).mode.slots ∧ l < 32 ∧
    Owner w l (decide (l = lead w)) p u x (!b) ∧ (lane = l ∨ across w x (!b) p)

theorem responder (leadOK : ∀ w < 12, lead w < 32)
    (hw : w < 12) (hl : lane < 32) (use : (x,b) ∈ observers w)
    (pair : x.paired) (ne : x ≠ .state) (u : Nat) :
    ∃ p l, p < (MbWord.mk x (!b) 0).mode.slots ∧ l < 32 ∧
      Owner w l (decide (l = lead w)) p u x (!b) ∧
      (lane = l ∨ across w x (!b) p) := by
  have hle := leadOK w hw
  change ∃ p l, Candidate w lane u lead x b p l
  unfold observers at use
  split_ifs at use <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at use
  · rcases use with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals refine ⟨32*w+lane,lane,?_⟩
    all_goals simp [Candidate,MbWord.mode,Channel.fullCount,Channel.parts,
      Channel.backCount,Exec.Ring.Mode.slots,Owner]; omega
  · rcases use with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨32*w+lane,lane,?_⟩
      simp [Candidate,MbWord.mode,Channel.backCount,Exec.Ring.Mode.slots,Owner]
      omega
    · contradiction
    · refine ⟨w-4,0,?_⟩
      simp [Candidate,MbWord.mode,Channel.backCount,Exec.Ring.Mode.slots,Owner,across]
      omega
    all_goals refine ⟨32*w+lane-128,lane,?_⟩
    all_goals simp [Candidate,MbWord.mode,Channel.fullCount,Channel.parts,
      Channel.backCount,Exec.Ring.Mode.slots,Owner]; omega
  · rcases use with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals refine ⟨0,lead w,?_⟩
    all_goals simp [Candidate,MbWord.mode,Channel.fullCount,Channel.parts,
      Channel.backCount,Exec.Ring.Mode.slots,Owner,across]; omega
  · rcases use with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals refine ⟨0,lead w,?_⟩
    all_goals simp [Candidate,MbWord.mode,Channel.fullCount,Channel.parts,
      Exec.Ring.Mode.slots,Owner,across]; omega
  · rcases use with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals try contradiction
    · refine ⟨1,lead w,?_⟩
      simp [Candidate,MbWord.mode,Channel.backCount,Exec.Ring.Mode.slots,Owner,across]
      omega
    · refine ⟨1,lead w,?_⟩
      simp [Candidate,MbWord.mode,Channel.backCount,Exec.Ring.Mode.slots,Owner,across]
      omega
    all_goals refine ⟨0,lead w,?_⟩
    all_goals simp [Candidate,MbWord.mode,Channel.fullCount,Channel.parts,
      Channel.backCount,Exec.Ring.Mode.slots,Owner,across]; omega
  · rcases use with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals refine ⟨lane,lane,?_⟩
    all_goals simp [Candidate,MbWord.mode,Channel.fullCount,Channel.parts,
      Channel.backCount,Exec.Ring.Mode.slots,Owner]; omega

end Schedule
end Lachesis.GatedDelta.Protocol
