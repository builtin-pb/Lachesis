import Kernels.MoeDispatch.Combine.StaticSetup
import Kernels.MoeDispatch.Combine.Output
import Kernels.MoeDispatch.Bar.Shape

/-! # No write to another allocation after the announcement

The map and the second warp's vote affect shared storage. A failure
during either step still leaves the address of the output row alone.
A failed CTA barrier cannot be followed by a store. -/

namespace Lachesis.Dispatch.Combine.Static
open Front Flow

variable {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {i k j r u : Nat} {C : Calls}

private theorem bar_private {m : Nat} {v : Told} :
    Local t.1.val (Bar.arrival (S.prog.env t) Site.combineRows m v) true := by
  simp [Local,internal,Bar.arrival,syncEvs,meetEv,barEvs,History.meet,History.bar,Op.writes]

private theorem path_closed :
    check 58 99 [2,4,10,11,15,43] true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1500000 in
theorem after_selection (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : t.2.1.val < C.rows j r) (hu : u < 256)
    (p : Trace (t:=t) T i k 58 (preserved t.2.1.val u (C.tensor j r 6)) true) :
    ∃ n, Trace (t:=t) T i n (S.prog.env t).code.length [] true := by
  obtain ⟨k,_,p⟩ := p.region h (by decide : 58 ≤ 99) path_closed
  have p := p.silent (advance_output H h hc hr hj hx p.walk)
  let op : Instr Reg := .bar (.imm 0) (.imm 0) .sync
  have line := p.walk.here.fetch h rfl (show combineText.line Site.combineRows = (none,op) from rfl)
  have can : Can (S.prog.env t) (T.state (k+3)) op := ⟨.all,.all,_,_,Bar.step _ _ _ _⟩
  obtain ⟨v,c,eq⟩ := T.took line can
  unfold op at eq
  rw [Bar.step] at eq
  split at eq
  · obtain ⟨hr',hs⟩ := Prod.mk.inj (Option.some.inj eq)
    have q : Trace (t:=t) T i (k+4) 103 (atCount (output C j r t.2.1.val) u) true := by
      refine ⟨p.le.trans (Nat.le_succ _),?_,?_,?_⟩
      · intro a lo hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
        · exact p.localOnly a lo lt
        rw [← hr',p.pos]
        exact bar_private
      · rw [← hs]; exact congrArg (·+1) p.pos
      · rw [← hs]; exact p.kn
    obtain ⟨n,e⟩ := execute H h hc hr hj hx hu (Trace.atState q.pos q.kn)
    refine ⟨n,q.le.trans e.le,?_,e.pos,e.kn⟩
    intro a lo hi
    rcases Nat.lt_or_ge a (k+4) with h|h
    · exact q.localOnly a lo h
    exact (e.localOnly a h hi).weaken
  · obtain ⟨hr',hs⟩ := Prod.mk.inj (Option.some.inj eq)
    refine ⟨k+4,p.le.trans (Nat.le_succ _),?_,?_,by simp [Knows]⟩
    · intro a lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact p.localOnly a lo lt
      rw [← hr']; simp [Local,Bar.failed]
    rw [← hs]; rfl

end Lachesis.Dispatch.Combine.Static
#print axioms Lachesis.Dispatch.Combine.Static.after_selection
