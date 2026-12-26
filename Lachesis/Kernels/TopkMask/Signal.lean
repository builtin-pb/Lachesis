import Kernels.TopkMask.Reset

/-! # One protocol at all three inter-block handoffs

The copy, the prefix initialization and the digit scan use the same
counter. A leader releases before incrementing and waits with acquire.
The exit path uses a returning atomic instead, in Decision. -/

namespace Lachesis.TopkMask.Signal
open Front Flow
variable {S : Launches} {t : S.Thread} {state pc d n m threshold : Nat}
  {b : Regs} {bad : Record → Prop} {tail : Route}

def mark (t : S.Thread) (pc : Nat) (tail : Route) : Route :=
  Script.put pc ⟨[[.fence (.thread .acqRel .gpu)]], []⟩ <|
  Script.ask (pc+2) fun m v _ => (Action.add (stateWord t 3080) 1 (v.own 0) false, m, tail)

def listen (t : S.Thread) (pc threshold : Nat) (tail : Route) : Route :=
  Script.ask pc fun m v _ =>
    (Action.waiting (stateWord t 3080) threshold (v.own 0) (v.own 1), m, tail)

private theorem addr (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (loc : b.lookup 35 = some (groupBase t state + 3080)) :
    opd 0 b (.disp 35 64 0) = some (groupBase t state + 3080) ∧
    (S.prog.env t).bytes (.sp .global) 4 4 (groupBase t state + 3080) =
      some (stateWord t 3080) := by
  obtain ⟨bd,mem⟩ := H.state_at hc (o := 3080) (by decide) rfl
  refine ⟨?_,mem⟩
  rw [opd, loc]
  change some (ofInt 64 (((groupBase t state + 3080 : Nat) : Int) + 0)) = _
  rw [Int.add_zero, ofInt_nat (by omega)]

theorem mark_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (atPC : pc = 174 ∧ d = 154 ∨ pc = 352 ∧ d = 296 ∨ pc = 456 ∧ d = 375)
    (loc : b.lookup 35 = some (groupBase t state + 3080))
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n (pc+3) m ((d,1)::b) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+3) pc m b (mark t pc tail) := by
  have h := H.ofText t
  have lines : text.line pc = (none, .fence (.thread .acqRel .gpu)) ∧
      text.line (pc+1) = (none, .alu .mov d [.imm 1]) ∧
      text.line (pc+2) = (none, .red (.strong (.relaxed, .relaxed) .gpu)
        (.sp .global) 4 1 (.alu (.add 32)) (.disp 35 64 0) [.reg d]) := by
    rcases atPC with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩
  have loc' : ((d,1)::b).lookup 35 = some (groupBase t state + 3080) := by
    rcases atPC with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact loc
  obtain ⟨a,mem⟩ := addr H hc loc'
  refine Action.fence (pc := pc) (tag := some pc) h (Nat.blt_eq.mpr (by unfold Site.length; omega))
    lines.1 Script.puts ?_
  refine Go.alu (pc := pc+1) (ns := [1]) (w := 1) h (Nat.blt_eq.mpr (by unfold Site.length; omega))
    lines.2.1 rfl rfl rfl rfl ?_
  refine Action.reduce (pc := pc+2) h (Nat.blt_eq.mpr (by unfold Site.length; omega)) lines.2.2 a
    (by simp [vals, opd]) mem ?_
  intro v
  exact ⟨some (pc+2), tail, Script.asked { Told.all with own := fun _ => v } Pick.all rfl, cont⟩

theorem listen_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (atPC : pc = 181 ∧ d = 157 ∨ pc = 358 ∧ d = 299 ∨ pc = 462 ∧ d = 378)
    (loc : b.lookup 35 = some (groupBase t state + 3080))
    (ht : b.lookup (d-1) = some threshold) (hn : 0 < threshold) (hu : threshold < 2^31)
    (cont : ∀ x y, Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n (pc+1) m ((d+1,x)::(d,y)::b) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+1) pc m b (listen t pc threshold tail) := by
  have line : text.line pc = (none, poll d) := by
    rcases atPC with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  obtain ⟨a, mem⟩ := addr H hc loc
  refine Action.spin (H.ofText t) (Nat.blt_eq.mpr (by unfold Site.length; omega)) line (by omega) a mem ht hn hu ?_
  intro x y v
  exact ⟨some pc, tail, Script.asked
    { Told.all with own := fun i => if i = 0 then x else y } Pick.all rfl, cont _ _⟩

end Lachesis.TopkMask.Signal
#print axioms Lachesis.TopkMask.Signal.mark_go
#print axioms Lachesis.TopkMask.Signal.listen_go
