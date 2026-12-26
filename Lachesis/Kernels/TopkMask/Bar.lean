import Kernels.TopkMask.Script
import Kernels.TopkMask.RangeLaunch

/-! # Barrier zero and exit

A thread first meets its warp. On a successful meeting the model
records the warp arrival and wait and the two CTA stages. A site or
argument mismatch leaves just the meeting and failure. A failed CTA
sync holds every later access, so its list ends there. -/

namespace Lachesis.TopkMask
open Flow Front

abbrev Record := StepOut (Option Nat × Loc)
abbrev Route := Script (Option Nat × Loc) Nat

namespace Bar

variable {S : Launches} {t : S.Thread} {L : Type} {e : Env Nat L}
    {pc m n : Nat} {b : Regs} {bad : StepOut L → Prop}

def agrees (pc : Nat) (v : Told) : Bool :=
  v.ins.all (·.site == pc) && ArgOk 0 v.ins

def arrival (e : Env Nat L) (pc m : Nat) (v : Told) : StepOut L :=
  ⟨syncEvs e { e.start with pc := pc, meets := m } full 0 false v ++
    barEvs (e.bar 0) (0, none) 0 1024 1 true (v.own 2) (v.own 3), []⟩

def failed (e : Env Nat L) (pc m : Nat) (v : Told) : StepOut L :=
  ⟨[[.meet (e.meet full m) ⟨pc, 0⟩ v.ins], [.fail]], []⟩

def sync (e : Env Nat L) (pc : Nat) (tail : Script L Nat) : Script L Nat :=
  Script.ask pc fun m v _ =>
    if agrees pc v then (arrival e pc m v, m+1, tail)
    else (failed e pc m v, m+1, Script.finish)

theorem step (hc : e.barCount 0 true = some 1024) (hp : e.peers full = 32)
    (s : State) (v : Told) (p : Pick) :
    (Instr.bar (.imm 0) (.imm 0) .sync).step e s v p = some
      (if agrees s.pc v then
        (arrival e s.pc s.meets v, { s.adv with meets := s.meets + 1 })
       else (failed e s.pc s.meets v,
          { s.past e (.bar (.imm 0) (.imm 0) .sync) p with meets := s.meets + 1 })) := by
  have i0 : s.barId e (.imm 0) = some 0 := rfl
  have imm (n : Nat) : s.val e (.imm n) = some n := rfl
  have hw : weight e = 1 := by simp [weight, hp]
  simp only [Instr.step, i0, imm, Option.bind_eq_bind, Option.bind_some, Nat.zero_mod,
    show ((BarForm.sync : BarForm Nat) != .arrive) = true from rfl, hc, hw, Option.pure_def]
  simp only [meetStep, Instr.mask, imm, Option.bind_eq_bind, Option.bind_some,
    show full % 2^32 = full from rfl, full_names, guard, ↓reduceIte, Option.pure_def]
  change _ = some (if MeetOk s v.ins && ArgOk 0 v.ins then _ else _)
  simp only [show (0 : BarId).val = 0 from rfl]
  split <;> rfl

theorem ended : Go e (fun _ _ => True) (Script.plan (A := Nat) e bad)
    (fun _ => True) (n+1) e.code.length m b Script.finish := by
  intro s hs
  have hx : Exited e s := by simp [Exited, hs.pc]
  exact .inl ⟨⟨hx, fun _ _ => rfl⟩, fun r z => Exited.stuck hx r z⟩

theorem go {bad : Record → Prop} {tail : Route}
    (H : History S) (live : Nat.blt pc Site.length = true)
    (line : text.line pc = (none, .bar (.imm 0) (.imm 0) .sync))
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+1) (pc+1) (m+1) b tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+2) pc m b (sync (S.prog.env t) pc tail) := by
  refine Go.step (H.ofText t) live line ?_ ?_
  · intro s _
    refine ⟨.all, .all, ?_⟩
    rw [step (H.barCount t) (H.peers t)]
    exact ⟨_, _, rfl⟩
  · rintro s r z hs ⟨v, p, ht⟩ _
    rw [step (H.barCount t) (H.peers t), hs.pc, hs.mt] at ht
    split at ht
    · rename_i ok
      cases ht
      refine .inl ⟨some pc, tail, pc+1, b, (fun _ => True), ?_,
        ⟨congrArg (·+1) hs.pc, rfl, hs.kn, trivial⟩, cont⟩
      exact Script.asked v p (ite_eq_left ok)
    · rename_i badMeet
      cases ht
      refine .inl ⟨some pc, Script.finish, (S.prog.env t).code.length, [], (fun _ => True), ?_,
        ⟨rfl, rfl, ?_, trivial⟩, ended⟩
      · exact Script.asked v p (ite_eq_right badMeet)
      · intro x y h
        cases h

theorem exit (h : OfText e text.line Site.length 0) :
    Go e (fun _ _ => True) (Script.plan e bad) (fun _ => True)
      (n+2) 788 m b (Script.put 788 ⟨[[.exit]], []⟩ Script.finish) := by
  refine Go.step h rfl (i := .exit) rfl (fun _ _ => ⟨.all, .all, _, _, rfl⟩) ?_
  rintro s r z hs ⟨v, p, ht⟩ _
  cases ht
  rw [show ({ s with pc := e.code.length } : State).meets = m from hs.mt]
  exact .inl ⟨some 788, Script.finish, e.code.length, b, (fun _ => True),
    Script.puts, ⟨rfl, rfl, hs.kn, trivial⟩, ended⟩

end Bar
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Bar.go
