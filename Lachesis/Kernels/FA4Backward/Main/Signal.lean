import Kernels.FA4Backward.Main.Poll

/-! # Arrival and transaction counts in the paired kernel

The arrival event contributes one arrival and the indicated number of
expected bytes. The address may be in the peer's window. The return token
keeps the phase of the old value and the other bits supplied by the pick.
Keep the write order in the record, in particular for the relaxed remote
arrival paired with the copy of dS.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {pc m n : Nat}
  {K : State → Prop} {b : Regs} {log : List Record} {f : List Act}
  {done : List Record → Prop}

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def signalRecord (fp : List Place) (sc : Scope) (wr : Wr) (tx : Nat) (u : Told) : Record :=
  ⟨[[.acc ⟨fp,.rmw (.strong (.relaxed,wr) sc) (.mb 1 tx) (some .ret) (u.own 0)⟩]],[]⟩

def Act.signal (fp : List Place) (sc : Scope) (wr : Wr) (tx : Nat) : Act :=
  .localStep fun r => ∃ u, r = signalRecord fp sc wr tx u

set_option maxHeartbeats 4000000 in
/-- Every arrival uses one participant. Where that operand is a register
the preceding load of one is adjacent. Every positive byte count is a literal
loaded before use, across at most the publication of the local half. This is a text check, independent of
which threads reach the lines. -/
theorem signal_text :
    let sites := (List.range 3164).filter fun pc => (backward.line pc).2 matches .arrive ..
    sites.length = 32 ∧ sites.all (fun pc => match backward.line pc with
      | (none,.arrive (.strong (.relaxed,wr) sc) sp _ _ k tx) =>
        (match wr,sc,sp with
          | .release,.cta,.sp .shared | .release,.cluster,.cluster
          | .relaxed,.cluster,.cluster => true
          | _,_,_ => false) &&
        (match k,tx with
          | .imm 1,.imm 0 => true
          | .reg r,.imm 0 =>
            decide (backward.line (pc-1) = (none,.alu .mov r [.imm 1]))
          | .imm 1,.reg r =>
            let loaded := fun i => match backward.line i with
              | (none,.alu .mov d [.imm x]) => decide (r = d ∧ 0 < x ∧ x < 2^20)
              | _ => false
            loaded (pc-1) || (loaded (pc-3) &&
              (backward.line (pc-2)).2 matches .fence (.proxy (.sp .shared)))
          | _,_ => false)
      | _ => false) = true := by decide +kernel

variable {fp : List Place} {sc : Scope} {wr : Wr} {sp : Win} {u : Told}
    {a : Src Reg} {d addr tx : Nat}

/-- Both the ordinary (`tx = 0`) and the byte-counted forms. The
footprint hypothesis is in the instruction's actual window. -/
theorem Active.arrive (h : Active D t) {k x : Src Reg}
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.arrive (.strong (.relaxed,wr) sc) sp d a k x))
    (ha : opd ((block t%2)*PTX.ctaSharedWindow) b a = some addr)
    (hk : opd ((block t%2)*PTX.ctaSharedWindow) b k = some 1)
    (hx : opd ((block t%2)*PTX.ctaSharedWindow) b x = some tx)
    (mem : (S.prog.env t).bytes sp 8 8 addr = some fp) (ht : tx < 2^32)
    (cont : ∀ (u : Told) (z : Nat), (script t done).Walk t K n (pc+1) m
      ((d,Phase.state (u.own 0) z)::b) f (signalRecord fp sc wr tx u::log)) :
    (script t done).Walk t K (n+1) pc m b (.signal fp sc wr tx::f) log := by
  refine localWrite h hp hc (signalRecord fp sc wr tx) d
    (fun u v => Phase.state (u.own 0) (v.num 0)) (fun _ => simple_access)
    ?_ (fun u v => cont u (v.num 0))
  intro s hs told pick
  have loc : (S.prog.env t).mbar sp addr = some fp := mem
  simp only [Instr.step,hs.kn.opd h.text ha,hs.kn.opd h.text hk,hs.kn.opd h.text hx,loc,
    show mbCount (1 % 2^32) = some ⟨1,by decide⟩ from rfl,
    Option.bind_eq_bind,Option.bind_some,Nat.mod_eq_of_lt ht]
  rfl

/-- Consecutive move and arrival for an adjacent pair.
Check the address after the move, so
the rule needs no freshness assumption on the count register. -/
theorem Active.arm (h : Active D t) {r : Reg}
    (hp : pc+2 ≤ 3164)
    (load : backward.line pc = (none,.alu .mov r [.imm tx]))
    (send : backward.line (pc+1) =
      (none,.arrive (.strong (.relaxed,wr) sc) sp d a (.imm 1) (.reg r)))
    (ha : opd ((block t%2)*PTX.ctaSharedWindow) ((r,tx)::b) a = some addr)
    (mem : (S.prog.env t).bytes sp 8 8 addr = some fp) (ht : tx < 2^32)
    (cont : ∀ (u : Told) (z : Nat), (script t done).Walk t K n (pc+2) m
      ((d,Phase.state (u.own 0) z)::(r,tx)::b) f (signalRecord fp sc wr tx u::log)) :
    (script t done).Walk t K (n+2) pc m b (.signal fp sc wr tx::f) log := by
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) load (ns:=[tx]) (w:=tx) rfl rfl rfl rfl ?_
  exact h.arrive (Nat.blt_eq.mpr (by omega)) send ha rfl (by simp [opd]) mem ht cont

/-! ## The event supplied to a barrier plan -/

variable {H : History S} {i k : Nat} {e : H.E} {y : Ev Place}

theorem signal_stage (hr : (H.runs t)[i]? = some (signalRecord fp sc wr tx u))
    (he : H.X.ev e = .own t (t,i) k y) :
    k = 0 ∧ y = .acc ⟨fp,.rmw (.strong (.relaxed,wr) sc) (.mb 1 tx) (some .ret) (u.own 0)⟩ := by
  obtain ⟨i',j,eq,atJ⟩ := H.own he
  have same : i' = i := congrArg Prod.snd eq.symm
  subst i'
  cases k <;> cases j <;> simp [ownAt,hr,signalRecord] at atJ
  exact ⟨rfl,atJ.symm⟩

/-- There is a unique event for this record even when another thread
emits the same signal to the same word. No later stage can be missing. -/
theorem signal_event (hr : (H.runs t)[i]? = some (signalRecord fp sc wr tx u))
    (here : H.Present t i) :
    ∃! e, H.X.ev e = .own t (t,i) 0
      (.acc ⟨fp,.rmw (.strong (.relaxed,wr) sc) (.mb 1 tx) (some .ret) (u.own 0)⟩) := by
  obtain ⟨e,k,y,he⟩ := here
  obtain ⟨rfl,rfl⟩ := signal_stage hr he
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have index {a : H.E} {x : Ev Place} (ha : H.X.ev a = .own t (t,i) 0 x) :
      name a = .own t i 0 0 := by
    obtain ⟨i',j,eq,nm,atJ⟩ := Prog.own_name hn ha
    have same : i' = i := congrArg Prod.snd eq.symm
    subst i'
    cases j with
    | zero => exact nm
    | succ j => simp [ownAt,hr,signalRecord] at atJ
  exact ⟨e,he,fun a ha => inj ((index ha).trans (index he).symm)⟩

/-- Both strengths update the barrier. Only release spelling makes
the arrival itself a release. -/
theorem signal_update (hr : (H.runs t)[i]? = some (signalRecord fp sc wr tx u))
    (he : H.X.ev e = .own t (t,i) k y) :
    Exec.Ring.Arrival H.X e (.mb 1 tx) ∧ (H.X.rel e = true ↔ wr = .release) := by
  obtain ⟨rfl,rfl⟩ := signal_stage hr he
  refine ⟨⟨.thread,sc,wr,some .ret,u.own 0,?_,trivial⟩,?_⟩
  · rw [Exec.acc?,he]
    rfl
  cases wr <;> simp [Exec.rel,Exec.acc?,he,Op.rel]

end Lachesis.Backward.Main

#print axioms Lachesis.Backward.Main.signal_text
#print axioms Lachesis.Backward.Main.Active.arm
#print axioms Lachesis.Backward.Main.Active.arrive
#print axioms Lachesis.Backward.Main.signal_event
#print axioms Lachesis.Backward.Main.signal_update
