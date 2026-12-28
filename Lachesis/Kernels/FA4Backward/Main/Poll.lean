import Kernels.FA4Backward.Main.Meeting
import Kernels.FA4Backward.Ring.Plan

/-! # Polling a phase in the paired kernel

As in `Kernels.FA4Causal.RulesOwn`, the recognized loop leaves its
predicate at one. Keep both events in the record. The relaxed query
can be present in a restriction without the blocking event. Its
condition for return belongs to the execution proof.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Warp Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {pc m n : Nat}
  {K : State → Prop} {b : Regs} {log : List Record} {f : List Act}
  {done : List Record → Prop}

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-- A register result and a record without a warp meeting. The same
rule handles the constant result of the poll and the opaque token of
an arrival. Keep the choice of the token tied to the recorded read. -/
theorem localWrite (h : Active D t) {i : Instr Reg}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,i))
    (R : Told → Record) (d : Reg) (value : Told → Pick → Nat)
    (clean : ∀ u, Simple (R u).own)
    (step : ∀ s, At K s pc m b → ∀ u v, Instr.step (S.prog.env t) s u v i =
      some (R u,(s.set d (value u v)).adv))
    (cont : ∀ u v, (script t done).Walk t K n (pc+1) m
      ((d,value u v)::b) f (R u::log)) :
    (script t done).Walk t K (n+1) pc m b (.localStep (fun r => ∃ u, r = R u)::f) log := by
  refine Script.record h.text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,did⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans did))
  refine ⟨⟨⟨u,rfl⟩,?_⟩,fun _ => ⟨?_,_,_,(hs.set d (value u v)).next,cont u v⟩⟩
  · intro l o ins met
    obtain ⟨st,hst,he⟩ := met.mem
    exact (clean u).2 st hst l o ins he
  cases hf : (R u).fails with
  | false => rfl
  | true =>
    obtain ⟨st,hst,he⟩ := StepOut.fails_iff.mp hf
    exact ((clean u).1 st hst he).elim

def pollRecord (fp : List Place) (sc : Scope) (odd : Bool) (u : Told) (rd : Rd := .acquire) : Record :=
  ⟨[[.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity odd)) (u.own 0)⟩],
    [.acc ⟨fp,.read (.strong rd sc) (.wait (.parity odd)) (u.own 1)⟩]],[]⟩

def Act.poll (fp : List Place) (sc : Scope) (odd : Bool) (rd : Rd := .acquire) : Act :=
  .localStep fun r => ∃ u, r = pollRecord fp sc odd u rd

/-- The return order on the seven tensor-only handoffs. -/
def pollOrder (p : Nat) : Rd :=
  if p ∈ [64,72,80,88,96,144,152] then .relaxed else .acquire

variable {rd : Rd} {fp : List Place} {sc : Scope} {odd : Bool} {u : Told}

set_option maxHeartbeats 4000000 in
/-- Every decoded wait has the empty loop body, tests its own result
on the negative branch, and uses a literal suspend hint. -/
theorem poll_text :
    let sites := backward.program.body.filter fun p => p.2 matches .waitLoop ..
    sites.length = 60 ∧ sites.all (fun p => match p.2 with
      | .waitLoop rd sc d a _ q .. =>
        decide (p = (none,.waitLoop rd sc d a .parity q [] d false (some (.imm 10000000))))
      | _ => false) = true := by decide +kernel

/-- The wait names the local shared word in either scope. The two
answers need not coincide. Neither changes the register value assumed
by the continuation. -/
theorem Active.poll (h : Active D t) {a q : Src Reg} {d addr parity : Nat}
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc =
      (none,.waitLoop rd sc d a .parity q [] d false (some (.imm 10000000))))
    (ha : opd ((block t%2)*PTX.ctaSharedWindow) b a = some addr)
    (hq : opd ((block t%2)*PTX.ctaSharedWindow) b q = some parity)
    (mem : (S.prog.env t).bytes (.sp .shared) 8 8 addr = some fp)
    (bit : Phase.odd .parity parity = odd)
    (cont : ∀ u, (script t done).Walk t K n (pc+1) m ((d,1)::b)
      f (pollRecord fp sc odd u rd::log)) :
    (script t done).Walk t K (n+1) pc m b (.poll fp sc odd rd::f) log := by
  subst odd
  refine localWrite h hp hc (fun u => pollRecord fp sc (Phase.odd .parity parity) u rd) d (fun _ _ => 1)
    (fun _ => by simp [pollRecord,Simple]) ?_ (fun u _ => cont u)
  intro s hs told pick
  let e := S.prog.env t
  have loc : e.mbar (.sp .shared) addr = some fp := mem
  have exit : (Exits e d false (s.set d 1) &&
      (some (s.set d 0)).any (!Exits e d false ·)) = true := by
    simp [Exits,Guard.eval,TState.val,TState.set]
  change ((s.val e a).bind fun x => (e.mbar (.sp .shared) x).bind fun l =>
    (guard ((Exits e d false (s.set d 1) &&
      (some (s.set d 0)).any (!Exits e d false ·)) = true) : Option Unit).bind fun _ =>
    (s.val e q).bind fun v =>
      some (pollRecord l sc (Phase.odd .parity v) told rd,(s.set d 1).adv)) = _
  rw [hs.kn.opd h.text ha,Option.bind_some,loc,Option.bind_some,exit,hs.kn.opd h.text hq]
  rfl

/-! ## Inversion in a history -/

variable {H : History S} {i j k : Nat} {a q e : H.E} {y : Ev Place}

/-- Stage zero alone conveys no successful return. In particular, a
prefix reaching that stage has only the relaxed event at that stage. -/
theorem poll_stages (hr : (H.runs t)[i]? = some (pollRecord fp sc odd u rd))
    (he : H.X.ev e = .own t (t,i) k y) :
    (k = 0 ∧ y = .acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity odd)) (u.own 0)⟩) ∨
    (k = 1 ∧ y = .acc ⟨fp,.read (.strong rd sc) (.wait (.parity odd)) (u.own 1)⟩) := by
  obtain ⟨i',j,eq,atJ⟩ := H.own he
  have same : i' = i := congrArg Prod.snd eq.symm
  subst i'
  rcases k with _|_|k <;> cases j <;> simp [ownAt,hr,pollRecord] at atJ
  · exact .inl ⟨rfl,atJ.symm⟩
  · exact .inr ⟨rfl,atJ.symm⟩

/-- A later thread event forces both stages, even in the completed part
of a stall. The program order facts refer to those same two events. -/
theorem poll_prior (hr : (H.runs t)[i]? = some (pollRecord fp sc odd u rd))
    (he : H.X.ev e = .own t (t,j) k y) (lt : i < j) :
    ∃ a q, H.X.ev a = .own t (t,i) 0
        (.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity odd)) (u.own 0)⟩) ∧
      H.X.ev q = .own t (t,i) 1
        (.acc ⟨fp,.read (.strong rd sc) (.wait (.parity odd)) (u.own 1)⟩) ∧
      H.X.po a q ∧ H.X.po q e := by
  have test : ownAt H.runs t i 0 0 =
      some (.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity odd)) (u.own 0)⟩) := by
    rw [ownAt,hr]; rfl
  have wait : ownAt H.runs t i 1 0 =
      some (.acc ⟨fp,.read (.strong rd sc) (.wait (.parity odd)) (u.own 1)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨a,ha⟩ := H.earlier he (.inl lt) test
  obtain ⟨q,hq⟩ := H.earlier he (.inl lt) wait
  exact ⟨a,q,ha,hq,H.po ha hq (.inr ⟨rfl,by decide⟩),H.po hq he (.inl lt)⟩

/-- A label counts completed phases. The operand tests the parity of
the phase just before that label, including a first wait for phase zero. -/
theorem poll_test {W : Type} {P : Exec.Ring.Plan W H.E} {w : W} {round : Nat}
    (hr : (H.runs t)[i]? = some (pollRecord fp sc odd u rd))
    (he : H.X.ev q = .own t (t,i) 1 y) (hn : (P.mode w).named = false)
    (bit : odd = (round % 2 == 0)) : P.Check H.X w round q := by
  rcases poll_stages hr he with ⟨h,_⟩ | ⟨_,rfl⟩
  · cases h
  subst odd
  exact .inl ⟨hn,_,_,_,_,_,_,_,he⟩

end Lachesis.Backward.Main

#print axioms Lachesis.Backward.Main.poll_text
#print axioms Lachesis.Backward.Main.Active.poll
#print axioms Lachesis.Backward.Main.poll_prior
#print axioms Lachesis.Backward.Main.poll_test
