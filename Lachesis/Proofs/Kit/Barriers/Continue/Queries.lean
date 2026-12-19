import Proofs.Kit.Barriers.Access.Physical
import Proofs.Kit.Barriers.Continue.Basic
import Proofs.Kit.Barriers.Walk.Interpreter

/-!
# Check that a handle query is guarded by its own success test

Search backwards for an interval with no side entrance. Give every
live register at its start a distinct variable. An unconditional
query or silent instruction can propagate expressions. Forget the
destinations of all other instructions. Compare the guard to the
required bit in the expression for the handle, including any repack.

No value of the mailbox, nor even an issued cancel, is a premise here.
-/

namespace Lachesis.Flow.Barriers.Queries

open Front Exec.Protocol

def base (sites : Array Site) (k : Nat) : Bank :=
  bank ((Operands.live sites k).toList.map fun d => (d,some (.var d)))

def forget (b : Bank) (i : Instr Nat) :=
  b.filter fun d _ => !(Warp.writesOf i).contains d

def assign (pc : Nat) (b : Bank) (x : Line) : Bank :=
  if x.1.isSome then forget b x.2 else
    match x.2 with
    | .clcQuery d a bit f => Walk.queryBank id 0 b d a bit f
    | i => ((silent id 0 pc b i).map Prod.snd).getD (forget b i)

def after (code : List Line) (sites : Array Site) (k : Nat) : Nat → Bank
  | 0 => base sites k
  | n+1 =>
    match code[k+n]? with
    | some x => assign (k+n) (after code sites k n) x
    | none => ∅

def closed (code : List Line) (k pc : Nat) : Bool :=
  code.zipIdx.all fun ((g,i),j) => (Warp.succs j g i).all fun q =>
    q ≤ k || pc < q || q == j+1

def same (b : Bank) (p : Nat) (a : Src Nat) (bit : Nat) : Bool :=
  (read id 0 b a).any fun v =>
    (part id v bit 1).any fun t => decide (b[p]? = some (some t))

def witness (code : List Line) (sites : Array Site) (limit pc p : Nat) (a : Src Nat) (bit : Nat) :=
  (List.range limit).any fun n =>
    n ≤ pc && same (after code sites (pc-n) n) p a bit && closed code (pc-n) pc

def field (i : Instr Nat) := i matches .clcQuery _ _ _ (some _)

def handles (code : List Line) (sites : Array Site) (limit : Nat) :=
  code.zipIdx.all fun ((g,i),pc) =>
    match i with
    | .clcQuery _ a bit (some _) =>
      match g with
      | some (p,true) => witness code sites limit pc p a bit
      | _ => false
    | _ => true

def test (fuel limit : Nat) (d : KDecoded) :=
  (Operands.search d.body fuel).any fun u => Operands.check d u && handles d.body u limit

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L}
  {ρ : Valuation} {b : Bank} {g : Guard Nat} {i : Instr Nat}
  {d : KDecoded} {ℓ : KLaunch} {sites : Array Site}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  {Q : Type} [DecidableEq Q] {desc : Description Q} {plan : Schedule Q LocalWord Nat}

private theorem start (ok : Operands.Holds sites s) : ∃ ρ, Holds ρ (base sites s.pc) s := by
  refine ⟨fun d => (s.regs d).getD 0,holds_bank ?_⟩
  intro z hz
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hz
  obtain ⟨n,ha⟩ := Option.isSome_iff_exists.mp (ok a (by simpa using mem))
  exact ⟨n,ha,fits_term.mpr (by simp [Term.eval,ha])⟩

theorem ignores (h : Holds ρ b s) (pres : ∀ d ∉ Warp.writesOf i, s'.regs d = s.regs d) :
    Holds ρ (forget b i) s' := by
  intro d v hv
  rw [forget,Std.HashMap.getElem?_filter',Option.filter_eq_some_iff] at hv
  obtain ⟨n,hv',fit⟩ := h hv.1
  exact ⟨n,(pres _ (by simpa using hv.2)).trans hv',fit⟩

private theorem transfer (hw : e.window = 0) (hb : Holds ρ b s)
    (line : e.code[s.pc]? = some (g,i)) (step : Valid e s r s') (hf : s.fault = false)
    (pres : ∀ d ∉ Warp.writesOf i, s'.regs d = s.regs d) :
    Holds ρ (assign s.pc b (g,i)) s' := by
  cases g with
  | some => exact ignores hb pres
  | none =>
    have ht := took line rfl hf step
    simp only [assign,Option.isSome_none,Bool.false_eq_true,ite_false]
    split
    · rename_i dst src bit fld
      rw [← hw]
      exact Walk.queryBank_holds (fun _ => rfl) hb ht pres
    · cases hs : silent id 0 s.pc b i with
      | none => exact ignores hb pres
      | some pair =>
        obtain ⟨q,b'⟩ := pair
        rw [←hw] at hs
        exact ((silent_ok (e := e) (reduce := id) (fun _ => rfl) hb hs).2 _ _ ht).2.2.2

private theorem fieldCan {p dst a bit fld} (hw : e.window = 0) (hb : Holds ρ b s)
    (test : same b p a bit) (on : Guard.eval e s (some (p,true)) = some true) :
    Can e s (.clcQuery dst a bit (some fld)) := by
  simp only [same,Option.any_eq_true,decide_eq_true_eq] at test
  obtain ⟨v,hv,x,part',pred⟩ := test
  rw [←hw] at hv
  obtain ⟨y,readY,fit⟩ := hb.read (e := e) (reduce := id) (fun _ => rfl) hv
  obtain ⟨m,hm,hit⟩ := hb pred
  have h := part_fits (reduce := id) (fun _ => rfl) fit bit 1
  rw [part',fits_term, fits_term.mp hit] at h
  have bitOn : y.testBit bit = true := by
    have hn : m ≠ 0 := by simpa [Guard.eval,TState.val,hm] using on
    rw [show m = (y.testBit bit).toNat from h.trans (by simp [bits,Nat.toNat_testBit])] at hn
    cases he : y.testBit bit <;> simp [he] at *
  obtain ⟨lo,len⟩ := fld
  apply Operands.existsStep (c := ())
  simp [Instr.step,readY,bitOn,guard,Option.pure_def]

private theorem follows {k pc j n : Nat}
    (ready : desc.Evidence d plan) (ok : Operands.check d sites)
    (hw : ((ℓ.prog d).env t).window = 0)
    (tr : Tape ((ℓ.prog d).env t) rs) (all : closed d.body k pc)
    (bound : pc < d.body.length) (hj : j ≤ rs.length) (live : (tr.st j).fault = false)
    (here : (tr.st j).pc = k+n) (le : k+n ≤ pc) :
    ∃ ρ, Holds ρ (after d.body sites k n) (tr.st j) := by
  induction n generalizing j with
  | zero =>
    have h := Operands.follows ready ok (.inr (Operands.initial ok t)) (tr.prior hj) live
    have hx : ¬Exited ((ℓ.prog d).env t) (tr.st j) := by
      change d.body[(tr.st j).pc]? ≠ none
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    have ht := start (h.resolve_left hx)
    rw [here,Nat.add_zero] at ht
    exact ht
  | succ n ih =>
    cases j with
    | zero =>
      rw [tr.start] at here
      change 0 = k + (n + 1) at here
      omega
    | succ j =>
      have lt : j < rs.length := hj
      have step := tr.step (List.getElem?_eq_getElem lt)
      obtain ⟨clean,g,i,line,F⟩ := Warp.stepFacts step
      have atPc : d.body[(tr.st j).pc]? = some (g,i) := line
      have pred : (tr.st j).pc = k+n := by
        rcases Warp.nextPc_mem (F.pc live) with h|h
        · have rel := List.all_eq_true.mp
            (List.all_eq_true.mp all _ (List.mk_mem_zipIdx_iff_getElem?.mpr atPc)) _ h
          simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at rel
          omega
        change (tr.st (j+1)).pc = d.body.length at h
        omega
      obtain ⟨ρ,prev⟩ := ih (Nat.le_of_lt lt) clean pred (by omega)
      refine ⟨ρ,?_⟩
      have out := transfer hw prev line step clean (F.regs live)
      rw [pred] at out atPc
      rw [after,atPc]
      exact out

theorem progress {fuel limit} {remaining : Instr Nat → Bool}
    (shape : ℓ.cluster = (1,1,1)) (ready : desc.Evidence d plan) (ok : test fuel limit d)
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start rs s)
    (live : s.fault = false)
    (other : Operands.Needed (fun i => remaining i && !(field i)) d ℓ t s) :
    Operands.Needed remaining d ℓ t s := by
  intro g i atPc on need ns read
  by_cases isField : field i
  · rcases i <;> try contradiction
    case clcQuery dst a bit f =>
      cases f with
      | none => cases isField
      | some fld =>
        simp only [test,Option.any_eq_true,Bool.and_eq_true] at ok
        obtain ⟨sites,_,verified,good⟩ := ok
        have pass := List.all_eq_true.mp good _ (List.mk_mem_zipIdx_iff_getElem?.mpr atPc)
        rcases g with _|⟨p,_|_⟩ <;> try contradiction
        change witness d.body sites limit s.pc p a bit at pass
        simp only [witness,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
        obtain ⟨n,_,⟨le,same⟩,cl⟩ := pass
        have hw : ((ℓ.prog d).env t).window = 0 := KLaunch.window_one shape _ _ _
        obtain ⟨tr,ends⟩ := of_run run
        have bnd := List.getElem?_eq_some_iff.mp atPc
        obtain ⟨ρ,hb⟩ := follows (n := n) ready verified hw tr cl bnd.choose le_rfl
          (by rwa [ends]) (by rw [ends]; omega) (by omega)
        rw [ends] at hb
        exact fieldCan hw hb same on
  exact other atPc on (by simp [need,isField]) ns read

end Lachesis.Flow.Barriers.Queries
