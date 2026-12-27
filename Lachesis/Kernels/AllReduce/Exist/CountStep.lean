import Proofs.Exist.Fit
import Proofs.Kit.Warp.LaneStep

/-! # A dynamic participant count

Barrier 1 in the norm uses the CTA width rounded up to a multiple
of 32. Only three register writes can affect that count. The check
below uses an arbitrary run of a thread, with no conditions on replies.
-/

namespace Lachesis.AllReduce.Count
open Front

private def used (r : Reg) : Bool := r == 1 || r == 14 || r == 52 || r == 53

private def value (r : Reg) := if r = 52 then 927 else 896

def holds (s : TState Reg) : Prop :=
  ∀ r, used r → ∀ v, s.regs r = some v → v = value r

private def computes : Guard Reg × Instr Reg → Bool
  | (none,.alu .mov 14 [.reg 1])
  | (none,.alu (.add 32) 52 [.reg 14,.imm 31])
  | (none,.alu (.and 32) 53 [.reg 52,.imm 4064]) => true
  | _ => false

def checks (dynamic : Bool) (p : Guard Reg × Instr Reg) : Bool :=
  (!dynamic || !(Instr.dsts p.2).any used || computes p) &&
    match p.2 with
    | .bar _ x f => (f matches .sync | .arrive) &&
      match x with
      | .imm _ => true
      | .reg r => dynamic && r == 53
      | _ => false
    | _ => true

variable {L : Type} {e : Env Reg L} {s z : TState Reg}

def Ready (dynamic : Bool) (e : Env Reg L) : Prop :=
  e.code.all (checks dynamic) ∧ (dynamic → holds e.start)

theorem initial (width : s.regs 1 = some 896) (empty : ∀ r, 14 ≤ r → s.regs r = none) :
    holds s := by
  intro r hr v hv
  simp only [used,Bool.or_eq_true,beq_iff_eq] at hr
  rcases hr with ((rfl|rfl)|rfl)|rfl
  · exact Option.some.inj (hv.symm.trans width)
  all_goals rw [empty _ (by decide)] at hv; contradiction


private theorem assigned {x a d o xs}
    (line : e.code[s.pc]? = some (none,.alu o d (.reg a :: xs)))
    (step : Valid e s x z) (before : holds s) (ha : used a)
    (known : o.unspec ((.reg a :: xs).map (s.num e)) = none)
    (formula : o.apply (value a :: xs.map (s.num e)) = value d) : holds z := by
  have avail : ∃ v, s.regs a = some v := by
    obtain ⟨_,_,act⟩ := valid_line line step
    simp only [Instr.step,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at act
    obtain ⟨_,⟨v,hv,_⟩,_⟩ := act
    exact ⟨v,hv⟩
  obtain ⟨v,hv⟩ := avail
  obtain ⟨_,_,rfl⟩ := valid_alu line step known
  have val : s.num e (.reg a) = value a := by
    simp [TState.num,TState.val,hv,before a ha _ hv]
  intro r hr w hw
  by_cases h : r = d
  · subst r
    simpa [TState.adv,TState.set,val,formula,eq_comm] using hw
  · exact before r hr w (by simpa [TState.adv,TState.set,h] using hw)

variable [DecidableEq L]

private theorem preserve (ok : e.code.all (checks true)) {x} (step : Valid e s x z)
    (before : holds s) : holds z := by
  obtain ⟨g,i,line,facts⟩ := Warp.stepFacts step
  have checked := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (List.mem_of_getElem? line))).1
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.not_eq_true'] at checked
  rcases checked with off|h
  · intro r hr v hv
    have ne : r ∉ i.dsts := fun mem => Bool.false_ne_true
      (off.symm.trans (List.any_eq_true.mpr ⟨r,mem,hr⟩))
    rw [facts.regs r ne] at hv
    exact before r hr v hv
  unfold computes at h
  split at h
  · rename_i eq; rw [eq] at line; exact assigned line step before rfl rfl rfl
  · rename_i eq; rw [eq] at line; exact assigned line step before rfl rfl rfl
  · rename_i eq; rw [eq] at line; exact assigned line step before rfl rfl (by
      change (AluOp.and 32).apply [927,4064] = 896; decide)
  · cases h

private theorem kept (ok : e.code.all (checks true)) {rs} (run : Run e s rs z)
    (start : holds s) : holds z := by
  induction rs generalizing s with
  | nil => cases run; exact start
  | cons _ _ ih =>
    obtain ⟨_,step,run⟩ := run
    exact ih run (preserve ok step start)

theorem uniform {Th Cta Clu : Type} {P : Prog Th Cta Clu L Reg}
    (checked : ∀ t u, Exist.Warp P t u → ∃ d, Ready d (P.env t) ∧ Ready d (P.env u)) :
    Exist.Counts P ∧ Exist.Syncs P := by
  constructor
  · intro t u j g b x f pair line s z ts us _ _ _ hs hz _ _ a a' ha ha'
    obtain ⟨d,tok,uok⟩ := checked _ _ pair
    have good := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp tok.1 _ (List.mem_of_getElem? line))).2
    have hx := (Bool.and_eq_true_iff.mp good).2
    cases x with
    | imm => exact congrArg (· % 2 ^ 32) ((Option.some.inj ha).symm.trans (Option.some.inj ha'))
    | disp | shared => cases hx
    | reg r =>
      obtain ⟨rfl,rfl⟩ := (Bool.and_eq_true_iff.mp hx).imp_right eq_of_beq
      rw [kept tok.1 hs (tok.2 rfl) 53 rfl _ ha,kept uok.1 hz (uok.2 rfl) 53 rfl _ ha']
  · intro t g b x f mem
    obtain ⟨d,tok,_⟩ := checked t t ⟨rfl,rfl⟩
    have good := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp tok.1 _ mem)).2
    have sync := (Bool.and_eq_true_iff.mp good).1
    cases f <;> first | exact .inl rfl | exact .inr rfl | cases sync

end Lachesis.AllReduce.Count
