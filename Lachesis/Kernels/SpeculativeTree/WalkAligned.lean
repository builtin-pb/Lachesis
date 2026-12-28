import Kernels.SpeculativeTree.LooseTogether
import Kernels.MoeDispatch.Boundary

/-! # Observed walk events are before the first disputed reply -/
namespace Lachesis.SpeculativeTree
open Front Exec
export Dispatch (Checks oneRead)

namespace History
variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
  {t : S.Thread}

private def basic : Instr Reg → Bool
  | .alu .. | .ld .. | .st .. | .bra .. | .exit | .launchDependents | .asyncWait .. => true
  | _ => false

private theorem basic_body : walkText.program.body.all (basic ·.2) = true := by decide +kernel

include H in
private theorem plain_line (ht : t.1.val%3 = 0) {i : Nat} {g op}
    (hl : (S.prog.env t).code[i]? = some (g,op)) : basic op = true := by
  have hm := List.mem_of_getElem? hl
  have pr := H.walk_program ht
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog] at hm
  split at hm
  · rw [pr] at hm
    exact List.all_eq_true.mp basic_body _ hm
  simp only [startAfter,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with h|⟨_,rfl⟩|⟨_,rfl⟩
  · rw [pr] at h
    exact List.all_eq_true.mp basic_body _ h
  all_goals rfl

include H in
private theorem plain_step (ht : t.1.val%3 = 0) {s r v}
    (hv : Valid (S.prog.env t) s r v) (l o ins) :
    Ev.meet l o ins ∉ r.own.flatten := by
  unfold Valid at hv
  cases hc : (S.prog.env t).code[s.pc]? with
  | none => rw [hc] at hv; contradiction
  | some p =>
    obtain ⟨g,i⟩ := p
    rw [hc] at hv
    have hi := H.plain_line ht hc
    rcases post_of_step hv with ⟨_,u,c,e⟩ | ⟨_,rfl,_⟩
    · cases i <;> simp only [basic,Bool.false_eq_true] at hi
      case alu =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at e
        obtain ⟨_,_,_,_,he⟩ := e
        cases he
        simp
      case ld =>
        rw [Instr.step] at e
        obtain ⟨_,_,_,_,_,rfl,_⟩ := loadStep_cases e
        simp
      case st =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at e
        obtain ⟨_,_,_,_,_,_,he⟩ := e
        cases he
        simp
      all_goals cases e <;> simp
    simp

include H in
theorem no_refusal (ht : t.1.val%3 = 0) {i : Nat} (l o ins) :
    (H.runs t)[i]? ≠ some (refused l o ins) := by
  intro h
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,hn,_⟩ := issues_at hz h
  rcases hn with hv|hf
  · exact H.plain_step ht hv l o ins (by simp [refused])
  generalize he : refused l o ins = r at hf
  cases hf with
  | error => simp [StepOut.fail,refused] at he
  | unset _ _ _ hv _ =>
    have val : Ev.meet l o ins ∈ (refused l o ins).own.flatten := by simp [refused]
    rw [he] at val
    exact H.plain_step ht hv l o ins (by simpa [StepOut.fail] using val)

end History
namespace History.Prefix
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {H : History S programs n calls} {t : S.Thread}
    {allow : Record → Prop} (P : H.Prefix t allow)

def Agrees : Prop :=
  ∀ l v, (H.runs t)[P.cut]? = some (oneRead l v) →
    ∀ e, H.X.ev e = .own t (t,P.cut) 0 (.acc ⟨l,.read .weak .ret v⟩) → allow (oneRead l v)

theorem agrees_none (P : H.Prefix t (fun _ => True)) : P.Agrees := fun _ _ _ _ _ => trivial

open Dispatch.History.Prefix (refused_or_read)

theorem walk_aligned (ht : t.1.val%3 = 0) (hc : Checks allow) (hs : P.Agrees) : P.Aligned := by
  have safe (lt : P.cut < (H.runs t).length)
      (first : ∀ v, ownAt H.runs t P.cut 0 0 = some v → ∃ a, H.X.ev a = .own t (t,P.cut) 0 v) :
      False := by
    have here := List.getElem?_eq_getElem lt
    have bad := P.short _ here
    rcases refused_or_read hc bad with ⟨l,x,ins,eq⟩ | ⟨l,v,eq⟩
    · have hr := here.trans (congrArg some eq)
      exact H.no_refusal ht l x ins hr
    · have hr := here.trans (congrArg some eq)
      obtain ⟨a,he⟩ := first (.acc ⟨l,.read .weak .ret v⟩) (by rw [ownAt,hr]; rfl)
      rw [eq] at bad
      refine bad ⟨?_,by simp [oneRead,refused],hs l v hr a he⟩
      intro idx p o n w hp _ h
      simp only [oneRead,argumentRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
        Access.mk.injEq,Op.read.injEq,and_true,true_and] at h
      obtain ⟨rfl,rfl⟩ := h
      exact H.param_load hp he
  constructor
  · intro present
    exact P.le.eq_or_lt.resolve_right fun lt => safe lt (fun _ h => present h)
  intro e i k x he
  obtain ⟨m,j,key,hm⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj key).2
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hm
  by_contra! le
  have lt := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  apply safe lt
  intro v hv
  by_cases before : P.cut < i ∨ P.cut = i ∧ 0 < k
  · exact H.earlier he before hv
  obtain rfl : i = P.cut := by omega
  obtain rfl : k = 0 := by omega
  have hv' : x = v := by
    rcases refused_or_read hc (P.short _ hr) with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
      cases j <;> simp [ownAt,hr,refused,oneRead] at hv hx <;> exact hx.symm.trans hv
  exact ⟨e,hv' ▸ he⟩

end History.Prefix

end Lachesis.SpeculativeTree
