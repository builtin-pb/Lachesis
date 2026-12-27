import Kernels.AllReduce.Poll.Result
import Kernels.AllReduce.Address
import Proofs.Kit.Realizable.Front.LayoutLookup

/-! # Even a wrong polling address cannot read a barrier or meeting

Both the ordinary loads and scalar tests at relaxed system scope address global data. This fact is needed before the ordering of the first barrier establishes the turn. -/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {r : Record} {s z : TState Reg} {u : Told} {p : Pick}

private def allowed : Instr Reg → Bool
  | .ld .weak .. => true
  | .ld _ w .. | .spin _ w .. => w == .sp .global
  | .multimem _ _ _ (.st ..) => true
  | .st .. | .atom .. | .groupCommit .. | .cpAsync .. | .redAsync .. | .launchDependents
  | .alu .. | .approx .. | .unpack .. | .exit | .bra .. | .shfl .. | .bar .. | .asyncWait ..
  | .fence .. => true
  | _ => false

set_option maxRecDepth 100000 in
private theorem bodies : ∀ d ∈ [text.program,normText.program],
    d.body.all (fun p => allowed p.2) := by decide +kernel

private theorem line (H : History S C) {j : Nat} {g op} (h : (S.prog.env t).code[j]? = some (g,op)) :
    allowed op = true := by
  obtain ⟨κ,b,v⟩ := t
  have body := bodies _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1
  have ok : (S.prog.env ⟨κ,b,v⟩).code.all (fun p => allowed p.2) = true := by
    simp only [Launches.prog]
    split
    · exact body
    · simp only [startAfter,List.all_append,Bool.and_eq_true]
      exact ⟨body,rfl⟩
  exact List.all_eq_true.mp ok _ (List.mem_of_getElem? h)

private def ReadsData (env : Env Reg Location) (r : Record) : Prop :=
  ∀ st ∈ r.own, ∀ ls use v, Ev.acc ⟨ls,.read (.strong .relaxed .sys) use v⟩ ∈ st →
    ∀ o l, (o,l) ∈ ls → ∃ n k, env.locate (.sp .global) k n = some (o,l)

private theorem ReadsData.failed (h : ReadsData (S.prog.env t) r) : ReadsData (S.prog.env t) r.fail := by
  intro st hs ls use v he
  rcases List.mem_append.mp hs with hs|hs
  · exact h _ hs _ _ _ he
  · obtain rfl := List.mem_singleton.mp hs
    simp at he

private theorem data {o l n k} (h : (S.prog.env t).locate (.sp .global) k n = some (o,l)) :
    Realizable.Layout.Data (.sp .global) l := by
  rw [locate] at h
  obtain ⟨m,hm,eq⟩ := Option.map_eq_some_iff.mp h
  obtain rfl : m = l := (Prod.mk.inj eq).2
  exact Realizable.Layout.locate (ℓ:=S.launches[t.1].ℓ) (d:=S.launches[t.1].d)
    (c:=t.2.1) (t:=t.2.2) hm

private theorem load {sm : Strength Rd} {w k ds a}
    (h : Instr.step (S.prog.env t) s u p (.ld sm w k ds a) = some (r,z))
    (ok : allowed (.ld sm w k ds a)) : ReadsData (S.prog.env t) r := by
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,he,rfl,_⟩ := h
  intro st hs ls use v ev o l hl
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,hp,eq⟩ := List.mem_map.mp ev
  cases eq
  obtain rfl : w = .sp .global := by simpa [allowed] using ok
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at he
  obtain ⟨_,_,hs⟩ := he
  obtain ⟨_,_,hi⟩ := mapM_mem hs _ (List.fst_mem_of_mem_zipIdx hp)
  obtain ⟨_,_,ha⟩ := mapM_mem hi _ hl
  exact ⟨_,_,ha⟩

private theorem test {sm : Strength Rd} {k d a body q pos}
    (h : Instr.step (S.prog.env t) s u p (.spin sm (.sp .global) k d a body q pos) = some (r,z)) :
    ReadsData (S.prog.env t) r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,he,_,_,_,_,rfl,_⟩ := h
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at he
  obtain ⟨_,_,he⟩ := he
  intro st hs ls use v ev o l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> cases List.mem_singleton.mp ev
  all_goals
    obtain ⟨_,_,ha⟩ := mapM_mem he _ hl
    exact ⟨_,_,ha⟩

private theorem meeting {i x ord tail so ok}
    (h : meetStep (S.prog.env t) s i x ord u p tail so ok = some (r,z))
    (tail_ok : ReadsData (S.prog.env t) ⟨tail,[]⟩) : ReadsData (S.prog.env t) r := by
  obtain ⟨-,eq,-⟩ := meetStep_read h
  simp only at eq
  split_ifs at eq <;> subst r
  all_goals try apply ReadsData.failed
  all_goals cases ord <;> simp [ReadsData,meetEv,syncEvs] <;> exact tail_ok

set_option maxHeartbeats 1500000 in
private theorem from_line {i : Instr Reg} (ok : allowed i)
    (h : Instr.step (S.prog.env t) s u p i = some (r,z)) : ReadsData (S.prog.env t) r := by
  cases i <;> try cases ok
  case ld => exact load h ok
  case spin =>
    rename_i sm w k d a body q pos
    obtain rfl : w = .sp .global := by simpa [allowed] using ok
    exact test h
  case multimem =>
    rename_i op
    obtain ⟨-,⟨as,rfl,law⟩,-⟩ := multimem_read h
    cases op <;> cases ok
    intro st hs ls use v ev
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨_,ha,eq⟩ := List.mem_map.mp ev
    cases eq
    simpa [MultiOp.Does] using law _ ha
  case bar =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,step⟩ := h
    split at step <;> simp only [Option.bind_eq_some_iff] at step
    · obtain ⟨_,_,_,_,hm⟩ := step
      apply meeting hm; unfold barEvs; split <;> simp [ReadsData]
    · obtain ⟨_,_,hm⟩ := step
      apply meeting hm; unfold barEvs; split <;> simp [ReadsData]
  case cpAsync =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,he⟩ := h
    split at he <;> simp [Option.bind_eq_some_iff] at he <;> cases_type* Exists And <;>
      subst_vars <;> simp [ReadsData]
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,hm⟩ := h
    exact meeting hm (by simp [ReadsData])
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp [ReadsData]

private theorem from_valid (H : History S C) (hv : Valid (S.prog.env t) s r z) :
    ReadsData (S.prog.env t) r := by
  unfold Valid at hv
  split at hv
  next g op he =>
    rcases post_of_step hv with ⟨_,u,p,h⟩|⟨_,rfl,_⟩
    · exact from_line (line H he) h
    · simp [ReadsData]
  contradiction

private theorem from_next (H : History S C) (hn : Next (S.prog.env t) s r z) :
    ReadsData (S.prog.env t) r := by
  rcases hn with v|f
  · exact from_valid H v
  · cases f with
    | error => simp [StepOut.fail,ReadsData]
    | unset _ _ _ v _ => exact (from_valid H v).failed

theorem Prefix.quiet_locate (P : H.Prefix t) {i} (hi : i < P.cut) (q : Poll.Quiet (P.recd i))
    {st a o l} (hs : st ∈ (P.recd i).own) (ha : Ev.acc a ∈ st) (hl : (o,l) ∈ a.fp) :
    (∃ n k, (S.prog.env t).locate (.sp .global) k n = some (o,l)) := by
  have act := from_next H (P.next i (P.running i hi))
  rcases q.2 _ hs _ ha with h|⟨ls,use,v,eq⟩
  · cases h
  · cases eq
    exact act _ hs ls use v ha o l hl

theorem Prefix.quiet_data (P : H.Prefix t) {i} (hi : i < P.cut) (q : Poll.Quiet (P.recd i))
    {st a o l} (hs : st ∈ (P.recd i).own) (ha : Ev.acc a ∈ st) (hl : (o,l) ∈ a.fp) :
    Realizable.Layout.Data (.sp .global) l := by
  obtain ⟨_,_,h⟩ := P.quiet_locate hi q hs ha hl
  exact data h

end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.Prefix.quiet_data
