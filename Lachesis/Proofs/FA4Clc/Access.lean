import Proofs.FA4Clc.Control
import Proofs.FA4Clc.Events

/-!
# Covering the memory events of the decoded program

Select the record by its event name. Follow the executed instruction
to the proof of its access, including the signal emitted alongside a
tensor copy. An instruction whose predicate is false has no such event.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {f : Profile ℓ runs} {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {name : E → Name (Thread ℓ) Loc} {g : Schedule Cut LocalWord Nat}
  {e : E} {l : Loc} {t : Thread ℓ} {n : Nat} {r : StepOut Loc}
  {s s' : State} {mask : Guard Nat} {i : Instr Nat}

private def scalarOrFill : Instr Nat → Bool
  | .ld .weak (.sp .param) .. | .ld .weak (.sp .shared) .. | .st .weak (.sp .shared) ..
  | .alloc .. | .dealloc .. | .cpBulk (.sp .shared) (.sp .global) _ _ (.tile [_]) (some _) none false => true
  | _ => false

private theorem covered : (decodeKernelText text).toOption.map (fun d => d.body.all fun (_,i) =>
    !Account.direct i || (Out.sources i).isSome || Matrix.Table.issued i || scalarOrFill i) = some true := by
  native_decide

private theorem thread_only (scalar : i matches .ld .. | .st ..)
    (step : Took ((ℓ.prog d).env t) s i r s') : r.unit = [] := by
  cases i <;> try exact (Bool.false_ne_true scalar).elim
  all_goals
    obtain ⟨_,step⟩ := step
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    cases_type* And Exists
    subst_vars
    rfl

variable (H : Transfers G f tape win v) (hd : decodeKernelText text = .ok d)

include H hd

private theorem AtStep.scalar (h : AtStep G name e t n r) (atN : (runs t)[n]? = some r)
    (hit : G.In e l) (noUnits : r.unit = [])
    (site : ((tape t).st n).pc ∈ Stats.sites ∨ (Output.vectors.lookup ((tape t).st n).pc).isSome) :
    Use G name f tape win v e l := by
  cases h with
  | unit _ _ slot _ _ => simp [noUnits] at slot
  | own ev _ slot =>
    rcases site with stat|vector
    · exact Use.stats ((H.stats t.1).touch_own hd ev atN slot rfl stat) hit
    exact Use.output ((H.output t.1).write rfl vector ev) hit

variable (hc : Contract ℓ d) (checked : Checked d g) (hr : (ℓ.prog d).Runs runs)
  (he : (ℓ.prog d).Executes runs G) (inj : Function.Injective name)
  (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
  (A : Account g G name tape (fun t => (runs t).length))

include hc checked hr he inj hn A

private theorem AtStep.inward {dst src mb : Src Nat} {cs : List (Src Nat)}
    (h : AtStep G name e t n r) (atN : (runs t)[n]? = some r) (hl : Payload ℓ d l) (hit : G.In e l)
    (line : d.body[((tape t).st n).pc]? =
      some (mask,.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false))
    (on_ : mask.eval ((ℓ.prog d).env t) ((tape t).st n) = some true) :
    Use G name f tape win v e l := by
  have fills := (H.stats t.1).input
  cases h with
  | @own k j a _ _ slot =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := fills.record hd hc checked hr rfl atN line on_
    cases k <;> cases j <;> simp at slot
  | unit ev _ slot tag eq =>
    rcases fills.copy hd hc checked hr hn ev atN slot tag eq rfl line on_ with fill|read|update
    · exact Use.input fill hit
    · exact Use.heap (.inl read) hit
    exact (hl.ordinary (A.update checked he inj hn update hit)).elim

theorem Transfers.classify (hl : Payload ℓ d l) (ni : ¬G.IsInit e) (hm : G.IsMemOp e)
    (hit : G.In e l) : Use G name f tape win v e l := by
  obtain ⟨t,n,r,atN,event⟩ := at_step hn ni hm
  have use := event.hit hit
  have step := (tape t).step atN
  obtain ⟨_,guard,op,line,_⟩ := Warp.stepFacts step
  have list := List.all_eq_true.mp (FA4.of_decode covered hd) _ (List.mem_of_getElem? line)
  simp only [Bool.or_eq_true] at list
  by_cases other : Account.direct op = false
  · exact ((A.controlStep checked hd hr atN line other use).elim hl.ordinary hl.localData).elim
  unfold Valid at step
  rw [line] at step
  rcases post_of_step step with ⟨on_,action⟩|⟨_,rfl,_⟩
  swap
  · exact (use (by simp [Misses])).elim
  rcases list with ((bad|port)|matrix)|direct
  · exact (other (by simpa using bad)).elim
  · obtain ⟨p,visit,sent⟩ := Out.issued hd hc checked H.stores atN line on_ port
    exact event.outward H hn atN hit visit sent
  · exact event.matrix H hn atN hl hit line on_ action matrix
  have block := block_of hd hc.admits
  have avoid : groupStorage l ∨ (∃ c row col, l = .cell c row col) → False := by
    rintro (w|⟨c,row,col,eq⟩)
    · exact hl.localData w
    exact hl.cell c row col eq
  unfold scalarOrFill at direct
  split at direct
  · exact (hl.argument (Scalar.parameter action use)).elim
  · rcases Scalar.load (tape := tape) hd checked block hc.cluster hr atN line on_ action use with ctrl|group|stat
    · exact (hl.ordinary ctrl).elim
    · exact (hl.localData group).elim
    exact event.scalar H hd atN hit (thread_only rfl action) (.inl stat)
  · exact event.scalar H hd atN hit (thread_only rfl action) (Scalar.store hd line)
  · exact (avoid (Scalar.alloc (tape := tape) hd checked block hc.cluster hr atN line on_ action use)).elim
  · exact (avoid (Scalar.free (single_of hd).2 action use)).elim
  · exact event.inward H hd hc checked hr he inj hn A atN hl hit line on_
  exact (Bool.false_ne_true direct).elim

#print axioms Transfers.classify
end Lachesis.FA4Clc.Proof
