import Kernels.FA4SplitContext.MatrixOrigins

/-! # A lane issue names cells of its own CTA -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

variable {sh : TcShape} {pk : Bool} {o h : Nat} {ds : List Reg} {xs : List (Src Reg)}

private theorem local_step {e : State} {a : Nat}
    (step : meetStep (S.prog.env t) s op a false u v [] (some e) (ArgOk a u.ins) =
      some (r,z)) : Absent r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
  cases good : MeetOk s u.ins && ArgOk a u.ins <;>
    constructor <;> simp [syncEvs,meetEv,StepOut.fail,Away,History.meet]

private theorem local_issue {e : State} {a : Nat} {b : AsyncOp}
    {us : List (Access Location Nat .unit)}
    (step : tcIssue (S.prog.env t) s op a u v b us e = some (r,z)) :
    (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Away l) ∧
    r.unit = [us] ∧ r.own[0]? = some [.issue b] := by
  obtain ⟨⟨r',s'⟩,hr,h⟩ := Option.bind_eq_some_iff.mp step
  cases h
  refine ⟨?_,rfl,rfl⟩
  intro st hs a ha
  rcases List.mem_cons.mp hs with rfl|hs
  · simp at ha
  exact (local_step hr).own _ hs _ ha

theorem load (hot : Hot s.pc) (step : Instr.step (S.prog.env t) s u v
    (.tcLd sh pk ds d o h) = some (r,z)) : Origin t.2.1.val s.pc r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨b,_,ls,hls,h⟩ := step
  obtain ⟨own,unit,issue⟩ := local_issue h
  constructor
  · intro st hs a ha c i j mem
    exact (own _ hs _ ha _ mem c i j rfl).elim
  intro us hu a ha c i j mem
  rw [unit,List.mem_singleton] at hu
  subst us
  obtain ⟨⟨l,k⟩,hl,rfl⟩ := List.mem_map.mp ha
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨(fun no => by contradiction),?_⟩
  intro w _
  obtain ⟨q,_,qeq⟩ := mapM_mem hls _ (List.fst_mem_of_mem_zipIdx hl)
  split at qeq
  · obtain ⟨eq,lr,lc⟩ := located qeq
    exact ⟨eq,lr,lc,hot,issue⟩
  contradiction

theorem store (step : Instr.step (S.prog.env t) s u v
    (.tcSt sh pk d o h xs) = some (r,z)) : Origin t.2.1.val s.pc r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,_,_,_,_,h⟩ := step
  obtain ⟨own,unit,issue⟩ := local_issue h
  constructor
  · intro st hs a ha c i j mem
    exact (own _ hs _ ha _ mem c i j rfl).elim
  intro us hu a ha c i j mem
  rw [unit,List.mem_singleton] at hu
  subst us
  obtain ⟨⟨l,k⟩,hl,rfl⟩ := List.mem_map.mp ha
  exact ⟨fun _ => ⟨_,rfl⟩,by intro v bad; cases bad⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.load
