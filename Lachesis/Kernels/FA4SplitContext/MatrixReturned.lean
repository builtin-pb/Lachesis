import Kernels.FA4SplitContext.MatrixMatched
import Kernels.FA4SplitContext.CorrNeed
import Kernels.FA4SplitContext.CorrTensorLane

/-! # A load leaves words for the following store

The rescale path uses the returned registers before waiting. The
values may be arbitrary here, including those left by a refusal. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

def Assigned (ds : List Reg) (z : State) : Prop := ∀ d ∈ ds, ∃ n, z.regs d = some n

private theorem wrote {ps : List (Nat × Nat)} (s : State) {d : Nat}
    (h : d ∈ ps.map Prod.fst ∨ ∃ n, s.regs d = some n) :
    ∃ v, (ps.foldl (fun t p => t.set p.1 p.2) s).regs d = some v := by
  induction ps generalizing s with
  | nil => exact h.resolve_left (by simp)
  | cons p ps ih =>
    apply ih
    simp only [List.map_cons,List.mem_cons] at h
    rcases h with (rfl|rest)|old
    · exact .inr ⟨p.2,by simp [TState.set]⟩
    · exact .inl rest
    right
    simp only [TState.set]
    split <;> first | exact old | exact ⟨_,rfl⟩

private theorem indexed (s : State) (v : Nat → Nat) :
    Assigned ds (ds.zipIdx.foldl (fun t p => t.set p.1 (v p.2)) s).adv := by
  intro d hd
  simpa [List.foldl_map,TState.adv] using
    (wrote (ps:=ds.zipIdx.map (fun p => (p.1,v p.2))) s (d:=d)
      (.inl (by simpa [List.map_map,Function.comp_def] using hd)))

theorem unpack_set {w : Nat} {e : Env Reg Location} {x : Nat}
    (code : e.code[s.pc]? = some (none,.unpack w ds src))
    (operand : s.val e src = some x) (step : Next e s r z) :
    Assigned ds z := by
  have ok : Can e s (.unpack w ds src) := by
    refine ⟨.all,.all,?_⟩
    simp only [Instr.step,operand,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    exact ⟨_,_,rfl⟩
  obtain ⟨u,y,h⟩ := took code rfl (real step (ok.valid code rfl))
  simp only [Instr.step,operand,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  rw [← h.2]
  exact indexed _ (fun i => Lachesis.bits x (i*w) w)

theorem mailbox_set {e : Env Reg Location} {x : Nat}
    (code : e.code[s.pc]? = some (none,.ld .weak (.sp .shared) 4 ds (.disp 37 32 2384)))
    (operand : s.regs 37 = some x) (step : Next e s r z) :
    Assigned ds z := by
  rcases step with h|h
  · obtain ⟨u,y,h⟩ := took code rfl h
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,rfl⟩ := h
    exact indexed _ (fun i => (u.own i).loaded 4 (y.num i))
  cases h with
  | error _ line _ =>
    cases Option.some.inj (line.symm.trans code)
    intro d hd
    simp [TState.past,Instr.dsts,hd]
  | @unset _ _ _ _ full _ line stuck fill v _ =>
    obtain ⟨u,y,h⟩ := took (s:={s with regs:=full}) code rfl v
    have same : ({s with regs:=full} : State).val e (.disp 37 32 2384) =
        some (ofInt 32 ((x : Int)+2384)) := by simp [TState.val,fill _ _ operand]
    have here : s.val e (.disp 37 32 2384) =
        some (ofInt 32 ((x : Int)+2384)) := by simp [TState.val,operand]
    simp only [Instr.step,loadStep,same,Option.bind_eq_bind,Option.bind_some] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ls,valid,_⟩ := h
    have ok : Can e s (.ld .weak (.sp .shared) 4 ds (.disp 37 32 2384)) := by
      refine ⟨u,y,?_⟩
      simp only [Instr.step,loadStep,here,Option.bind_eq_bind,Option.bind_some,valid,Option.pure_def]
      exact ⟨_,_,rfl⟩
    obtain ⟨_,_,hs⟩ := ok.valid code rfl
    exact (stuck _ _ hs).elim

theorem load_set {e : Env Reg Location}
    (code : e.code[s.pc]? = some (none,.tcLd .s32x32b false ds src 0 0))
    (step : Valid e s r z) : Assigned ds z := by
  obtain ⟨u,y,h⟩ := took code rfl step
  obtain ⟨_,_,ls,cells,issue⟩ := tcLdStep_cases h
  have len : ls.length = ds.length := by simpa using Front.tcCells_length cells
  rcases tcIssue_cases issue with ⟨_,_,after⟩|⟨_,_,after⟩
  · intro d hd
    rw [after]
    apply wrote
    left
    rw [tcPack,List.map_fst_zip (by simp [len])]
    exact hd
  rw [after]
  intro d hd
  simp [TState.past,Instr.dsts,hd]

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.load_set

