import Kernels.FA4SplitContext.MatrixOrigins
import Kernels.FA4SplitContext.MatrixLayout
import Kernels.FA4SplitContext.MatrixAgree

/-! # Allocator records with arbitrary register inputs -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

open Prepare

private theorem check {stages : List (List (Ev Location))}
    (mask : op.mask = some (.imm full))
    (step : meetStep (S.prog.env t) s op addr false u v stages (some s)
      (ArgOk addr u.ins) = some (r,z))
    (reg : ∀ st ∈ stages, ∀ a, Ev.acc a ∈ st → ∀ c i j,
      (some 1,Loc.cell c i j) ∈ a.fp →
      CellList a.fp ∧ (Reserve a.op ∨ (Drop a.op ∧ t.2.1.val = c ∧ s.pc = 2162))) :
    Origin t.2.1.val s.pc r := by
  simp only [meetStep,mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from Prepare.allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  rw [← step.1]
  cases good : MeetOk s u.ins && ArgOk addr u.ins
  · constructor <;> simp [StepOut.fail,meetEv]
  refine ⟨?_,by simp⟩
  intro st hs b hb c i j mem
  simp only [List.mem_append,↓reduceIte,Option.isSome_some] at hs
  rcases hs with hs|hs
  · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> simp [meetEv] at hb <;> subst b <;> simp [History.meet] at mem
  exact reg _ hs _ hb _ _ _ mem

variable (H : History c S p f a) (ht : t.1.val = 1)
  {cols : Src Reg}

include H ht

omit H in
private theorem span {ls : List Location} {height : Nat}
    (here : (S.prog.env t).span addr height n = some ls) : CellList ls := by
  intro l hl
  obtain ⟨_,_,loc⟩ := mapM_mem here _ hl
  rw [History.locate] at loc
  obtain ⟨l,h,rfl⟩ := Option.map_eq_some_iff.mp loc
  simp only [KLaunch.locate,Vars.locateIn] at h
  split at h <;> cases h
  rw [ht]
  exact ⟨_,_,_,rfl⟩

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
theorem reserve (step : Instr.step (S.prog.env t) s u v (.alloc d cols) = some (r,z)) :
    Origin t.2.1.val s.pc r := by
  have D := device H ht
  have side : (S.prog.env t).side = 0 := by unfold Env.side; rw [D.single]; rfl
  have sides : (S.prog.env t).sides = some [.own] := by unfold Env.sides; rw [D.single]
  simp only [Instr.step,allocator H ht,side,D.single,sides,tcStep,Option.bind_eq_bind,Option.bind_some,
    show ((0 : Nat) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,Option.toList_none,
    List.map_nil,List.nil_append,List.append_nil] at step
  obtain ⟨n,_,st⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨k,_,st⟩ := Option.bind_eq_some_iff.mp st
  obtain ⟨a,_,st⟩ := Option.bind_eq_some_iff.mp st
  obtain ⟨ls,hls,st⟩ := Option.bind_eq_some_iff.mp st
  split at st
  · obtain ⟨rs,h,mid⟩ := Option.bind_eq_some_iff.mp st
    refine check (op:=.alloc d cols) rfl mid ?_
    intro q hq b hb c i j mem
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs,hcs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [show (if v.num 1 = 0 then [] else [] : List (List (Ev Location))) = [] by split <;> rfl] at hq
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp at hb <;> subst b
    · simp at mem
    · refine ⟨?_,.inl ⟨_,_,_,rfl⟩⟩
      intro l hl
      obtain ⟨ys,hys,hy⟩ := List.mem_flatten.mp hl
      obtain ⟨side,hs,go⟩ := mapM_mem hcs _ hys
      obtain rfl := List.mem_singleton.mp hs
      obtain ⟨_,read,mapped⟩ := Option.bind_eq_some_iff.mp go
      cases Option.some.inj ((mapM_some_self _).symm.trans mapped)
      exact span ht read l hy
    · obtain ⟨_,_,loc⟩ := Option.bind_eq_some_iff.mp hls
      obtain ⟨_,_,here⟩ := mapM_mem loc _ mem
      obtain ⟨_,_,eq⟩ := window H ht (.inl rfl) here
      cases eq
    · simp [History.meet] at mem
    · simp [History.meet] at mem
  refine check (op:=.alloc d cols) rfl st ?_
  intro q hq b hb c i j mem
  simp at hq
  subst q
  simp at hb
  subst b
  simp [History.meet] at mem

set_option maxHeartbeats 1100000 in
theorem free (site : s.pc = 2162)
    (step : Instr.step (S.prog.env t) s u v (.dealloc d cols) = some (r,z)) :
    Origin t.2.1.val s.pc r := by
  have D := device H ht
  have side : (S.prog.env t).side = 0 := by unfold Env.side; rw [D.single]; rfl
  simp only [Instr.step,allocator H ht,side,tcStep,Env.peerWait,D.single,Option.isSome_none,
    Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,List.append_nil] at step
  obtain ⟨a,_,st⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨n,_,st⟩ := Option.bind_eq_some_iff.mp st
  obtain ⟨k,_,st⟩ := Option.bind_eq_some_iff.mp st
  split at st
  · obtain ⟨rs,h,mid⟩ := Option.bind_eq_some_iff.mp st
    refine check (op:=.dealloc d cols) rfl mid ?_
    intro q hq b hb c i j mem
    obtain ⟨cs,hcs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain rfl := List.mem_singleton.mp hq
    simp only [List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at hb
    rcases hb with rfl|rfl
    · simp at mem
    obtain ⟨_,_,loc⟩ := mapM_mem hcs _ mem
    exact ⟨span ht hcs,.inr ⟨⟨_,_,_,_,rfl⟩,(located loc).1,site⟩⟩
  exact check (op:=.dealloc d cols) rfl st (by simp)

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.reserve
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.free
