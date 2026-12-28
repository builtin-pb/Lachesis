import Kernels.FA4SplitContext.MatrixRoomShape

/-! # Actual allocator operations, before knowing the base and column count -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Room
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {u : Told} {v : Pick} {x i j k m n d pc : Nat}
  {r : Record} {op : Instr Reg}
variable {dst cols : Src Reg} (H : History c S p f a) (ht : t.1.val = 1)
include H ht

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem reserve (site : s.pc = 1362)
    (step : Instr.step (S.prog.env t) s u v (.alloc dst cols) = some (r,z)) :
    Kind t t.2.1.val s.pc r := by
  have D := device H ht
  have side : (S.prog.env t).side = 0 := by unfold Env.side; rw [D.single]; rfl
  have sides : (S.prog.env t).sides = some [.own] := by unfold Env.sides; rw [D.single]
  simp only [Instr.step,allocator H ht,side,D.single,sides,tcStep,Option.bind_eq_bind,Option.bind_some,
    show ((0 : Nat) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,Option.toList_none,
    List.map_nil,List.nil_append,List.append_nil] at step
  obtain ⟨n,_,st⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨k,_,st⟩ := Option.bind_eq_some_iff.mp st
  obtain ⟨a,_,st⟩ := Option.bind_eq_some_iff.mp st
  obtain ⟨ls,_,st⟩ := Option.bind_eq_some_iff.mp st
  split at st
  · rename_i lead
    obtain ⟨rs,h,mid⟩ := Option.bind_eq_some_iff.mp st
    refine Kind.check (op:=.alloc dst cols) rfl (.inl site) mid (.inl ⟨lead,?_⟩)
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [show (if v.num 1 = 0 then [] else [] : List (List (Ev Location))) = [] by split <;> rfl]
    rintro (_|l) j b w hit
    · cases j with
      | zero =>
        have eq : Ev.acc ⟨[word t.2.1.val],.rmw .weak (.alloc (v.num 0) k)
            (some (.wait (.room k))) (u.own 2)⟩ = ask t.2.1.val b w := Option.some.inj hit
        refine ⟨site,rfl,rfl,?_⟩
        rw [← eq]
        exact ⟨_,rfl⟩
      | succ => simp at hit
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    have inner := List.mem_of_getElem? hj
    simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ] at hs
    have used := List.mem_of_getElem? hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl|rfl|rfl|rfl <;> simp [ask] at inner
  refine Kind.check (op:=.alloc dst cols) rfl (.inl site) st (.inr ?_)
  simp [History.meet,word]

set_option maxHeartbeats 1000000 in
theorem free (site : s.pc = 2162)
    (step : Instr.step (S.prog.env t) s u v (.dealloc dst cols) = some (r,z)) :
    Kind t t.2.1.val s.pc r := by
  have D := device H ht
  have side : (S.prog.env t).side = 0 := by unfold Env.side; rw [D.single]; rfl
  simp only [Instr.step,allocator H ht,side,tcStep,Env.peerWait,D.single,Option.isSome_none,
    Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,List.append_nil] at step
  obtain ⟨a,_,st⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨n,_,st⟩ := Option.bind_eq_some_iff.mp st
  obtain ⟨k,_,st⟩ := Option.bind_eq_some_iff.mp st
  split at st
  · rename_i lead
    obtain ⟨rs,h,mid⟩ := Option.bind_eq_some_iff.mp st
    refine Kind.check (op:=.dealloc dst cols) rfl (.inr (.inr site)) mid (.inl ⟨lead,?_⟩)
    obtain ⟨cs,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro i j d w hit
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
    have inner := List.mem_of_getElem? hj
    simp [ask] at inner
  exact Kind.check (op:=.dealloc dst cols) rfl (.inr (.inr site)) st (.inr (by simp))

theorem release (site : s.pc = 2159)
    (step : Instr.step (S.prog.env t) s u v .relinquish = some (r,z)) :
    Kind t t.2.1.val s.pc r := by
  have D := device H ht
  simp only [Instr.step,allocator H ht,tcStep,Env.peerWait,D.single,Option.isSome_none,
    Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,List.append_nil] at step
  cases h : (S.prog.env t).leads
  · rw [if_neg (by simp [h])] at step
    exact Kind.check (op:=.relinquish) rfl (.inr (.inl site)) step (.inr (by simp))
  rw [if_pos h] at step
  refine Kind.check (op:=.relinquish) rfl (.inr (.inl site)) step (.inl ⟨h,?_⟩)
  intro i j d w hit
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
  cases List.mem_singleton.mp (List.mem_of_getElem? hj)

end Lachesis.FA4SplitContext.Tile.Matrix.Room
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.reserve
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.free
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.release
