import Kernels.FA4SplitContext.CopyClassSite

/-! # The ring barrier classifier holds even on a failed instruction -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Bank
open Front Flow Tile
open Corr.Fix
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record} {u : Told} {v : Pick}
  {op : Instr Reg} {d : Src Reg} {addr : Nat}
  (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem post (val : s.val (S.prog.env t) d = some addr) (valid : Low.valid false addr)
    (region : Matrix.Gate.region s.pc=3) (sep : other addr)
    (step : Instr.step (S.prog.env t) s u v (.commit d none) = some (r,z)) : Site s.pc r := by
  simp only [Low.valid,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at valid
  have eq : addr=1024+(addr-1024) := by omega
  have mem := (Matrix.device H ht).commit (addr-1024) (by omega) (by omega)
  rw [← eq] at mem
  have act : Instr.step (S.prog.env t) s u v (.commit d none) =
      some (⟨[[.issue .commit]],[[.signal (shared t.2.1.val (addr-1024) 8)
        (.mb 1 0) (u.unit 0 0)]]⟩,s.adv) := by
    simp [Instr.step,val,mem,Env.dests]
  rw [act] at step
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj step)
  refine ⟨by simp,?_⟩
  intro x o n tx raw lo hi hit
  right
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at hit
  have same := shared_offset (congrArg Access.fp hit)
  simp only [other,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at sep
  refine ⟨region,by omega,?_,?_,by rw [hit]⟩ <;>
    simp [Access.signal] at hit <;> tauto

set_option maxHeartbeats 2600000 in
theorem step (regs : Addresses s) (good : Low.classified s.pc op)
    (safe : check s.pc op)
    (next : Instr.step (S.prog.env t) s u v op = some (r,z)) : Site s.pc r := by
  unfold Low.classified at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .high (independent_step Low.keep H ht plain next)
  split at good
  · obtain ⟨_,val,_⟩ := Low.target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := next
    simp [Site]
  · obtain ⟨_,val,_⟩ := Low.target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := next
    simp [Site]
  · obtain ⟨addr,val,out⟩ := Low.target_valid H ht regs good
    obtain ⟨_,v',sep⟩ := Overlay.separated_at H ht regs (test:=possible s.pc) safe
    cases val.symm.trans v'
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨fp,hf,n,hn,b,hb,m,hm,rfl,_⟩ := next
    refine ⟨?_,by simp⟩
    intro x o n tx raw lo hi hit
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at hit
    simp only [Low.valid,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at out
    have mem := (Matrix.device H ht).wait (addr-1024) (by omega) (by omega)
    rw [show 1024+(addr-1024)=addr by omega] at mem
    have fp_eq := congrArg Access.fp (Ev.acc.inj hit)
    exact loader_only lo hi sep (shared_offset ((Option.some.inj (mem.symm.trans hf)).trans fp_eq.symm))
  · obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨region,sep⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨_,val,out⟩ := Low.target_valid H ht regs valid
    obtain ⟨_,val',test⟩ := Overlay.separated_at H ht regs (test:=other) sep
    cases val.symm.trans val'
    exact post H ht val out (Nat.beq_eq.mp region) test next
  · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,rfl,_⟩ := next
    simp [Site]
  · obtain ⟨_,val,_⟩ := Low.above_valid H ht regs good
    simp only [Instr.step,val,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,rfl,_⟩ := next
    simp [Site]
  · obtain ⟨_,val,lo⟩ := Low.above_valid H ht regs good
    exact .high (restrict_alloc H ht val (fun a h _ => Nat.ble_eq.mpr (by omega)) next)
  · have sides : (S.prog.env t).sides = some [.own] := by
      unfold Env.sides
      rw [(plain H ht).1]
    simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,rfl,_,_,_,_,us,hu,rfl,_⟩ := next
    refine ⟨by simp,?_⟩
    intro x o n tx raw lo hi hit
    obtain ⟨bs,hb,he⟩ := List.mem_flatten.mp hit
    obtain ⟨_,_,eq⟩ := mapM_mem hu bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨_,_,_,_,_,_,rfl⟩ := eq
    rcases List.mem_append.mp he with he|he
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp he
      cases congrArg Access.op bad
    split at he
    · contradiction
    cases congrArg Access.op (List.mem_singleton.mp he)
  · obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,val,out⟩ := Low.target_valid H ht regs valid
    obtain ⟨_,val',test⟩ := Overlay.separated_at H ht regs (test:=possible s.pc) safe
    cases val.symm.trans val'
    exact bulk H ht out val test next
  contradiction

theorem test : Criterion H t Site := by
  refine ⟨fun _ => by simp [Site],fun h => h.fail,?_⟩
  intro s z r u v op small regs _ hline h
  have good := List.all_eq_true.mp Low.all_sites _ (List.mem_range.mpr small)
  have safe := List.all_eq_true.mp checked _ (List.mem_range.mpr small)
  rw [← hline] at good safe
  exact step H ht regs good safe h

end Lachesis.FA4SplitContext.Tile.Loader.Bank
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Bank.test
