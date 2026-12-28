import Kernels.FA4SplitContext.MatrixKeep
import Kernels.FA4SplitContext.MatrixHandle
import Kernels.FA4SplitContext.MatrixRoutes

/-! # Permitted writes to the grant word -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}


structure Covered (x : Nat) (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.writes →
    (∀ l ∈ a.fp, Outside keep l) ∨
      (∃ v, a = ⟨shared x 312 4,.write .weak v⟩ ∧ v%2^32 = 0)
  unit : ∀ us ∈ r.unit, ∀ a ∈ us, a.op.writes → ∀ l ∈ a.fp, Outside keep l

theorem Covered.fail (ok : Covered x r) : Covered x r.fail := by
  refine ⟨?_,ok.unit⟩
  intro st hst a ha
  rcases List.mem_append.mp hst with hst|hst
  · exact ok.own st hst a ha
  obtain rfl := List.mem_singleton.mp hst
  simp at ha

theorem Covered.nil : Covered x ⟨[],[]⟩ := by constructor <;> simp

theorem Covered.out (ok : Only keep r) : Covered x r :=
  ⟨fun st hs a ha _ => .inl (ok.own st hs a ha),fun us hu a ha _ => ok.unit us hu a ha⟩

theorem Covered.single {a : Access Location Empty .thread}
    (ok : ∀ l ∈ a.fp, Outside keep l) : Covered x ⟨[[.acc a]],[]⟩ := by
  refine ⟨?_,by simp⟩
  intro st hs b hb _
  obtain rfl := List.mem_singleton.mp hs
  cases List.mem_singleton.mp hb
  exact .inl ok

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem alloc (regs : Addresses s) (columns : Live.Known width 0 s)
    (site : s.pc = 1362)
    (step : Instr.step (S.prog.env t) s u v (.alloc (.disp 37 32 312) (.reg 1169)) =
      some (r,z)) : Covered t.2.1.val r := by
  have dest := fixed_at H ht regs (d:=.disp 37 32 312) (addr:=1336) (by rw [site]; rfl)
  have dim : s.val (S.prog.env t) (.reg 1169) = some 512 :=
    columns.knows.opd (Tile.text H ht) (by rw [site]; rfl)
  have mem := array H ht (off:=312) (k:=4) (n:=4) rfl rfl (by decide) (by decide)
  rw [allocate_step (device H ht) (allocator H ht) mem dest dim] at step
  obtain ⟨rest,valid,h⟩ := Option.bind_eq_some_iff.mp step
  simp only [meetStep,Instr.mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from Prepare.allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  rw [← h.1]
  cases good : MeetOk s u.ins && ArgOk (Nat.pair 512 1336) u.ins
  · constructor <;> simp [StepOut.fail,meetEv]
  unfold grant at valid
  cases lead : (S.prog.env t).leads
  · rw [if_neg (by simp [lead])] at valid
    cases valid
    constructor <;> simp [lead,syncEvs,meetEv,Op.writes,Outside,History.meet]
  rw [if_pos lead] at valid
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp valid
  obtain ⟨cs,span,events⟩ := Option.bind_eq_some_iff.mp go
  have zero := full_span span
  cases events
  have tile : ∀ l ∈ cs, Outside keep l := by
    intro l hl
    obtain ⟨_,_,loc⟩ := mapM_mem span _ hl
    exact tensor_outside loc
  refine ⟨?_,by simp⟩
  intro st hs a ha wr
  simp only [good,lead,syncEvs,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false,↓reduceIte,Option.isSome_some] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [meetEv] at ha <;> subst a
  · left; simp [Outside,History.meet]
  · contradiction
  · left; simp [Outside]
  · exact .inl tile
  · exact .inr ⟨_,rfl,zero⟩
  · left; simp [Outside,History.meet]
  contradiction

end Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.WordGuard.alloc
