import Kernels.FA4SplitContext.CorrLowCheck
import Kernels.FA4SplitContext.CorrHandshake
import Kernels.FA4SplitContext.CorrSoftPC
import Kernels.FA4SplitContext.CorrWarp
import Kernels.FA4SplitContext.CorrFeedTerminal

/-! # The only thread arrivals for scores or probabilities
The three pairs of words at 96 through 136 exclude every arriving lane
outside the softmax and correction groups. The responsible script will
distinguish lower and upper halves. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Feed
open Front Flow Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {pc addr : Nat} {op : Instr Reg}

def zone (pc : Nat) :=
  (Nat.ble 2165 pc && Nat.blt pc 3318) || (Nat.ble 3321 pc && Nat.blt pc 5307)

def away (b : Nat) := Nat.blt b 1120 || Nat.ble 1168 b

noncomputable def check (pc : Nat) (op : Instr Reg) :=
  zone pc || match op with
  | .arrive _ (.sp .shared) _ d .. => Overlay.separated away pc d
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9500000 in
theorem tested : (List.range 5309).all (fun pc => check pc (lineAt pc).2) = true := by
  decide +kernel

def Silent (r : Record) : Prop :=
  ∀ x o n tx v, 96 ≤ o → o ≤ 136 →
    r.own[0]? ≠ some [.acc ⟨shared x o 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩]

theorem Silent.failed (h : Silent r) : Silent r.fail := by
  cases e : r.own with
  | nil => simp [Silent,StepOut.fail,e]
  | cons a l =>
    simp only [Silent,StepOut.fail,e,List.cons_append,List.getElem?_cons_zero] at h ⊢
    exact h

theorem Silent.clear (h : Only Low.keep r) : Silent r := by
  intro x o n tx v lo hi head
  have mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) o) ∈ shared x o 8 :=
    List.mem_map.mpr ⟨0,by simp,rfl⟩
  exact h.own _ (List.mem_of_getElem? head) _ (List.mem_cons_self ..) _ mem x o
    (by apply Bool.eq_false_iff.mpr; intro h; have := Nat.ble_eq.mp h; omega) rfl

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 2100000 in
theorem step (regs : Addresses s) (good : Low.classified s.pc op)
    (safe : check s.pc op)
    (next : Instr.step (S.prog.env t) s u v op = some (r,z)) : zone s.pc ∨ Silent r := by
  rcases Bool.or_eq_true_iff.mp safe with ok|ok
  · exact .inl ok
  right
  unfold Low.classified at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .clear (independent_step Low.keep H ht plain next)
  split at good
  · obtain ⟨_,val,_⟩ := Low.target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := next
    simp [Silent]
  · obtain ⟨_,val,_⟩ := Low.target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := next
    simp [Silent]
  · obtain ⟨b,val,valid⟩ := Low.target_valid H ht regs good
    obtain ⟨_,val',out⟩ := Overlay.separated_at H ht regs (test:=away) ok
    cases val.symm.trans val'
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨fp,hf,_,_,_,_,_,_,rfl,_⟩ := next
    have bound := valid
    simp only [Low.valid,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at bound
    have eq : b=1024+(b-1024) := by omega
    have form : fp=shared t.2.1.val (b-1024) 8 := by
      have raw := (Matrix.device H ht).wait (b-1024) (by omega) (by omega)
      rw [← eq] at raw
      exact Option.some.inj (hf.symm.trans raw)
    intro x o n tx v lo hi head
    simp only [List.getElem?_cons_zero,Option.some.injEq,List.cons.injEq,Ev.acc.injEq,
      Access.mk.injEq] at head
    have := shared_offset (form.symm.trans head.1.1)
    simp only [away,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at out
    omega
  · obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,val,_⟩ := Low.target_valid H ht regs valid
    simp only [Instr.step,val,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,rfl,_⟩ := next
    intro x o n tx v lo hi head
    rw [List.getElem?_cons_zero,Option.some.injEq] at head
    let a : Ev Location := .acc ⟨shared x o 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩
    have mem : a ∈ [a] := List.mem_cons_self
    unfold a at mem
    rw [← head] at mem
    obtain ⟨_,_,bad⟩ := List.mem_map.mp mem
    cases bad
  · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,rfl,_⟩ := next
    intro x o n tx v lo hi head
    let a : Ev Location := .acc ⟨shared x o 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩
    have mem : a ∈ [a] := List.mem_cons_self
    unfold a at mem
    rw [List.getElem?_cons_zero,Option.some.injEq] at head
    rw [← head] at mem
    obtain ⟨⟨_,_⟩,_,bad⟩ := List.mem_map.mp mem
    cases bad
  · obtain ⟨_,val,_⟩ := Low.above_valid H ht regs good
    simp only [Instr.step,val,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,_,rfl,_⟩ := next
    intro x o n tx v lo hi head
    let a : Ev Location := .acc ⟨shared x o 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩
    have mem : a ∈ [a] := List.mem_cons_self
    unfold a at mem
    rw [List.getElem?_cons_zero,Option.some.injEq] at head
    rw [← head] at mem
    obtain ⟨⟨_,_⟩,_,bad⟩ := List.mem_map.mp mem
    cases bad
  · obtain ⟨_,val,hi⟩ := Low.above_valid H ht regs good
    exact .clear (restrict_alloc H ht val (fun a h _ => Nat.ble_eq.mpr (by omega)) next)
  · have sides : (S.prog.env t).sides = some [.own] := by
      unfold Env.sides
      rw [(plain H ht).1]
    simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,_,rfl,_,_,_,_,_,_,rfl,_⟩ := next
    intro x o n tx v lo hi head
    rw [List.getElem?_cons_zero,Option.some.injEq] at head
    let a : Ev Location := .acc ⟨shared x o 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩
    have mem : a ∈ [a] := List.mem_cons_self
    unfold a at mem
    rw [← head] at mem
    obtain ⟨_,_,bad⟩ := List.mem_map.mp mem
    cases bad
  · obtain ⟨⟨_,own,_⟩,_⟩ := cpBulk_own next
    intro x o n tx v lo hi head
    rw [own,List.getElem?_cons_zero,Option.some.injEq] at head
    let a : Ev Location := .acc ⟨shared x o 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩
    have mem : a ∈ [a] := List.mem_cons_self
    unfold a at mem
    rw [← head] at mem
    obtain ⟨_,_,bad⟩ := List.mem_map.mp mem
    cases bad
  contradiction

theorem route : Criterion H t (fun pc r => zone pc ∨ Silent r) := by
  refine ⟨fun _ => .inr (by simp [Silent]),fun h => h.imp_right Silent.failed,?_⟩
  intro s z r u v op small regs _ hline h
  have good := List.all_eq_true.mp Low.all_sites _ (List.mem_range.mpr small)
  have checked := List.all_eq_true.mp tested _ (List.mem_range.mpr small)
  rw [← hline] at good checked
  exact step H ht regs good checked h

end Lachesis.FA4SplitContext.Corr.Fix.Feed
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Feed.route
