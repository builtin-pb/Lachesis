import Kernels.FA4SplitContext.SoftLink
import Kernels.FA4SplitContext.CorrSoftPC
import Kernels.FA4SplitContext.CorrWarp
import Kernels.FA4SplitContext.FBarId

/-! # Users of the eight handoff barriers
Either the instruction has a different immediate ID or it lies in one
of two guarded regions of forward. Operand values in those regions
are left for the two scripts. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Tile Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {u : Told} {v : Pick} {id : BarId}

def OwnSlot (t : S.Thread) (id : BarId) (r : Record) : Prop :=
  r.unit = [] ∧ ∀ st ∈ r.own, ∀ y ∈ st, ∀ x,
    (some 1,Loc.bar x id) ∈ y.fp → t.2.1.val = x ∧
      ∃ v, r.own[2]?=some [.acc ⟨[(some 1,.bar x id)],Soft.Link.bar v⟩]

theorem OwnSlot.failed (h : OwnSlot t id r) : OwnSlot t id r.fail := by
  refine ⟨h.1,?_⟩
  intro st hs x hx
  rcases List.mem_append.mp hs with hs|hs
  · intro b hb
    obtain ⟨eq,v,hv⟩ := h.2 st hs x hx b hb
    refine ⟨eq,v,?_⟩
    rw [StepOut.fail,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1,hv]
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp hx
  simp [Ev.fp]

private theorem barrier_cta (H : History c S p f a) (ht : t.1.val=1) {b : Src Reg} {form : BarForm Reg}
    (kind : form = .sync ∨ form = .arrive)
    (h : Instr.step (S.prog.env t) s u v (.bar b (.imm 64) form) = some (r,z)) : OwnSlot t id r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨i,hi,k,hk,n,hn,h⟩ := h
  have wt : Lachesis.weight (S.prog.env t) = 1 := by
    unfold Lachesis.weight
    rw [(units H ht).1]
    split <;> rfl
  have eq : k = 64 := (Option.some.inj hk).symm
  subst k
  have cnt : n=64 := (Option.some.inj hn).symm
  subst n
  rcases kind with rfl|rfl <;>
    simp only [Option.pure_def,Option.bind_some,meetStep,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq] at h
  all_goals
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    split at h <;> split at h <;> cases h <;>
      simp [OwnSlot,StepOut.fail,syncEvs,meetEv,Ev.fp,History.meet,barEvs,History.bar,Soft.Link.bar,wt,ht] <;>
      grind

private def zone (pc : Nat) : Bool :=
  (Nat.ble 2165 pc && Nat.blt pc 3318) || (Nat.ble 3321 pc && Nat.blt pc 5307)

private def otherSlot (pc : Nat) (line : Guard Reg × Instr Reg) : Bool :=
  other line.2 || match line.2 with
  | .bar b n form =>
    (decide (form = .sync) || decide (form = .arrive)) &&
      ((zone pc && decide (n = .imm 64)) || match b with
       | .imm i => Nat.blt i 3
       | _ => false)
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
private theorem possible :
    (List.range 5309).all (fun pc => otherSlot pc (lineAt pc)) = true := by decide +kernel

private theorem relevant (H : History c S p f a) (ht : t.1.val = 1)
    (lo : 3 ≤ id.val) (reg : body s.pc)
    (hv : Valid (S.prog.env t) s r z) :
    FreeAt id r ∨ zone s.pc ∧ OwnSlot t id r := by
  obtain ⟨lt,code,_⟩ := decoded_step H ht (.inl hv)
  have small : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at reg
    omega
  have good := List.all_eq_true.mp possible s.pc (List.mem_range.mpr small)
  generalize lineAt s.pc = line at good code
  obtain ⟨g,op⟩ := line
  have v := hv
  unfold Valid at v
  rw [code] at v
  rcases post_of_step v with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
  · unfold otherSlot at good
    rcases Bool.or_eq_true_iff.mp good with away|bar
    · exact .inl (freeStep id H ht hv away h)
    split at bar
    · rename_i b n form heq
      cases heq
      obtain ⟨kind,either⟩ := Bool.and_eq_true_iff.mp bar
      simp only [Bool.or_eq_true,decide_eq_true_eq] at kind
      rcases Bool.or_eq_true_iff.mp either with region|imm
      · obtain ⟨reg,imm⟩ := Bool.and_eq_true_iff.mp region
        cases of_decide_eq_true imm
        exact .inr ⟨reg,barrier_cta H ht kind h⟩
      have bar : ∃ i, b = .imm i ∧ i < 3 := by
        cases b <;> simp_all only [Nat.blt_eq,Src.imm.injEq,exists_eq_left',Bool.false_eq_true]
      obtain ⟨i,rfl,small⟩ := bar
      exact .inl (otherBar id (x:=i) (b:=.imm i) (by omega) (by omega) rfl kind h)
    contradiction
  exact .inl (by simp [FreeAt])

theorem restriction (F : Frame H) (ht : t.1.val = 1)
    {d : H.E} {i k : Nat} {y : Ev Location}
    (lo : 3 ≤ id.val) (ev : H.X.ev d = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    FreeAt id r ∨ t.2.2.val < 384 ∧ OwnSlot t id r := by
  by_cases use : Seed.Quiet r
  · refine .inl ⟨?_,by simp [use.1]⟩
    intro st hst x hx κ b mem
    rcases use.2 st hst x hx _ mem with ⟨_,_,he⟩|⟨_,_,_,_,he⟩ <;> cases he
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr use
  have reg := (syncAlong ht (syncSeed pc kn) (by rw [pc]; rfl) run).2
  have who (h : zone s.pc) : t.2.2.val < 384 := by
    simp only [zone,Nat.ble_eq,Nat.blt_eq,Bool.and_eq_true,Bool.or_eq_true] at h
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact (atSoft ht run pc kn a b).trans (by decide)
    have := atCorrection ht run pc kn a b
    omega
  rcases next with hv | fails
  · exact (relevant H ht lo reg hv).imp_right (fun h => ⟨who h.1,h.2⟩)
  cases fails with
  | error => exact .inl (by simp [FreeAt,StepOut.fail,Ev.fp])
  | @unset _ _ _ _ full _ _ _ _ hv _ =>
    rcases relevant H ht (s:={s with regs:=full}) lo reg hv with ok|⟨region,ok⟩
    · exact .inl ok.failed
    exact .inr ⟨who region,ok.failed⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.restriction
