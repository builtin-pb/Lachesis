import Kernels.FA4SplitContext.CopyClassCheck
import Kernels.FA4SplitContext.InputUnitRoute
import Kernels.FA4SplitContext.MatrixLifetimeFlow
import Kernels.FA4SplitContext.MatrixAgree

/-! # Nonwriting shared accesses outside the loader
Only the matrix instruction can issue such an access. Record the
whole first stage so an appended failure leaves the result unchanged. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Async
open Front Flow
open Dispatch (Location Record)
open Corr.Fix.Overlay.Query (loader)
open Corr.Fix.Output (atByte)
open Matrix.Tensor.Seat (covered flow)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record} {u : Told} {v : Pick}
  {i : Instr Reg} {n x j pc : Nat} {wr : Bool}

def Shared (n pc : Nat) (r : Record) :=
  loader pc ∨ ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes=false →
    ∀ x j, atByte x j ∈ b.fp → x=n ∧ Matrix.Gate.region pc=3 ∧
    ∃ d dims ws st, r.own[0]?=some st ∧ ∀ y ∈ st, y=.issue (.mma d dims ws)

private theorem Shared.fail (h : Shared n pc r) : Shared n pc r.fail := by
  rcases h with h|h
  · exact .inl h
  right
  intro us hu b hb wr x j hit
  obtain ⟨eq,reg,d,dims,ws,st,get,all⟩ := h us hu b hb wr x j hit
  exact ⟨eq,reg,d,dims,ws,st,by rw [StepOut.fail,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1,get],all⟩

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

private theorem owner (pl : Warp.Placed (localOnly (S.prog.env t)) i wr (atByte x j)) :
    x=t.2.1.val := by
  rcases pl with ⟨_,_,_,loc,_⟩|⟨_,bar⟩|⟨idx,round⟩|alloc|wg
  · simp only [localOnly] at loc
    split at loc
    · exact (tensor_outside (keep:=fun _ => false) loc x j rfl rfl).elim
    · obtain ⟨_,_,eq⟩ := window H ht (.inl rfl) loc
      simp [atByte] at eq
      exact eq.1
    · obtain ⟨_,_,eq⟩ := window H ht (.inr rfl) loc
      simp [atByte] at eq
      exact eq.1
    contradiction
  · simp [localOnly,History.bar,atByte] at bar
  · change atByte x j = (S.prog.env t).round idx at round
    rw [Launches.env_own,Launches.late] at round
    split at round <;> exact nomatch (Prod.mk.inj round).2
  · simp [localOnly,Matrix.allocator H ht,atByte] at alloc
  change (S.prog.env t).wg = _ at wg
  rw [Launches.env_own,Launches.late] at wg
  split at wg <;> exact nomatch (Prod.mk.inj (Option.some.inj wg)).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem matrix {k d o a' b id m en}
    (where_ : Matrix.Gate.region s.pc=3)
    (step : Instr.step (S.prog.env t) s u v (.mma .f16 k d o a' b id m none en) =
      some (r,z)) : Shared t.2.1.val s.pc r := by
  right
  intro us hu q hq _ x j hit
  obtain ⟨hp,hm⟩ := plain H ht
  have pos := step
  rw [← mma_eq hp] at pos
  have place := (Warp.instr_fp (env:=localOnly (S.prog.env t)) hp pos hm).1 us hu q hq _ hit
  refine ⟨owner H ht place,where_,?_⟩
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨a,_,_,_,_,_,_,_,_,units,rfl,_⟩ := step
  refine ⟨a.d,(a.m,a.n),a.kind == .wsF16,_,rfl,?_⟩
  intro y hy
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
  exact eq.symm

set_option maxHeartbeats 2300000 in
private theorem share (good : Low.classified s.pc i)
    (exam : Corr.Fix.Overlay.Query.examine s.pc i)
    (cover : covered s.pc i) (regs : Addresses s)
    (step : Instr.step (S.prog.env t) s u v i = some (r,z)) : Shared t.2.1.val s.pc r := by
  unfold Corr.Fix.Overlay.Query.examine at exam
  rcases Bool.or_eq_true_iff.mp exam with yes|rest
  · exact .inl yes
  unfold Low.classified at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · right
    intro us hu b hb _ x j hit
    have sep := (Tile.independent_step (fun _ => false) H ht plain step).unit us hu b hb _ hit
    exact (sep x j rfl rfl).elim
  split at good <;> try contradiction
  all_goals
    try
      have nil : r.unit=[] := by
        simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
        cases_type* Exists And
        subst_vars
        rfl
      right
      simp [nil]
  · obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,ha,_⟩ := Low.target_valid H ht regs valid
    simp only [Instr.step,ha,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,us,hu,rfl,_⟩ := step
    right
    intro bs hbs b hb wr
    obtain ⟨d,hd,read⟩ := mapM_mem hu _ hbs
    obtain rfl := List.mem_singleton.mp hd
    simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨fp,hf,rfl⟩ := read
    obtain rfl := List.mem_singleton.mp hb
    cases wr
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := step
    right
    simp [tcStep_unit q]
  simp only [covered,Bool.and_eq_true,Nat.beq_eq] at cover
  exact matrix H ht cover.2 step

theorem shared_test : Criterion H t (Shared t.2.1.val) := by
  refine ⟨fun _ => .inr (by simp),fun h => h.fail,?_⟩
  intro s z r u v op small regs _ hline step
  have toward := List.all_eq_true.mp Corr.Fix.Overlay.Query.tested _
    (List.mem_range.mpr small)
  have good := List.all_eq_true.mp Low.all_sites _ (List.mem_range.mpr small)
  have cover := (flow small).1
  rw [←hline] at toward good cover
  exact share H ht good toward cover regs step

end Lachesis.FA4SplitContext.Tile.Input.Async
#print axioms Lachesis.FA4SplitContext.Tile.Input.Async.shared_test
