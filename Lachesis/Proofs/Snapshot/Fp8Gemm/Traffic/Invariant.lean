import Proofs.Snapshot.Fp8Gemm.Traffic.Checked
import Proofs.Snapshot.Fp8Gemm.Scheduler.Operands

/-!
# Shared-address variables on every issued prefix

In particular no `Met`, `Executes`, answer consistency, global bound
on visits or preceding non-failure is assumed.
-/

namespace Lachesis.Gemm.Traffic

open Front Project

variable {ℓ : KLaunch} {a b c u : Nat} {t : Fin ℓ.nthreads}
  {j : Nat} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start)

include h

theorem config : Slice.Layout (ℓ.env program u t) cap := by
  constructor
  · have := h.rank_lt u
    change ℓ.clusters.rank u * PTX.ctaSharedWindow < 2^56
    unfold PTX.ctaSharedWindow
    omega
  · change mapaOf (PTX.vol ℓ.cluster) = mapaOf 4
    rw [h.cluster]
    rfl

theorem atLaunch : Slice.Sat table (ℓ.env program u t) cap (ℓ.env program u t).start := by
  let ρ : Flow.Valuation := fun i => if i = 0 then ℓ.clusters.rank u else if i = 1 then t.val else 0
  have fixed : Slice.Fixed (ℓ.env program u t) cap ρ := by
    refine ⟨?_,rfl,rfl⟩
    intro i
    match i with
    | 0 => exact h.rank_lt _
    | 1 => exact Nat.lt_of_lt_of_eq t.isLt (Scheduler.threads h)
    | i+2 =>
      change 0 < period (i+1)
      unfold period
      split_ifs <;> decide
  refine ⟨ρ,fixed,?_,?_⟩
  · change Slice.Local table 0 ρ
    simp [Slice.Local,extra]
  intro d m
  have small : d < 2 := of_decide_eq_true (List.all_eq_true.mp live d m)
  interval_cases d
  · rw [thread]
    exact Scheduler.tid_initial h
  · rw [rank]
    rfl

set_option maxRecDepth 64000 in
omit h in
private theorem column : program.body[252]? = some (none,.alu .mov 193 [.reg 2]) ∧
    program.body[253]? = some (none,.alu (.and 32) 194 [.reg 193,.imm 1]) ∧
    Interval.check ⟨0,252,[2]⟩ program.body = true ∧ Interval.check ⟨253,253,[193]⟩ program.body = true ∧
    program.sregs[2]? = some (.ctaid .x) := by
  exact ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

/-- A cluster is two columns wide, so a CTA's grid column and its rank have one parity. -/
theorem parity (u : Nat) : (pos ℓ.grid u).1 % 2 = ℓ.clusters.rank u % 2 := by
  have shape : ℓ.clusters.shape = (2,2,1) := h.cluster
  unfold Clusters.rank Clusters.place linearIndex
  rw [shape]
  change _ = ((pos ℓ.grid u).1 % 2 + 2 * ((pos ℓ.grid u).2.1 % 2 + 2 * ((pos ℓ.grid u).2.2 % 1))) % 2
  omega

include start in
omit h in
private theorem bit (le : j ≤ rs.length) (pc : (x.st j).pc = 253) :
    [Src.reg 193,.imm 1].mapM ((x.st j).val (ℓ.env program u t)) = some [(pos ℓ.grid u).1,1] := by
  obtain ⟨copy,_,early,held,named⟩ := column
  have grid : (x.st j).regs 193 = some (pos ℓ.grid u).1 := by
    refine x.calculate (xs := [(pos ℓ.grid u).1]) start rfl le held copy (by omega) pc.le fun i _ at_ => ?_
    have := Interval.initial x early start rfl (by omega : i ≤ rs.length) at_.le
    have init : (ℓ.env program u t).initial 2 = some (pos ℓ.grid u).1 := by
      change (program.sregs[2]?).map _ = _
      rw [named]
      rfl
    simp [TState.val,this,init]
  simp [TState.val,grid]

private theorem bit_value : (AluOp.and 32).apply [(pos ℓ.grid u).1,1] = ℓ.clusters.rank u % 2 := by
  have := h.rank_lt u
  change ((pos ℓ.grid u).1 &&& 1) % 2^32 = _
  rw [Nat.and_one_is_mod,parity h u]
  omega

set_option maxRecDepth 64000 in
omit h in
private theorem bit_kept : Interval.check ⟨254,643,[194]⟩ program.body = true := by by_reduction

include start in
/-- Through the loader's code register 194 tells the follower of a pair from its leader. -/
theorem follower (le : j ≤ rs.length) (lo : 253 < (x.st j).pc) (hi : (x.st j).pc ≤ 643) :
    (x.st j).regs 194 = some (ℓ.clusters.rank u % 2) :=
  bit_value h (u := u) ▸ x.calculate start rfl le bit_kept column.2.1 lo hi fun _ lt pc => bit x start (by omega) pc

include start in
theorem follows (live : j < rs.length) {ρ : Flow.Valuation}
    (fix : Slice.Fixed (ℓ.env program u t) cap ρ) : supplied.Holds (x.st j) (x.st (j+1)) ρ := by
  intro d s mem
  simp only [supplied,List.mem_singleton,Prod.mk.injEq] at mem
  obtain ⟨pc,rfl,rfl⟩ := mem
  have line : program.body[(x.st j).pc]? = some (none,.alu (.and 32) 194 [.reg 193,.imm 1]) := by rw [pc]; exact column.2.1
  have next := (x.step (List.getElem?_eq_getElem live)).alu line (x.unfaulted start live.le line rfl) (on := true) rfl
    (bit x start live.le pc) rfl rfl
  have rank : ρ 0 = ℓ.clusters.rank u := by
    have w : ρ 0 * PTX.ctaSharedWindow = ℓ.clusters.rank u * PTX.ctaSharedWindow := fix.localBase
    unfold PTX.ctaSharedWindow at w
    omega
  rw [next]
  refine ⟨rfl,?_⟩
  change some ((AluOp.and 32).apply [(pos ℓ.grid u).1,1]) = some ((AluOp.and 32).apply [ρ 0,1])
  rw [rank,bit_value h]
  have := h.rank_lt u
  change _ = some ((ℓ.clusters.rank u &&& 1) % 2^32)
  rw [Nat.and_one_is_mod]
  congr 1
  omega

include start in
theorem atState (le : j ≤ rs.length) : Slice.Sat table (ℓ.env program u t) cap (x.st j) :=
  Slice.Table.invariant x start (config h) (atLaunch h) checked le fun _ lt _ _ fix => follows h x start lt fix

end Lachesis.Gemm.Traffic
