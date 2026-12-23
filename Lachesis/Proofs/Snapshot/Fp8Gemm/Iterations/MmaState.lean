import Proofs.Snapshot.Fp8Gemm.Iterations.MmaCode
import Proofs.Snapshot.Fp8Gemm.Iterations.Counter

/-! # The two independent rings and the wrapping multiply counter -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow

namespace Mma

variable {ℓ : KLaunch} {a b c : Nat}

/-- An accumulator is acquired once per assignment. Its input ring,
on the other hand, rotates once per inner iteration. -/
def state (ℓ : KLaunch) (i n : Nat) : Values :=
  [(13,some (K ℓ)),(24,some 0),(698,some (count ℓ)),(699,some 0),(704,some (count ℓ)),
   (713,some (Rotation.lap 4 true i)),(714,some (n%8)),(715,some (i%4)),
   (718,some (ready n)),(719,some (n%2^32))]

def header (ℓ : KLaunch) (i : Nat) := state ℓ i (i * count ℓ)
def stop (ℓ : KLaunch) (i : Nat) := AluOp.apply (.add 32) [count ℓ,i*count ℓ]

def iter (ℓ : KLaunch) (i m : Nat) :=
  state ℓ i (i * count ℓ + m) ++
  [(749,some (stop ℓ i)),(751,some (count ℓ-m)),(752,some ((i * count ℓ + m)%8)),
   (753,some (if m < count ℓ then 0 else 1))]

set_option maxRecDepth 4000

theorem result_init (h : Host ℓ program a b c) :
    init.apply [(13,some (K ℓ)),(24,some 0)] = header ℓ 0 := by
  rw [init_formula,header,Nat.zero_mul]
  have cmp : AluOp.apply (.setp .lt 32 true) [K ℓ,1] = 0 := h.trip_branches.2.2.2.2.2.1
  rw [cmp]
  unfold state
  conv_rhs => arg 2; arg 2; arg 1; rw [← full_count h]
  rfl

theorem result_pair (ℓ : KLaunch) (i : Nat) :
    pair.apply (header ℓ i) = (720,some 0)::header ℓ i := by
  unfold header state
  rw [pair_formula]
  rfl

theorem result_test (h : Host ℓ program a b c) (i : Nat) :
    test.apply (header ℓ i) = (740,some 0)::header ℓ i := by
  have cmp : AluOp.apply (.setp .lt 32 true) [K ℓ,1] = 0 := h.trip_branches.2.2.2.2.2.1
  unfold header state
  rw [test_formula,cmp]

theorem result_arm (h : Host ℓ program a b c) (i : Nat) :
    arm.apply (header ℓ i) = iter ℓ i 0 := by
  have wrap : AluOp.apply (.add 32) [count ℓ,(i*count ℓ)%2^32] = stop ℓ i := by
    unfold stop
    exact Nat.add_mod_mod _ _ _
  unfold header state
  rw [arm_formula,wrap]
  simp only [iter,Nat.add_zero,Nat.sub_zero,ite_eq_left (positive h)]
  rfl

theorem down {n m : Nat} (cap : n ≤ 8767034) (lt : m < n) :
    AluOp.apply (.add 32) [n-m,4294967295] = n-(m+1) ∧
    AluOp.apply (.setp .eq 32 false) [n-m,1] = if m+1 < n then 0 else 1 := by
  simp [AluOp.apply,Cmp.on,Cmp.test]
  split_ifs <;> omega

theorem result_tick (h : Host ℓ program a b c) (i m : Nat) (lt : m < count ℓ) :
    tick.apply (iter ℓ i m) = (842,some (if m+1 < count ℓ then 1 else 0))::iter ℓ i (m+1) := by
  have turns : Counted (i * count ℓ) (stop ℓ i) (count ℓ) := h.trip_branches.2.2.2.2.2.2 _
  obtain ⟨next,test⟩ := turns m lt
  obtain ⟨pred,one⟩ := down (bounds h).2.2.2 lt
  obtain ⟨idx,bit⟩ := Rotation.advance (d:=8) (by decide) (by decide) false (i * count ℓ + m)
  conv_lhs =>
    simp only [iter,state,List.cons_append,List.nil_append]
    rw [tick_formula,pred,one]
  conv_rhs =>
    unfold iter state ready
    rw [← Nat.add_assoc,← idx,← bit,← next,← test]
  rfl

theorem result_commit (ℓ : KLaunch) (i : Nat) :
    commit.apply (iter ℓ i (count ℓ)) = header ℓ (i+1) := by
  have eq : stop ℓ i = (i*count ℓ + count ℓ)%2^32 := by
    rw [stop,AluOp.apply,Nat.add_comm]
  obtain ⟨idx,bit⟩ := Rotation.advance (d:=4) (by decide) (by decide) true i
  conv_lhs =>
    simp only [iter,state,List.cons_append,List.nil_append]
    rw [commit_formula,eq]
  conv_rhs =>
    unfold header state
    rw [Nat.succ_mul,← idx,← bit]
  rfl

end Mma

end Lachesis.Gemm.Iterations
