import Proofs.Snapshot.Fp8Gemm.Iterations.LoadCode
import Proofs.Snapshot.Fp8Gemm.Iterations.Counter

/-! # The loader state as a function of the cumulative number of transfers -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat}
  {l : Fin 32}
  {x : Actor} {n : Nat}

set_option maxHeartbeats 250000
set_option maxRecDepth 5000

namespace Load

def delta (ℓ : KLaunch) :=
  let prior := AluOp.apply (.add 32) [K ℓ, 2 ^ 32 - 1]
  let choose := AluOp.apply (.setp .lt 32 false) [prior, 2 ^ 32 - 255]
  AluOp.apply (.add 32) [limit ℓ, AluOp.apply .selp [2 ^ 32 - 1, 0, choose]]

def left (ℓ : KLaunch) := AluOp.apply (.neg 32) [delta ℓ]
def spare (ℓ : KLaunch) := AluOp.apply (.sub 32) [quotient (K ℓ), limit ℓ]
def stop (ℓ : KLaunch) := AluOp.apply (.add 32) [spare ℓ, limit ℓ]
def short (ℓ : KLaunch) := AluOp.apply (.setp .le 32 true) [quotient (K ℓ), limit ℓ]

def state (ℓ : KLaunch) (n : Nat) : Values :=
  [(314,some (quotient (K ℓ))), (315,some (limit ℓ)),
   (316,some (AluOp.apply (.add 32) [K ℓ,254])), (331,some (limit ℓ)),
   (332,some (spare ℓ)), (333,some (left ℓ)), (340,some (sent n)), (341,some (n%8))]

def mid (ℓ : KLaunch) (n l : Nat) := state ℓ n ++ [(367,some l)]

def front (ℓ : KLaunch) (n m : Nat) : Values :=
  mid ℓ (n+m) (if m = 0 then 0 else limit ℓ) ++
  [(370,some ((left ℓ+m)%2^32)), (371,some ((n+m)%8))]

def tail (ℓ : KLaunch) (n m : Nat) : Values :=
  mid ℓ (n+m) ((limit ℓ+m)%2^32) ++
  [(407,some (stop ℓ)), (409,some ((n+m)%8))]

theorem result_init (h : Host ℓ program a b c) :
    init.apply [(13,some (K ℓ))] = state ℓ 0 := by
  have head : AluOp.apply (.add 32) [delta ℓ,1] = limit ℓ := h.trip_branches.2.1
  rw [init_formula]
  unfold state
  conv_rhs => arg 2; arg 2; arg 2; arg 1; rw [← head]
  rfl

theorem result_start (h : Host ℓ program a b c) (n : Nat) :
    start.apply (state ℓ n) = (359,some 0) :: mid ℓ n 0 := by
  unfold state at *
  rw [start_formula]
  conv_rhs => arg 1; rw [← h.trip_branches.1]
  rfl

theorem neg_bound (x : Nat) : AluOp.apply (.neg 32) [x] < 4294967296 := by
  change (-(x : Int) % 4294967296).toNat < 4294967296
  omega

theorem result_arm (ℓ : KLaunch) (n : Nat) :
    arm.apply (mid ℓ n 0) = front ℓ n 0 := by
  conv_lhs =>
    simp only [mid,state,List.cons_append,List.nil_append]
    rw [arm_formula]
  have size : left ℓ < 2^32 := neg_bound _
  conv_rhs =>
    unfold front
    arg 2; arg 1; arg 2
    rw [Nat.add_zero,Nat.mod_eq_of_lt size]
  rfl

theorem result_warm (h : Host ℓ program a b c) (n m : Nat) (lt : m < limit ℓ) :
    warm.apply (front ℓ n m) =
      (405,some (if m+1 < limit ℓ then 1 else 0)) :: front ℓ n (m+1) := by
  conv_lhs =>
    simp only [front,mid,state,List.cons_append,List.nil_append]
    rw [warm_formula]
  have turns : Counted (left ℓ) 1 (limit ℓ) := h.trip_branches.2.2.1
  obtain ⟨next,test⟩ := turns m lt
  obtain ⟨idx,bit⟩ := Rotation.advance (d:=8) (by decide) (by decide) true (n+m)
  conv_rhs =>
    unfold front mid state sent
    rw [← Nat.add_assoc n m 1,← idx,← bit,← Nat.add_assoc (left ℓ) m 1,← next,← test]
  rfl

theorem result_choose (ℓ : KLaunch) (n : Nat) :
    choose.apply (front ℓ n (limit ℓ)) =
      (406,some (short ℓ)) :: mid ℓ (n + limit ℓ) (if limit ℓ = 0 then 0 else limit ℓ) := by
  conv_lhs =>
    simp only [front,mid,state,List.cons_append,List.nil_append]
    rw [choose_formula]
  rfl

theorem result_reload (h : Host ℓ program a b c) (n : Nat) :
    reload.apply (mid ℓ n (limit ℓ)) = tail ℓ n 0 := by
  conv_lhs =>
    simp only [mid,state,List.cons_append,List.nil_append]
    rw [reload_formula]
  have small : limit ℓ < 2^32 := (bounds h).2.1.trans_lt (by decide)
  simp only [tail,Nat.add_zero,Nat.mod_eq_of_lt small]
  rfl

theorem result_more (h : Host ℓ program a b c) (n m : Nat) (lt : m < extra ℓ) :
    more.apply (tail ℓ n m) =
      (442,some (if m+1 < extra ℓ then 1 else 0)) :: tail ℓ n (m+1) := by
  conv_lhs =>
    simp only [tail,mid,state,List.cons_append,List.nil_append]
    rw [more_formula]
  obtain ⟨_,head,_,test,restart,_⟩ := h.trip_branches
  rw [head] at restart
  have turns : Counted (limit ℓ) (stop ℓ) (extra ℓ) := restart (test.mpr (by exact (Nat.zero_le m).trans_lt lt))
  obtain ⟨next,cmp⟩ := turns m lt
  obtain ⟨idx,bit⟩ := Rotation.advance (d:=8) (by decide) (by decide) true (n+m)
  conv_rhs =>
    unfold tail mid state sent
    rw [← Nat.add_assoc n m 1,← idx,← bit,← Nat.add_assoc (limit ℓ) m 1,← next,← cmp]
  rfl

end Load

end Lachesis.Gemm.Iterations
