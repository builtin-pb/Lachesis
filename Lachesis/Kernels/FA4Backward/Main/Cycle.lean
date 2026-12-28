import Kernels.FA4Backward.Main.Turns

/-! # The issuer loop

There is one fewer turn than there are query tiles. Each turn uses
thirty warp rendezvous even for lanes that issue no paired operations.
The zero-turn case goes directly to the last dK and dQ. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Lachesis.Flow Chunks Main.Bundle

variable {S : Launches} {D : Setup S} {t : S.Thread} {i n m k : Nat}
  {f : List Act} {done : List Record → Prop} {log : List Record}

set_option maxRecDepth 24576
set_option maxHeartbeats 1800000

def turn (D : Setup S) (t : S.Thread) (i : Nat) :=
  a1114 D t i ++ a1208 D t i ++ a1398 D t i

def turns (D : Setup S) (t : S.Thread) (i k : Nat) :=
  (List.range' i k).flatMap (turn D t)

theorem loop (h : Active D t) (e : block t%2 = 0) (len : i+k+1 = more D t)
    (cont : ∀ l, (script t done).Walk t (round 2) n 1333 (m+30*(k+1))
      (phase D t (more D t)) f l) :
    (script t done).Walk t (round 2) (n+439*(k+1)) 1002 m (cursor D t i)
      (turns D t i (k+1) ++ f) log := by
  induction k using Nat.strong_induction_on generalizing i m log with
  | ind k ih =>
    rw [show n+439*(k+1) = n+439*k+439 by omega]
    have adv : turns D t i (k+1) = turn D t i ++ turns D t (i+1) k := by
      simp only [turns,List.range'_succ,List.flatMap_cons]
    rw [adv,turn]
    simp only [List.append_assoc]
    refine s1114 (n:=n+439*k+335) h e ?_
    intro _
    refine s1208 (n:=n+439*k+48) h e ?_
    intro _
    refine s1398 (n:=n+439*k+6) h e ?_
    intro l
    have ub := (amount h).2
    have inc : AluOp.apply (.add 32) [i,1] = i+1 := Nat.mod_eq_of_lt (by omega)
    refine Go.alu h.text rfl rfl rfl rfl rfl inc ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd (i+1)) ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd (i+1)) ?_
    have cmp : AluOp.apply (.setp .ne 32 false) [i+1,more D t] = ind (k ≠ 0) := by
      rw [a_ne,Nat.mod_eq_of_lt (by omega : i+1 < 2^32),
        Nat.mod_eq_of_lt (by omega : more D t < 2^32)]
      unfold ind
      split <;> split <;> omega
    refine Go.alu h.text rfl rfl rfl rfl rfl cmp ?_
    have one : AluOp.apply .mov [1] = acc (i+1) := by simp [acc,ind]
    refine Go.alu h.text rfl rfl rfl rfl rfl one ?_
    cases k with
    | zero =>
      refine Go.past h.text rfl rfl (w:=ind (0 ≠ 0)) rfl rfl ?_
      refine Go.sel (b':=phase D t (i+1)) (by trivial) ?_
      have last : phase D t (more D t) = phase D t (i+1) := congrArg (phase D t) len.symm
      rw [last] at cont
      exact cont l
    | succ r =>
      refine Go.taken h.text rfl rfl (w:=ind (r+1 ≠ 0)) rfl (by simp [ind]) ?_
      refine Go.sel (b':=cursor D t (i+1)) (by trivial) ?_
      apply ih r (by omega) (by omega)
      rw [show m+8+20+2+30*(r+1) = m+30*(r+1+1) by omega]
      exact cont

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.loop
