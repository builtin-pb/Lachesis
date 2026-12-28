import Kernels.FA4Backward.Main.LoadRoutes

/-! # Role 13, the tensor loader

`work` is the number of active query tiles. The path from 569 through
710 runs `work-1` times. Even a single active tile therefore includes
both the initial issues and the transpose in the drain. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

def actions (D : Setup S) (t : S.Thread) (i k : Nat) :=
  (List.range' i k).flatMap (step D t)

theorem loop (h : Active D t) (len : i+(k+1)+1 = work D t)
    (cont : ∀ l, (script t done).Walk t (round 2) n 711 (m+(k+1)*(13))
      (r828 D t (i+(k+1))) f l) :
    (script t done).Walk t (round 2) (n+142*(k+1)) 569 m (frame D t i i (i+1))
      (actions D t i (k+1) ++ f) log := by
  induction k using Nat.strong_induction_on generalizing i m log with
  | ind k ih =>
    have hi : i+1 < work D t := by omega
    have adv : actions D t i (k+1) = step D t i ++ actions D t (i+1) k := by
      simp only [actions,List.range'_succ,List.flatMap_cons]
    rw [show n+142*(k+1) = n+142*k+1+141 by omega,adv,List.append_assoc]
    refine Span.run (n:=n+142*k+1) (iteration h hi) ?_
    intro l
    cases k with
    | zero =>
      refine Go.past h.text rfl rfl (w:=ind (i+2 ≠ work D t)) rfl (ind_zero (by omega)) ?_
      simp only [Nat.zero_add,Nat.one_mul] at cont
      exact Go.sel (by trivial) (cont l)
    | succ r =>
      refine Go.taken h.text rfl rfl (w:=ind (i+2 ≠ work D t)) rfl
        (by rw [ind_one (show i+2 ≠ work D t by omega)]; decide) ?_
      refine Go.sel (b':=frame D t (i+1) (i+1) (i+2)) (by trivial) ?_
      refine ih r (by omega) (by omega) ?_
      intro l'
      rw [show i+1+(r+1) = i+(r+1+1) by omega,
        show m+(13)+(r+1)*(13) =
          m+(r+1+1)*(13) by omega]
      exact cont l'

def program (D : Setup S) (t : S.Thread) :=
  start D t ++ (actions D t 0 (work D t-1) ++ drain D t (work D t-1))

theorem walk (h : Active D t)
    (cont : ∀ m l, (script t done).Walk t (round 2) n 1610 m (Init.ready D t) f l) :
    (script t done).Walk t (round 2) (n+46+142*(work D t-1)+28+347) 194 m
      (Init.ready D t) (program D t ++ f) log := by
  have finish (v : Nat) (l : List Record) : (script t done).Walk t (round 2) (n+46)
      711 v (r828 D t (work D t-1)) (drain D t (work D t-1) ++ f) l := by
    refine Span.run (n:=n+1) (last h (work D t-1)) ?_
    intro l'
    exact Go.jump h.text rfl rfl (cont _ l')
  rw [program,List.append_assoc,List.append_assoc]
  refine Span.run (n:=n+46+142*(work D t-1)+28) (initial h) ?_
  intro l
  have pos := h.tiles.1
  cases hk : work D t - 1 with
  | zero =>
    rw [hk] at finish
    refine Go.taken h.text rfl rfl (w:=ind (work D t = 1)) rfl
      (by rw [ind_one (show work D t = 1 by omega)]; decide) ?_
    exact Go.sel (by trivial) ((finish _ l).mono (by omega))
  | succ k =>
    rw [hk] at finish
    refine Go.past h.text rfl rfl (w:=ind (work D t = 1)) rfl (ind_zero (by omega)) ?_
    refine Go.sel (b':=r613 D t) (by trivial) ?_
    refine Span.run (n:=n+46+142*(k+1)) (s661 h) ?_
    intro l'
    refine loop h (i:=0) (k:=k) (n:=n+46) (by omega) ?_
    intro l''
    rw [Nat.zero_add]
    exact finish _ l''

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.loop
#print axioms Lachesis.Backward.Main.Load.walk
