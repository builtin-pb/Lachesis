import Kernels.FA4SplitContext.CombineGuard
import Kernels.FA4SplitContext.CombineAdvance
import Kernels.FA4SplitContext.CombineOutput

/-! # The scalar tail

The tail has its own negative trip counter and two modulo-four pointers.
The pointers still advance when a weight is zero. The second pointer
cannot be used, since request_vector proves that PC511 always branches.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {B : Inputs L} {c : Call} {t sh d r h visits k x y : Nat}

def scalar (c : Call) (t sh r h visits k x y : Nat) : Regs :=
  (318,x)::(323,y)::(321,k%8)::(320,k/8)::(322,k)::(447,2^32-(visits-k))::
    (448,(k+3)%4)::(449,k%4)::(446,k+3)::fixed c t sh r h visits

def singles (B : Inputs L) (visits k : Nat) : Nat → List (Entry L)
  | 0 => []
  | len+1 => body B 4 k visits ++ singles B visits (k+1) len

private theorem ring_step : ∀ i < 12,
    let p := ind (i%4 = 3)
    (AluOp.add 32).apply [i%4,1] = i%4+1 ∧
    (AluOp.setp .eq 32 false).apply [i%4,3] = p ∧
    AluOp.selp.apply [0,i%4+1,p] = (i+1)%4 := by decide +kernel

variable (code : OfText e combine.line 567 W)
include code

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 9000 in
theorem advance_scalar (live : k < visits) (small : visits ≤ 9)
    (again : k+1 < visits → Walk e n 498 m (scalar c t sh r h visits (k+1) x y) tail)
    (done : k+1 = visits → Walk e n 551 m (converting c t r h x y) tail) :
    Walk e (n+17) 534 m (after c t sh r h visits 4 k x y) tail := by
  obtain ⟨inc,test,low,carry,high⟩ := advance_fields k (by omega)
  obtain ⟨step1,end1,at1⟩ := ring_step k (by omega)
  obtain ⟨step2,end2,at2⟩ := ring_step (k+3) (by omega)
  let neg := (2^32-(visits-(k+1)))%2^32
  refine Go.alu (ns:=[k+3]) (w:=k+3) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_cvt]; omega
  refine Go.alu code rfl rfl rfl rfl rfl inc ?_
  refine Go.alu code rfl rfl rfl rfl rfl test ?_
  refine Go.alu code rfl rfl rfl rfl rfl low ?_
  refine Go.alu code rfl rfl rfl rfl rfl carry ?_
  refine Go.alu code rfl rfl rfl rfl rfl high ?_
  refine Go.alu (ns:=[k,1]) (w:=k+1) code rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (ns:=[k+3,1]) (w:=k+4) code rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (ns:=[2^32-(visits-k),1]) (w:=neg) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add]; unfold neg; omega
  refine Go.alu (ns:=[neg,0]) (w:=ind (k+1 < visits)) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ne]
    unfold ind neg
    split <;> split <;> omega
  refine Go.alu code rfl rfl rfl rfl rfl step1 ?_
  refine Go.alu code rfl rfl rfl rfl rfl end1 ?_
  refine Go.alu code rfl rfl rfl rfl rfl at1 ?_
  refine Go.alu code rfl rfl rfl rfl rfl step2 ?_
  refine Go.alu code rfl rfl rfl rfl rfl end2 ?_
  refine Go.alu code rfl rfl rfl rfl rfl at2 ?_
  refine Go.bra (w:=ind (k+1 < visits)) code rfl rfl rfl ?_ ?_
  · intro more
    rw [ind_ne] at more
    rw [show neg = 2^32-(visits-(k+1)) by unfold neg; omega]
    refine Go.sel ?_ (again more)
    repeat' first | exact trivial | refine ⟨rfl,?_⟩
  · intro stop
    rw [ind_eq] at stop
    refine Go.sel ?_ (done (by omega))
    repeat' first | exact trivial | refine ⟨rfl,?_⟩

theorem start_scalar (start : k = 4*(visits/4)) (live : k < visits) (small : visits ≤ 9)
    (next : Walk e n 498 m (scalar c t sh r h visits k x y) tail) :
    Walk e (n+4) 494 m (remainder c t sh r h visits k x y) tail := by
  have left : visits%4 = visits-k := by omega
  have nz : 0 < visits%4 := by omega
  have op : (AluOp.neg 32).apply [visits%4] = 2^32-(visits-k) := by
    have all : ∀ v < 4, 0 < v → (AluOp.neg 32).apply [v] = 2^32-v := by decide +kernel
    rw [all _ (by omega) nz,left]
  refine Go.alu (ns:=[k,3]) (w:=k+3) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add,Nat.mod_eq_of_lt (by omega)]
  refine Go.alu code rfl rfl rfl rfl rfl op ?_
  refine Go.alu (ns:=[3]) (w:=(k+3)%4) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_mov]; omega
  refine Go.alu (ns:=[0]) (w:=k%4) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_mov]; omega
  refine Go.sel ?_ next
  repeat' first | exact trivial | refine ⟨rfl,?_⟩

variable (V : Ready e c t sh d r h visits B)
include V

set_option maxHeartbeats 900000 in
theorem tail_run {len : Nat} (rest : k+len = visits) (pos : 0 < len) (lo : 4*(visits/4) ≤ k)
    (prior : Accum B k x y)
    (next : ∀ a b, Accum B visits a b → Walk e n 551 m (converting c t r h a b) tail) :
    Walk e (n+51*len) 498 m (scalar c t sh r h visits k x y)
      (singles B visits k len ++ tail) := by
  have small := V.live.trans V.vectors.small
  induction len generalizing k x y with
  | zero => omega
  | succ len ih =>
    have live : k < visits := by omega
    rw [singles,List.append_assoc]
    refine Go.mono (n:=n+51*len+51) ?_ (by omega)
    refine Go.alu (ns:=[k+3]) code rfl rfl rfl rfl rfl (cvt_s (by omega)) ?_
    refine Go.sel (b':=before c t sh r h visits 4 k x y) ?_ ?_
    · repeat' first | exact trivial | refine ⟨rfl,?_⟩
    refine iteration (n:=n+51*len+17) (k:=k) V code 4 live (by intro impossible; exact False.elim ((by decide : ¬(4 : Fin 5).val < 4) impossible)) (fun _ => lo) prior ?_
    intro a b acc
    refine advance_scalar code live small ?_ ?_
    · intro more
      exact ih (k:=k+1) (by omega) (by omega) (by omega) acc
    · intro finish
      have zero : len = 0 := by omega
      subst len
      have end_ : Accum B visits a b := finish ▸ (show Accum B (k+1) a b from acc)
      exact next a b end_

theorem run_remainder (start : k = 4*(visits/4)) (live : k < visits) (prior : Accum B k x y)
    (next : ∀ a b, Accum B visits a b → Walk e n 551 m (converting c t r h a b) tail) :
    Walk e (n+157) 494 m (remainder c t sh r h visits k x y)
      (singles B visits k (visits%4) ++ tail) := by
  refine start_scalar code start live (V.live.trans V.vectors.small) ?_
  exact Go.mono (tail_run code V (len:=visits%4) (by omega) (by omega) (by omega) prior next) (by omega)

theorem maybe_remainder (start : k = 4*(visits/4)) (prior : Accum B k x y)
    (next : ∀ a b, Accum B visits a b → Walk e n 551 m (converting c t r h a b) tail) :
    Walk e (n+159) 492 m (remainder c t sh r h visits k x y)
      (singles B visits k (visits%4) ++ tail) := by
  refine Go.alu (ns:=[visits%4,0]) (w:=ind (visits%4 = 0)) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_eq,Nat.mod_eq_of_lt (show visits%4 < 2^32 by omega)]; rfl
  refine Go.bra (w:=ind (visits%4 = 0)) code rfl rfl rfl ?_ ?_
  · intro finish
    rw [ind_ne] at finish
    rw [finish,singles,List.nil_append]
    have eq : k = visits := by omega
    refine Go.mono (Go.sel ?_ (next x y (eq ▸ prior))) (by omega)
    repeat' first | exact trivial | refine ⟨rfl,?_⟩
  · intro go
    rw [ind_eq] at go
    refine Go.sel ?_ (run_remainder code V start (by omega) prior next)
    repeat' first | exact trivial | refine ⟨rfl,?_⟩

end Lachesis.FA4SplitContext.Combine
