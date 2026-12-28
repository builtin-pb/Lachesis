import Kernels.FA4Backward.Post.Output
import Kernels.FA4Backward.Post.Permute

/-!
# After the converter barrier

Each thread computes the unswizzled base of sixteen loads, and the
address of load zero. The latter stays live across the other fifteen
loads. The output pointer also uses the quotient of the thread number
by sixteen. On Q the low two bits select one of four heads.
-/

namespace Lachesis.Backward.Post.Middle
open Front Setup Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread}
  {n : Nat} {f : List Act} {l : List Record} {endLog : List Record → Prop}

def savedQ (D : Setup S) (t : S.Thread) : Regs :=
  [(443,gather t 0),(440,tid t/64),(438,column t),(437,column t),
   (435,plain (tid t/16) (tid t%16)),(428,tid t/16%4),(426,tid t/16)] ++ queryRegs D t

def savedKV (D : Setup S) (x : Grad) (t : S.Thread) : Regs :=
  [(402,gather t 0),(399,128*tile D x t),(398,tid t/16),(397,column t),
   (396,column t),(394,plain (tid t/16) (tid t%16)),(387,tid t/16)] ++ keyRegs D x t

theorem rangeQ (D : Setup S) (t : S.Thread) : ∀ z ∈ savedQ D t, z.1 < 444 := by
  simp [savedQ,queryRegs]

theorem rangeKV (D : Setup S) (x : Grad) (t : S.Thread) : ∀ z ∈ savedKV D x t, z.1 < 403 := by
  simp [savedKV,keyRegs]

private theorem start_row {i : Nat} (hi : i < 128) :
    AluOp.apply (.shr 32 false) [i,4] = i/16 := by
  rw [a_shr_div (P:=16) (by decide),Nat.mod_eq_of_lt (by omega)]

theorem beforeQ (h : Active D .q t)
    (cont : (script D .q t endLog).Walk t (fun _ => True) n 360 3 (savedQ D t) f l) :
    (script D .q t endLog).Walk t (fun _ => True) (n+18) 342 3 (queryRegs D t) f l := by
  have tx := h.query_text
  have hi := h.bounds.1
  have addr := gather_base (tid t) hi
  dsimp only at addr
  rw [start_row hi] at addr
  have hd : AluOp.apply (.and 32) [tid t/16,3] = tid t/16%4 :=
    a_low (w:=32) (x:=tid t/16) (y:=3) (k:=2) rfl (by decide)
  have token : AluOp.apply (.shr 32 false) [tid t,6] = tid t/64 := by
    rw [a_shr_div (P:=64) (by decide),Nat.mod_eq_of_lt (by omega)]
  have col : column t < 2^32 := by unfold column; omega
  refine Go.alu tx rfl rfl rfl rfl rfl (start_row hi) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl hd ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl addr ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.store_column ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide col) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl token ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=gather t 0)
    (swizzle (r:=tid t/16) (i:=tid t%16) (by omega) (by omega)) ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | exact rfl | constructor

theorem beforeKV (h : Active D x t) (hx : x ≠ .q)
    (cont : (script D x t endLog).Walk t (fun _ => True) n 317 2 (savedKV D x t) f l) :
    (script D x t endLog).Walk t (fun _ => True) (n+16) 301 2 (keyRegs D x t) f l := by
  have tx := h.kv_text hx
  have hi := h.bounds.1
  have hm := h.limits.1
  have addr := gather_base (tid t) hi
  dsimp only at addr
  rw [start_row hi] at addr
  have col : column t < 2^32 := by unfold column; omega
  refine Go.alu tx rfl rfl rfl rfl rfl (start_row hi) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl addr ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.store_column ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide col) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=128*tile D x t)
    ((a_wide (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=gather t 0)
    (swizzle (r:=tid t/16) (i:=tid t%16) (by omega) (by omega)) ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | exact rfl | constructor

end Lachesis.Backward.Post.Middle
#print axioms Lachesis.Backward.Post.Middle.beforeQ
#print axioms Lachesis.Backward.Post.Middle.beforeKV
