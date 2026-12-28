import Kernels.FA4Backward.Post.Scatter

/-! # Shared store schedules of Q and KV -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow
open Scatter (Held)

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread}
  {f : List Act} {n j : Nat} {l : List Record} {b : Regs} {r : Nat → Nat}
  {endLog : List Record → Prop}

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem spillQ (h : Active D .q t)
    (cont : (script D .q t endLog).Walk t (fun _ => True) n 339 1 (queryRegs D t) f
      (spillLog .q t r 16 ++ l)) :
    (script D .q t endLog).Walk t (fun _ => True) (n+79) 260 1 (converted 42 r ++ queryRegs D t)
      ((List.range 16).map Act.spill ++ f) l := by
  have init : Held t r 42 31 363 (queryRegs D t) (converted 42 r ++ queryRegs D t) 0 :=
    ⟨(converted_below _ _ _ (by decide : 31 < 42+131)).trans rfl,fun _ _ => rfl,by simp⟩
  refine Scatter.run (n:=n) (j:=16) h h.query_text Scatter.query init le_rfl (by decide) ?_
  intro z hz
  exact hz.resume (query_range D t) cont

private theorem disp_code (j : Nat) (hj : j < 8) :
    finishKV.line (292+j) = (none,.st .weak (.sp .shared) 4
      (.disp (356+4*j+2) 32 16384) (Scatter.sources 33 (j+8))) := by
  interval_cases j <;> rfl

private theorem displaced (h : Active D x t) (hx : x ≠ .q)
    (held : Held t r 33 355 356 (keyRegs D x t) b 8) (hj : j ≤ 8)
    (cont : (script D x t endLog).Walk t (fun _ => True) n (292+j) 1 b f
      (spillLog x t r (j+8) ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+j) 292 1 b
      (((List.range j).map (fun k => Act.spill (k+8))) ++ f) (spillLog x t r 8 ++ l) := by
  induction j generalizing n f with
  | zero => exact cont
  | succ j ih =>
    have small : j < 8 := hj
    have hi : j+8 < 16 := by omega
    rw [List.range_succ,List.map_append,List.append_assoc,show n+j.succ = n+1+j by omega]
    refine ih (n:=n+1) (f:=Act.spill (j+8) :: f) (by omega) ?_
    rw [show j.succ+8 = j+8+1 by omega] at cont
    refine Scatter.write (k:=16384) (a:=356+4*j+2) (d:=33) (h.kv_text hx) h
      (disp_code j small) (by omega) hi ?_ (held.values hi) cont
    rw [held.ptr j small]
    have ea := h.scatter_disp hi
    simp only [ite_eq_right hx,show (j+8)%8 = j by omega,show (j+8)/8 = 1 by omega,
      Nat.mul_one] at ea
    exact congrArg some ea

theorem spillKV (h : Active D x t) (hx : x ≠ .q)
    (cont : (script D x t endLog).Walk t (fun _ => True) n 300 1 (keyRegs D x t) f
      (spillLog x t r 16 ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+49) 251 1 (converted 33 r ++ keyRegs D x t)
      ((List.range 16).map Act.spill ++ f) l := by
  have tx := h.kv_text hx
  let start := converted 33 r ++ keyRegs D x t
  have a : start.lookup 19 = some (tid t) :=
    (converted_below _ _ _ (by decide : 19 < 33+131)).trans rfl
  have v : start.lookup 17 = some 1024 :=
    (converted_below _ _ _ (by decide : 17 < 33+131)).trans rfl
  refine Go.alu tx rfl rfl (ns:=[tid t,7]) (by change vals 0 start _ = _; simp [vals,opd,a])
    rfl rfl rfl ?_
  refine Go.alu tx rfl rfl (ns:=[1024,AluOp.apply (.shl 32) [tid t,7]])
    (by simp only [vals,opd,lookup_low (show 17 < 354 by decide)]; rw [v]; rfl)
    rfl rfl h.scatter_base ?_
  have split : (List.range 16).map Act.spill ++ f = (List.range 8).map Act.spill ++
      (((List.range 8).map (fun k => Act.spill (k+8))) ++ f) := by rfl
  rw [split]
  refine Scatter.run (n:=n+8) (j:=8) (tail:=keyRegs D x t) (r:=r) h tx Scatter.key
    ⟨rfl,?_,by simp⟩ le_rfl (by decide) ?_
  · intro i hi
    rw [lookup_low (by omega),lookup_low hi]
  intro z hz
  exact displaced (j:=8) h hx hz le_rfl (hz.resume (key_range D x t) cont)

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.spillQ
#print axioms Lachesis.Backward.Post.spillKV
