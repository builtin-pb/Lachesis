import Kernels.FA4Backward.Post.Swizzle
import Kernels.FA4Backward.Post.Bank
import Kernels.FA4Backward.Shuffle

/-! # The converter's first accumulator address

Keep only the registers that survive up to the shared stores or are
needed by the output address calculation. The two kernels start their
sequence of vector loads in registers 42 and 33 respectively. -/

namespace Lachesis.Backward.Post
open Front Setup Entry Script Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread} {A : Type} {p : Script A}
  {K : State → Prop} {a : A} {f : List A} {l : List Record} {n u v : Nat}

theorem Active.query_text (h : Active D .q t) : OfText (S.prog.env t) finishQ.line 602 0 := by
  apply D.finishText t (x:=.q)
  · rw [D.dq t h.launch]; exact D.inv.dq
  rw [D.dq t h.launch,D.entries.2.2.1]; rfl

theorem Active.kv_launch (h : Active D x t) (hx : x ≠ .q) :
    t.1.val ≠ 0 ∧ D.c.Finish (job t).ℓ x ∧ (job t).d = finishKV.program := by
  cases x with
  | q => contradiction
  | k =>
    have eq : t.1.val = 3 := h.launch
    rw [D.dk t eq]
    exact ⟨by omega,D.inv.dk,D.entries.2.2.2.1⟩
  | v =>
    have eq : t.1.val = 4 := h.launch
    rw [D.dv t eq]
    exact ⟨by omega,D.inv.dv,D.entries.2.2.2.2⟩

theorem Active.kv_text (h : Active D x t) (hx : x ≠ .q) :
    OfText (S.prog.env t) finishKV.line 558 0 := by
  obtain ⟨-,shape,pr⟩ := h.kv_launch hx
  simpa only [ite_eq_right hx] using D.finishText t shape (by rw [ite_eq_right hx,pr])

def base (t : S.Thread) := 1024 + 128 * tid t

def queryRegs (D : Setup S) (t : S.Thread) : Regs :=
  [(41,source D .q t 0),(31,base t),(29,height D.c .q),(28,32*tile D .q t),
   (25,group D .q t),(24,batch D .q t),(21,tile D .q t),(20,tid t),(18,1024),
   (16,Call.postScale .q),(13,512),(12,D.c.rows .q * D.c.channels .q * 128),(11,128),
   (10,D.c.base (.result .q)),(9,128),(7,1024*D.c.heads)]

def keyRegs (D : Setup S) (x : Grad) (t : S.Thread) : Regs :=
  [(32,source D x t 0),(24,group D x t),(23,batch D x t),(20,tile D x t),(19,tid t),(17,1024),
   (15,Call.postScale x),(14,height D.c x),(12,128),(11,D.c.rows x * D.c.channels x * 128),
   (10,D.c.base (.result x)),(9,128),(7,128*D.c.heads)]

theorem query_range (D : Setup S) (t : S.Thread) : ∀ z ∈ queryRegs D t, z.1 < 42 := by
  simp [queryRegs]

theorem key_range (D : Setup S) (x : Grad) (t : S.Thread) : ∀ z ∈ keyRegs D x t, z.1 < 33 := by
  simp [keyRegs]

theorem firstQ (h : Active D .q t)
    (cont : p.Walk t K n 35 1 (queryRegs D t) f l) :
    p.Walk t K (n+22) 13 1 ((19,1)::(18,1024)::(17,1024)::dqRegs D.c t u v) f l := by
  have tx := h.query_text
  obtain ⟨hm,hg,hb,hh⟩ := h.limits
  have i := h.bounds.1
  have height_eq : AluOp.apply (.shl 32) [D.c.rows .q,2] = height D.c .q := by
    rw [a_shl (P:=4) (by decide)]
    change 4 * D.c.queries < 2^31 at hh
    change D.c.queries * 4 % 2^32 = 4 * D.c.queries
    omega
  have col : offset .q (tid t) < 2^32 := by simp only [offset,ite_true]; omega
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tile D .q t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=group D .q t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=batch D .q t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.tile_shift.1 ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=32*tile D .q t)
    ((a_wide (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl height_eq ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=base t) h.scatter_base ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.query_offset ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide col) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.query_base ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | exact rfl | constructor

theorem firstKV (h : Active D x t) (hx : x ≠ .q)
    (cont : p.Walk t K n 26 1 (keyRegs D x t) f l) :
    p.Walk t K (n+14) 12 1 ((18,1)::(17,1024)::(16,1024)::kvRegs D.c x t u v) f l := by
  have tx := h.kv_text hx
  obtain ⟨hm,hg,hb,hh⟩ := h.limits
  have lim := h.tile_shift.2
  have code : kvRegs D.c x t u v =
      [(15,Call.postScale x),(14,height D.c x),(13,v),(12,128),
       (11,D.c.rows x * D.c.channels x * 128),(10,D.c.base (.result x)),
       (9,128),(8,u),(7,128*D.c.heads),(6,D.c.stride (.accum x)),(5,D.c.plane (.accum x)),
       (4,D.c.base (.accum x)),(0,tid t),(1,tile D x t),(2,group D x t),(3,batch D x t)] := by
    cases x <;> first | contradiction | rfl
  rw [code]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tile D x t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=group D x t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=batch D x t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl h.tile_shift.1 ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (h.kv_offset hx) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (h.kv_base hx) ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | exact rfl | constructor

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.firstQ
#print axioms Lachesis.Backward.Post.firstKV
