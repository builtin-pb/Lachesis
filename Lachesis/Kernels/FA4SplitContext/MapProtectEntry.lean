import Kernels.FA4SplitContext.MapProtectRoute
import Kernels.FA4SplitContext.InitPrefetch

/-! # Entry proof for arbitrary issued routes through the descriptor block -/
namespace Lachesis.FA4SplitContext.Tile.MapProtect
open Front Flow Combine.Control

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {s z : State} {i n : Nat}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem setup (ht : t.1.val = 1) :
    Track H t 744 (initial c t.2.1.val) := by
  let x := t.2.1.val
  obtain ⟨hx,hi,slot⟩ := map_slot H ht
  have room : c.base .maps + 128*x + 128 ≤ 2^64 := slot.room
  have xlo : x < 2^31 := hx.trans hi
  refine calculate ht (v:=x) rfl rfl rfl rfl rfl rfl ?_
  refine calculate ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine calculate ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine calculate ht (v:=c.grid) rfl rfl rfl rfl rfl rfl ?_
  refine calculate ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine calculate ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine calculate ht (v:=x) rfl rfl rfl rfl rfl (by rw [a_mad]; simp; omega) ?_
  refine calculate ht (v:=1) rfl rfl rfl rfl rfl
    (by rw [a_gts,toInt_small xlo,toInt_small hi,ind_one (by omega)]) ?_
  refine enough ht rfl ?_
  refine calculate ht (v:=x) rfl rfl rfl rfl rfl
    (by simp [AluOp.apply,toInt_small xlo,ofInt_nat (show x < 2^64 by omega)]) ?_
  refine calculate ht (v:=16*x) rfl rfl rfl rfl rfl (by rw [a_mul,Nat.mod_eq_of_lt (by omega)]) ?_
  refine calculate ht (v:=128*x) rfl rfl rfl rfl rfl (by rw [a_shl (P:=8) rfl]; omega) ?_
  refine calculate ht (v:=c.base .maps+128*x) rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  exact held ht rfl

private def above (pc : Nat) := Nat.blt pc 744 || Nat.ble 1360 pc
private def keep : List Nat := [1,3,4,5,6,13,14,16]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem safe :
    (List.range 5311).all (fun pc =>
      !(body pc && above pc) ||
      (Corr.away keep (lineAt pc).2 &&
       (targets pc 5311 (lineAt pc).2).all (fun q => above q || Nat.beq q 744))) = true := by
  decide +kernel

theorem pointer (ht : t.1.val = 1) (path : Corr.Route H t i s n z)
    (seed : s.pc = 31) (b : Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (lo : 761 ≤ z.pc) (hi : z.pc ≤ 1011) :
    z.regs 659 = some (c.base .maps + 128*t.2.1.val) := by
  have valid : body s.pc = true := by rw [seed]; rfl
  have before : above s.pc = true := by rw [seed]; rfl
  have key : (initial c t.2.1.val).map Prod.fst = keep := rfl
  have init : Knows s (initial c t.2.1.val) := by
    intro d v hx
    exact b ((show Keeps (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32))
        (initial c t.2.1.val) from by
          repeat' first | exact True.intro | refine And.intro rfl ?_).lookup hx)
  clear b seed
  induction path with
  | done =>
    simp only [above,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at before
    omega
  | @step i s m z y r h vis rest ih =>
    obtain ⟨lt,_,target,frame⟩ := decoded_step H ht h
    have cert := List.all_eq_true.mp safe s.pc (List.mem_range.mpr lt)
    simp only [valid,before,Bool.and_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
    have saved := Corr.preserved key init frame cert.1
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cert.2 _ target) with before'|enter
    · exact ih lo hi (inside H ht h valid) before' saved
    exact setup ht (Nat.eq_of_beq_eq_true enter) saved rest lo hi

end Lachesis.FA4SplitContext.Tile.MapProtect

#print axioms Lachesis.FA4SplitContext.Tile.MapProtect.pointer
