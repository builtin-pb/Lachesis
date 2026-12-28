import Kernels.FA4SplitContext.CopyLoopK

/-! # V in the inner key loop -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b h i j top more iter : Nat}
  {tail : List (Entry (Option Nat × Loc))} {winner : Fin 32}
  (H : History c S p f a) (ht : t.1.val = 1) (pick : (S.prog.env t).elected full = some winner)
include H ht pick

def loopValue (c : FA4SplitContext.Call) (tid x b h i j top more iter : Nat) : Regs :=
  (1090,producer (j+1))::(1088,(j+1)%4)::(1102,1024+24576*((j+1)%4))::(1095,1024+fullOff (j+1))::
    loopKey c tid x b h i j top more iter

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem open_loop_value
    (next : Walk (S.prog.env t) n 1281 (m+1)
      (loopValue c tid t.2.1.val b h i j top more iter) tail) :
    Walk (S.prog.env t) (n+17) 1264 m
      (loopKey c tid t.2.1.val b h i j top more iter)
      (beginKV (S.prog.env t) (shared t.2.1.val) winner 1272 (j+1) 16384 ++ tail) := by
  have text := Tile.text H ht
  have em := (drains H ht).ring (j+1)
  have fu := word H ht (off:=fullOff (j+1)) (by unfold fullOff; omega) (by unfold fullOff; omega)
  have el : emptyOff (j+1) ≤ 88 := by unfold emptyOff; omega
  have fl : fullOff (j+1) ≤ 56 := by unfold fullOff; omega
  simp only [beginKV,List.cons_append]
  iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=(j+1)%4) text rfl rfl rfl rfl rfl (rotate j).1 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=producer (j+1)) text rfl rfl rfl rfl rfl (rotate j).2.1 ?_
  iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=1024+emptyOff (j+1)) text rfl rfl rfl rfl rfl (empty_addr _) ?_
  refine wait text rfl rfl (disp (j:=0) rfl rfl (by omega)) em rfl ?_
  refine Go.alu (w:=1024+fullOff (j+1)) text rfl rfl rfl rfl rfl ?_ ?_
  · simp only [a_add,a_shl (k:=3) (w:=32) (P:=8) rfl,fullOff]
    omega
  refine wait text rfl rfl (disp (j:=0) rfl rfl (by omega)) fu rfl ?_
  refine choice (pc:=1275) (k:=2) (x:=1097) text pick
    (lowBank rfl) rfl rfl rfl rfl ?_ ?_
  · refine Go.alu (w:=1024+24576*((j+1)%4)) text rfl rfl rfl rfl rfl (by rw [a_mad];omega) ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  intro cont
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl (disp (j:=0) rfl rfl (by omega)) fu rfl rfl (by decide) fun _ => ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1900000 in
theorem loop_value (hb : b < c.batch) (hh : h < 16) (bound : top ≤ 1024)
    (next : Walk (S.prog.env t) n 1295 (m+2)
      (loopValue c tid t.2.1.val b h i j top more iter) tail) :
    Walk (S.prog.env t) (n+14) 1281 m
      (loopValue c tid t.2.1.val b h i j top more iter)
      (values (S.prog.env t) winner c p.ℓ t.2.1.val 1281 f.ℓ b (j+1) (c.k b + 64*(top-iter)) h ++ tail) := by
  let bank := loopValue c tid t.2.1.val b h i j top more iter
  have text := Tile.text H ht
  have fu := word H ht (off:=fullOff (j+1)) (by unfold fullOff; omega) (by unfold fullOff; omega)
  have fl : fullOff (j+1) ≤ 56 := by unfold fullOff; omega
  have len := (H.contract.prefix_mono hb.le le_rfl).2.trans H.contract.selection.2.2.2.2
  change c.k b ≤ 65536 at len
  have row : c.k b+64*(top-iter) < 2^31 := by omega
  have low : Below 1103 bank := below (ks:=bank) (b:=[]) (by simp [Below]) rfl
  have under {x : Nat} (hx : 1103 ≤ x) : Below x bank :=
    fun d v mem => (low d v mem).trans_le hx
  simp only [values,List.append_assoc]
  refine choice (pc:=1281) (k:=4) (x:=1103) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=c.base .maps + 128*t.2.1.val) H ht
      (value_box H.contract (j+1) (c.k b+64*(top-iter)) hb hh (d:=0) (by decide))
      rfl rfl (disp (j:=134144) rfl (by unfold slice; omega) (by unfold slice; omega))
      rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl (.inr ⟨rfl,rfl,rfl⟩) fu (by omega) row ?_
    exact trim 5 low rfl rfl rest
  refine choice (pc:=1288) (k:=4) (x:=1108) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=c.base .maps + 128*t.2.1.val) H ht
      (value_box H.contract (j+1) (c.k b+64*(top-iter)) hb hh (d:=1) (by decide))
      rfl rfl (disp (j:=142336) rfl (by unfold slice; omega) (by unfold slice; omega))
      rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl (.inr ⟨rfl,rfl,rfl⟩) fu (by omega) row ?_
    exact trim 5 low rfl rfl rest
  exact next

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.open_loop_value
#print axioms Lachesis.FA4SplitContext.Tile.Loader.loop_value
