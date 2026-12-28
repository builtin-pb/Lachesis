import Kernels.FA4SplitContext.CopyAgain

/-! # A later K,V pair, in descending key order -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b h i j top more iter : Nat}
  {tail : List (Entry (Option Nat × Loc))} {winner : Fin 32}
  (H : History c S p f a) (ht : t.1.val = 1) (pick : (S.prog.env t).elected full = some winner)
include H ht pick

def loopKey (c : FA4SplitContext.Call) (tid x b h i j top more iter : Nat) : Regs :=
  (1058,c.k b+64*(top-iter))::(1055,1024+24576*(j%4))::(1048,1024+fullOff j)::
    again c tid x b h i j top more iter

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem open_key_loop (hb : b < c.batch) (index : iter ≤ top) (size : top ≤ 1024)
    (next : Walk (S.prog.env t) n 1231 (m+1)
      (loopKey c tid t.2.1.val b h i j top more iter) tail) :
    Walk (S.prog.env t) (n+15) 1216 m
      (again c tid t.2.1.val b h i j top more iter)
      (beginKV (S.prog.env t) (shared t.2.1.val) winner 1219 j 24576 ++ tail) := by
  have text := Tile.text H ht
  have len := (H.contract.prefix_mono hb.le le_rfl).2.trans H.contract.selection.2.2.2.2
  change c.k b ≤ 65536 at len
  have em := (drains H ht).ring j
  have fu := word H ht (off:=fullOff j) (by unfold fullOff; omega) (by unfold fullOff; omega)
  have el : emptyOff j ≤ 88 := by unfold emptyOff; omega
  have fl : fullOff j ≤ 56 := by unfold fullOff; omega
  simp only [beginKV,List.cons_append]
  iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=1024+emptyOff j) text rfl rfl rfl rfl rfl (empty_addr _) ?_
  refine wait text rfl rfl (disp (j:=0) rfl rfl (by omega)) em rfl ?_
  refine Go.alu (w:=1024+fullOff j) text rfl rfl rfl rfl rfl ?_ ?_
  · simp only [a_add,a_shl (k:=3) (w:=32) (P:=8) rfl,fullOff]
    omega
  refine wait text rfl rfl (disp (j:=0) rfl rfl (by omega)) fu rfl ?_
  refine choice (pc:=1222) (k:=2) (x:=1050) text pick
    (lowBank rfl) rfl rfl rfl rfl ?_ ?_
  · refine Go.alu (w:=1024+24576*(j%4)) text rfl rfl rfl rfl rfl (by rw [a_mad];omega) ?_
    refine Go.alu (w:=top-iter) text rfl rfl rfl rfl rfl (a_sub_nat index (by omega)) ?_
    refine Go.alu (w:=64*(top-iter)) text rfl rfl rfl rfl rfl (by rw [a_shl (P:=64) rfl];omega) ?_
    refine Go.alu (w:=c.k b+64*(top-iter)) text rfl rfl rfl rfl rfl (by rw [a_add];omega) ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  intro cont
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl (disp (j:=0) rfl rfl (by omega)) fu rfl rfl (by decide) fun _ => ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2300000 in
theorem loop_key (hb : b < c.batch) (hh : h < 16) (size : top ≤ 1024)
    (next : Walk (S.prog.env t) n 1264 (m+3)
      (loopKey c tid t.2.1.val b h i j top more iter) tail) :
    Walk (S.prog.env t) (n+33) 1231 m
      (loopKey c tid t.2.1.val b h i j top more iter)
      (keys (S.prog.env t) winner c p.ℓ t.2.1.val 1231 j (c.k b+64*(top-iter)) h ++ tail) := by
  let bank := loopKey c tid t.2.1.val b h i j top more iter
  have text := Tile.text H ht
  have fu := word H ht (off:=fullOff j) (by unfold fullOff; omega) (by unfold fullOff; omega)
  have fl : fullOff j ≤ 56 := by unfold fullOff; omega
  have len := (H.contract.prefix_mono hb.le le_rfl).2.trans H.contract.selection.2.2.2.2
  change c.k b ≤ 65536 at len
  have row : c.k b+64*(top-iter) < 2^31 := by omega
  have low : Below 1059 bank := below (ks:=bank) (b:=[]) (by simp [Below]) rfl
  have under {x : Nat} (hx : 1059 ≤ x) : Below x bank :=
    fun d v mem => (low d v mem).trans_le hx
  have mp : (S.prog.env t).tmap (paramGeneric + 2^18*11) = some (c.view .k c.keys) := by
    rw [Strip.params H ht]; rfl
  simp only [keys,List.append_assoc]
  refine choice (pc:=1231) (k:=8) (x:=1059) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load H ht (key_box c j (c.k b+64*(top-iter)) hh (d:=0) (by decide)) rfl rfl
      (disp (j:=134144) rfl (by unfold slice; omega) (by unfold slice; omega))
      (addr:=paramGeneric+2^18*11) rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl
      (.inl ⟨rfl,mp⟩) fu (by omega) row ?_
    exact trim 9 low rfl rfl rest
  refine choice (pc:=1242) (k:=8) (x:=1068) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load H ht (key_box c j (c.k b+64*(top-iter)) hh (d:=1) (by decide)) rfl rfl
      (disp (j:=142336) rfl (by unfold slice; omega) (by unfold slice; omega))
      (addr:=paramGeneric+2^18*11) rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl
      (.inl ⟨rfl,mp⟩) fu (by omega) row ?_
    exact trim 9 low rfl rfl rest
  refine choice (pc:=1253) (k:=8) (x:=1077) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load H ht (key_box c j (c.k b+64*(top-iter)) hh (d:=2) (by decide)) rfl rfl
      (disp (j:=150528) rfl (by unfold slice; omega) (by unfold slice; omega))
      (addr:=paramGeneric+2^18*11) rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl
      (.inl ⟨rfl,mp⟩) fu (by omega) row ?_
    exact trim 9 low rfl rfl rest
  exact next

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.loop_key
