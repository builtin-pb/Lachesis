import Kernels.FA4SplitContext.CopyChanged

/-! # The first V slot follows the first K slot across wraparound -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b pair h s prev i j lo hi : Nat}
  {tail : List (Entry (Option Nat × Loc))} {winner : Fin 32}
  (H : History c S p f a) (ht : t.1.val = 1) (pick : (S.prog.env t).elected full = some winner)
theorem lowBank {cut : Nat} {r : Regs} (h : r.all (fun p => Nat.blt p.1 cut)) : Below cut r := by
  simpa only [List.append_nil] using below (ks:=r) (b:=[]) (by simp [Below]) h

include H ht pick

def firstValue (c : FA4SplitContext.Call) (tid x b pair h s prev i j lo hi : Nat) : Regs :=
  (1026,1024+24576*((j+1)%4))::(1019,1024+fullOff (j+1))::
    firstQuery c tid x b pair h s prev i j 0 lo hi

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem open_value
    (next : Walk (S.prog.env t) n 1191 (m+1)
      (firstValue c tid t.2.1.val b pair h s prev i j lo hi) tail) :
    Walk (S.prog.env t) (n+12) 1179 m
      (firstQuery c tid t.2.1.val b pair h s prev i j 0 lo hi)
      (beginKV (S.prog.env t) (shared t.2.1.val) winner 1182 (j+1) 16384 ++ tail) := by
  have text := Tile.text H ht
  have em := (drains H ht).ring (j+1)
  have fu := word H ht (off:=fullOff (j+1)) (by unfold fullOff; omega) (by unfold fullOff; omega)
  have el : emptyOff (j+1) ≤ 88 := by unfold emptyOff; omega
  have fl : fullOff (j+1) ≤ 56 := by unfold fullOff; omega
  simp only [beginKV,List.cons_append]
  iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=1024+emptyOff (j+1)) text rfl rfl rfl rfl rfl (empty_addr _) ?_
  refine wait text rfl rfl (disp (j:=0) rfl rfl (by omega)) em rfl ?_
  refine Go.alu (w:=1024+fullOff (j+1)) text rfl rfl rfl rfl rfl ?_ ?_
  · simp only [a_add,a_shl (k:=3) (w:=32) (P:=8) rfl,fullOff]
    omega
  refine wait text rfl rfl (disp (j:=0) rfl rfl (by omega)) fu rfl ?_
  refine choice (pc:=1185) (k:=2) (x:=1021) text pick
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
theorem first_value (hb : b < c.batch) (hh : h < 16) (bound : hi ≤ 1024)
    (next : Walk (S.prog.env t) n 1205 (m+2)
      (firstValue c tid t.2.1.val b pair h s prev i j lo hi) tail) :
    Walk (S.prog.env t) (n+14) 1191 m
      (firstValue c tid t.2.1.val b pair h s prev i j lo hi)
      (values (S.prog.env t) winner c p.ℓ t.2.1.val 1191 f.ℓ b (j+1) (c.k b + 64*(hi-1)) h ++ tail) := by
  let bank := firstValue c tid t.2.1.val b pair h s prev i j lo hi
  have text := Tile.text H ht
  have fu := word H ht (off:=fullOff (j+1)) (by unfold fullOff; omega) (by unfold fullOff; omega)
  have fl : fullOff (j+1) ≤ 56 := by unfold fullOff; omega
  have len := (H.contract.prefix_mono hb.le le_rfl).2.trans H.contract.selection.2.2.2.2
  change c.k b ≤ 65536 at len
  have row : c.k b+64*(hi-1) < 2^31 := by omega
  have low : Below 1027 bank := below (ks:=bank) (b:=[]) (by simp [Below]) rfl
  have under {x : Nat} (hx : 1027 ≤ x) : Below x bank :=
    fun d v mem => (low d v mem).trans_le hx
  simp only [values,List.append_assoc]
  refine choice (pc:=1191) (k:=4) (x:=1027) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=c.base .maps + 128*t.2.1.val) H ht
      (value_box H.contract (j+1) (c.k b+64*(hi-1)) hb hh (d:=0) (by decide))
      rfl rfl (disp (j:=134144) rfl (by unfold slice; omega) (by unfold slice; omega))
      rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl (.inr ⟨rfl,rfl,rfl⟩) fu (by omega) row ?_
    exact trim 5 low rfl rfl rest
  refine choice (pc:=1198) (k:=4) (x:=1032) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=c.base .maps + 128*t.2.1.val) H ht
      (value_box H.contract (j+1) (c.k b+64*(hi-1)) hb hh (d:=1) (by decide))
      rfl rfl (disp (j:=142336) rfl (by unfold slice; omega) (by unfold slice; omega))
      rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl (.inr ⟨rfl,rfl,rfl⟩) fu (by omega) row ?_
    exact trim 5 low rfl rfl rest
  exact next

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.open_value
#print axioms Lachesis.FA4SplitContext.Tile.Loader.first_value
