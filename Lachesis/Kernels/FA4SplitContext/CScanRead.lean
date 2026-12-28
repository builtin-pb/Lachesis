import Kernels.FA4SplitContext.CScanDivide
import Kernels.FA4SplitContext.CombinePrime

/-! # C191–215. The count and the two endpoints of a live request

The word loaded at C193 is the count at b, before any data access
to a split. C203 never leaves a live CTA with only a subset of its
threads. The same holds at C215 for the transposed-log producers.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

def grid {L : Type} : Entry L := {pc:=159, shape := fun _ out => out = ⟨[[.asyncWait .grid]],[]⟩}

def row (c : FA4SplitContext.Call) (tid b start : Nat) :=
  (152,16*c.nq b)::(151,c.nq b)::(149,c.q b)::(146,c.count b)::chosen c tid b start

def reads (c : FA4SplitContext.Call) (k : KLaunch) (b : Nat) :=
  [read 148 (Combine.source c k .counts (4*b) 4) (c.count b),
   read 150 (word c k b) (c.q b),read 152 (word c k (b+1)) (c.q (b+1)),grid]

variable {L : Type} {e : Env Reg L} {m n tid b start : Nat} {rest : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e combine.line 567 0)

include text in
private theorem sync {r : Regs}
    (next : Walk e n 160 m r rest) :
    Walk e (n+1) 159 m r (grid :: rest) := by
  refine act text rfl (i:=.asyncWait .grid) rfl (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s out z hs ⟨_,_,step⟩
  cases step
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

include text in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
private theorem prime (tx : tid < 256)
    (span : start+7 < 16*c.nq b) (cap : 16*c.nq b ≤ 16384)
    (next : Walk e n 169 m (Combine.before_logs c b tid 1024 (c.count b) start) rest) :
    Walk e (n+10) 159 m (row c tid b start) (grid :: rest) := by
  have slot := Combine.slot_lt tx
  refine sync text ?_
  refine Go.alu (pc:=160) (w:=tid/8) text rfl rfl rfl rfl rfl
    (by rw [a_shr_div (P:=8) rfl,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=161) (w:=tid%8) text rfl rfl rfl rfl rfl
    (a_low (k:=3) rfl (by decide)) ?_
  refine Go.alu (pc:=162) (w:=tid/32) text rfl rfl rfl rfl rfl
    (by rw [a_shr_div (P:=32) rfl,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=163) (w:=Combine.slot tid) text rfl rfl rfl rfl rfl
    (a_xor (by omega) (by omega)) ?_
  refine Go.alu (pc:=164) (w:=4*Combine.slot tid) text rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=4) rfl,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]) ?_
  refine Go.alu (pc:=165) (w:=1024+4*Combine.slot tid) text rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=166) (w:=start+tid%8) text rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=167) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)]) ?_
  refine Go.past (pc:=168) text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem following {r : Regs} {x base : Nat}
    (ptr : r.lookup x = some (base+4*b)) (fit : base+4*(b+1) < 2^64) :
    opd 0 r (.disp x 64 4) = some (base+4*(b+1)) := by
  rw [opd,ptr]
  change some (ofInt 64 (((base+4*b:Nat):Int) + 4)) = _
  rw [show ((base+4*b:Nat):Int)+4 = ((base+4*(b+1):Nat):Int) by omega,ofInt_nat fit]

variable {S : Launches} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 2)
  {tail : List (Entry (Option Nat × Loc))}

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem load_count (hb : b < c.batch)
    (span : start+7 < 16*c.nq b) (cap : 16*c.nq b ≤ 16384)
    (next : Walk (S.prog.env t) n 169 m
      (Combine.before_logs c b t.2.2.val 1024 (c.count b) start) tail) :
    Walk (S.prog.env t) (n+23) 146 m (chosen c t.2.2.val b start)
      (reads c p.ℓ b ++ tail) := by
  have txt := text H ht
  have B := H.contract.batch_le
  have cnt : 4*b+4 ≤ c.bytes .counts := by change 4*b+4 ≤ 4*c.batch; omega
  have l : 4*b+4 ≤ c.bytes .cuQ := by change 4*b+4 ≤ 4*(c.batch+1); omega
  have r : 4*(b+1)+4 ≤ c.bytes .cuQ := by change 4*(b+1)+4 ≤ 4*(c.batch+1); omega
  have dfit := fits H.contract H.first_admits (b:=b) .counts (by omega)
  have lfit := fits H.contract H.first_admits (b:=b) .cuQ (by omega)
  have rfit := fits H.contract H.first_admits (b:=b+1) .cuQ (by omega)
  have small : c.q (b+1) ≤ 1024 := (H.contract.prefix_mono hb le_rfl).1.trans H.contract.queries_le
  have ord : c.q b ≤ c.q (b+1) := (H.contract.lengths.2.2 b hb).1.le
  have dpos := (H.contract.count_bounds b).1
  have dmax := (H.contract.count_bounds b).2.trans H.contract.splits_bounds.2
  have within : AluOp.apply (.setp .le 32 true) [16*c.nq b,start] = 0 := by
    simp only [setp_s32 (hx:=show 16*c.nq b < 2^31 by omega) (hy:=show start < 2^31 by omega),
      Cmp.test,decide_eq_true_eq]
    split <;> omega
  refine Go.alu (pc:=146) (w:=4*b) txt rfl rfl rfl rfl rfl
    ((mulWide32 true (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
  refine Go.alu (pc:=147) txt rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt dfit)) ?_
  refine get (pc:=148) (v:=c.count b) txt rfl rfl (disp rfl dfit)
    (H.combine_word ht .counts rfl cnt) (by omega) ?_
  refine Go.alu (pc:=149) txt rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt lfit)) ?_
  refine get (pc:=150) (v:=c.q b) txt rfl rfl (disp rfl lfit)
    (H.combine_word ht .cuQ rfl l) (by omega) ?_
  refine Go.alu (pc:=151) (w:=c.q b) txt rfl rfl rfl rfl rfl (cvt_s (by omega)) ?_
  refine get (pc:=152) (v:=c.q (b+1)) txt rfl rfl (following rfl rfit)
    (H.combine_word ht .cuQ rfl r) (by omega) ?_
  refine Go.alu (pc:=153) (w:=c.nq b) txt rfl rfl rfl rfl rfl (a_sub_nat ord (by omega)) ?_
  refine Go.alu (pc:=154) (w:=16*c.nq b) txt rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=155) (w:=0) txt rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)]) ?_
  refine Go.alu (pc:=156) txt rfl rfl rfl rfl rfl within ?_
  refine Go.alu (pc:=157) (w:=0) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=158) txt rfl rfl rfl rfl ?_
  refine Go.sel ?_ (prime txt (H.combine_thread ht).1 span cap next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.load_count
