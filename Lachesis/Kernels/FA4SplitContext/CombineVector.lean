import Kernels.FA4SplitContext.CombinePrime

/-! # Address and guard of the first vector copy

The four predicates that can replace h by minus one check exactly the
local row tile, absolute query and head coordinates. No full-tile or
query-alignment premise is needed. The kernel accepts the last query of
the last request.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {c : Call} {p f a : Launched} {b t sh d start h r : Nat}

def row_base (c : Call) (r h : Nat) := c.base .part + (128*h + r*2048)*4

def working (c : Call) (t sh r h : Nat) : Regs :=
  [(176,t/32),(177,t%32),(25,sh),(119,0),(17,c.queries),(18,16),(16,c.queries),
   (19,c.base .lse),(11,128),(12,2048),(15,c.base .out),(187,h),(192,0),(194,r),
   (198,row_base c r h),(199,0),(207,h),(209,4*(t%32)),(184,sh+16*t),(185,sh+16*t+1152),
   (4,2048*c.queries)]

def before_first (c : Call) (t sh d r h : Nat) : Regs :=
  (146,d)::(208,0)::working c t sh r h

theorem vector_fit (H : Host c p f a) (ha : p.ℓ.Admits p.d) {s l : Nat}
    (hr : r < c.queries) (hh : h < 16) (hs : s < c.splits) (hl : l < 32) :
    row_base c r h + (2048*c.queries*s+4*l)*4 < 2^64 := by
  have bound := Call.vector_bound hr hh (show 4*l < 128 by omega) hs
  have fit := Prepare.fits H ha (b:=c.vector r h (4*l) s) .part (by omega)
  rwa [← vector_address c r h l s] at fit

private theorem i64_small {x : Nat} (hx : x ≤ 1024) : toInt 64 x = x := by
  unfold toInt
  rw [Nat.mod_eq_of_lt (by omega),if_pos (by omega)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem vector_stage (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (code : OfText e combine.line 567 W) (hb : b < c.batch) (ht : t < 256)
    (span : start+7 < 16*c.nq b) (room : sh+17536 ≤ 2^32)
    (next : let u := start+t/32
      let h := u/c.nq b
      let r := c.q b+u%c.nq b
      h < 16 → r < c.queries → Walk e n 221 m (before_first c t sh d r h) tail) :
    Walk e (n+35) 186 m (before_vectors c b t sh d start) tail := by
  let u := start+t/32
  let h := u/c.nq b
  let i := u%c.nq b
  let r := c.q b+i
  have hu : u < 16*c.nq b := by unfold u; omega
  obtain ⟨pos,nn⟩ := H.nq_bounds hb
  have hh : h < 16 := (Nat.div_lt_iff_lt_mul pos).mpr hu
  have hi : i < c.nq b := Nat.mod_lt _ pos
  have hr : r < c.queries := by
    have end_ : c.q (b+1) ≤ c.queries := (H.prefix_mono hb le_rfl).1
    unfold Call.nq at hi
    unfold r
    omega
  have qbound := H.queries_le
  have fit := vector_fit H ha hr hh (s:=0) (l:=0) (by have := H.splits_bounds; omega) (by decide)
  simp only [row_base,Nat.mul_zero,Nat.add_zero] at fit
  obtain ⟨warp,lane,col,interleave⟩ := lane_fields t ht
  let x := (AluOp.shl 32).apply [t,2]
  let y := (AluOp.shl 32).apply [t,4]
  let lo := (AluOp.and 32).apply [y,496]
  let high := (AluOp.shl 32).apply [t/32,9]
  rw [warp] at interleave
  refine Go.alu code rfl rfl rfl rfl rfl warp ?_
  refine Go.alu code rfl rfl rfl rfl rfl lane ?_
  refine Go.alu (ns:=[t,2]) (w:=x) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl col ?_
  refine Go.alu (ns:=[t,4]) (w:=y) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[y,496]) (w:=lo) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[t/32,9]) (w:=high) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl interleave ?_
  refine Go.alu (ns:=[sh,16*t]) (w:=sh+16*t) code rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (ns:=[sh+16*t,1152]) (w:=sh+16*t+1152) code rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (ns:=[start,t/32]) (w:=u) code rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by unfold u at hu; omega))) ?_
  have valid := div_ok (w:=32) (sg:=true) (x:=u) (y:=c.nq b) (by omega)
  have quotient : (AluOp.div 32 true).apply [u,c.nq b] = h :=
    (row_div pos nn hu ((gives_apply valid).2 rfl) ((gives_apply rfl).2 rfl)
      ((gives_apply rfl).2 rfl)).1
  have back : h*c.nq b ≤ u := Nat.div_mul_le_self _ _
  have cut : h*c.nq b+i = u := Nat.div_add_mod' _ _
  refine Go.alu code rfl rfl rfl rfl valid quotient ?_
  refine Go.alu (ns:=[h,c.nq b]) (w:=h*c.nq b) code rfl rfl rfl rfl rfl
    ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (ns:=[u,h*c.nq b]) (w:=i) code rfl rfl rfl rfl rfl
    ((a_sub_nat back (by omega)).trans (by omega)) ?_
  refine Go.alu (ns:=[0,7]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[i]) code rfl rfl rfl rfl rfl (cvt_s (by omega)) ?_
  refine Go.alu (ns:=[0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[h]) code rfl rfl rfl rfl rfl (cvt_s (by omega)) ?_
  refine Go.alu (ns:=[i,c.q b]) (w:=r) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add,Nat.add_comm i,Nat.mod_eq_of_lt (by unfold r at hr; omega)]
  refine Go.alu (ns:=[128,h,0]) (w:=128*h) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_mad,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  refine Go.alu (ns:=[r,2048,128*h]) (w:=128*h+r*2048) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_mad,Nat.add_comm,Nat.mod_eq_of_lt (by omega)]
  refine Go.alu (ns:=[128*h+r*2048,2]) (w:=(128*h+r*2048)*4) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by omega)]
  refine Go.alu (ns:=[c.base .part,(128*h+r*2048)*4]) (w:=row_base c r h) code rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt fit)) ?_
  refine Go.alu (ns:=[u,16*c.nq b]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)]
  refine Go.alu (ns:=[r,0xfffffffeffffffff]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_gtu,ind_zero (by omega)]
  refine Go.alu (ns:=[c.queries]) code rfl rfl rfl rfl rfl (cvt_s (by omega)) ?_
  refine Go.alu (ns:=[r,c.queries]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ges,i64_small (by omega),i64_small (by omega),ind_zero (by omega)]
  refine Go.alu (ns:=[16,h]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · simp only [AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,toInt_small (x:=16) (by decide),
      toInt_small (x:=h) (by omega),decide_eq_true_eq]
    split <;> omega
  iterate 4 refine Go.alu (ns:=[0xffffffff,h,0]) (w:=h) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[h,0]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_lts,toInt_small (by omega),toInt_small (by decide),ind_zero (by omega)]
  refine Go.alu (ns:=[4*(t%32)]) (w:=4*(t%32)) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_cvt]; omega
  refine Go.past (w:=0) code rfl rfl rfl rfl (Go.sel ?_ (next hh hr))
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine
