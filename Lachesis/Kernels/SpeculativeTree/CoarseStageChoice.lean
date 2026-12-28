import Kernels.SpeculativeTree.CoarseStageRemainder

/-! # Scale the final coin and test a chunk, PCs 253–274 -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
open Lachesis.Float (f32)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow) (lead : t.2.2.val = 0)
    {k j c y : Nat} {rs : List (Nat × Record)}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def candidate (x : Batch) (t : S.Thread) (y c index : Nat) : Regs :=
  [(203,y),(204,best x t.2.1.val c),(205,pref x t.2.1.val c),(206,index),(207,c)] ++ common x t

def looked (x : Batch) (t : S.Thread) (y c : Nat) : Regs :=
  (208,4*c)::(212,pref x t.2.1.val (c+1))::candidate x t y c c

include H ht ok lead

theorem coin (P : T.Walk j j 253 1 (totalRegs (calls (t.1.val/3)) t) []) :
    let x := calls (t.1.val/3)
    let b := t.2.1.val
    ∃ y < 2^32, f32.ex false y = f32.ex false (scaled x b) ∧
      T.Walk j (j+14) 267 1 (candidate x t y 0 (2^32-1))
        (argEvents (S:=S) t.1 1 j 1 ++
          [(j+5,wordRead (S:=S) x t .finalCoin b (.num (x.coin b x.nodes)))]) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let m := x.chunks
  let v := x.coin b x.nodes
  have h := H.final_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have hm : 32 ≤ m ∧ m ≤ 512 := ⟨hx.chunks.1,hx.width.2.2⟩
  have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
  have hb' := hb.trans_le hx.sizes.2.1
  have ha := H.addr_lt64 t .finalCoin b hb
  have hv : v < 2^32 := by
    unfold v
    rw [hx.finalCoin b hb]
    exact (H.input_word t.1 .finalCoin b (by simp) hb).2
  have P := H.args P h (a:=1) (r:=197) (l:=1) (by decide)
    (by rw [H.final_program ht]; exact finalText.at253) ok.params
  simp only [argRegs,KLaunch.arg,(H.final_shape ht).2.2.2] at P
  have P := P.alu (ns:=[m,0]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_eq]; exact ind_zero (by omega))
  have P := P.alu (ns:=[x.ptr .finalCoin]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[b,4]) h rfl rfl rfl rfl rfl (wide 4 (by omega) (by decide))
  have P := P.alu (ns:=[x.ptr .finalCoin,4*b]) (w:=x.addr .finalCoin b) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt ha)
  have P := H.load (t:=t) (a:=.finalCoin) (i:=b) (v:=v) P h rfl rfl
    (Loop.disp rfl ha) hb hv (ok.coin lead)
  obtain ⟨w,hw,P⟩ := P.any (ns:=[pref x b m,v]) h rfl rfl rfl rfl
    (AluOp.exists_gives_f32 .mul .rn false false _)
  have P := P.alu (ns:=[2^32-1]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[2^32-1]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=0) h rfl rfl rfl
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[2^32-1]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  exact ⟨w,AluOp.gives_f32_lt hw,Loop.ex_fp hw rfl rfl,
    P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem choose (hy : f32.ex false y = f32.ex false (scaled (calls (t.1.val/3)) t.2.1.val))
    (hc : c < (calls (t.1.val/3)).chunks)
    (P : T.Walk k j 267 1 (candidate (calls (t.1.val/3)) t y c (2^32-1)) rs) :
    let x := calls (t.1.val/3)
    T.Walk k (j+8) (if test x t.2.1.val c then 287 else 275) 1 (looked x t y c)
      (rs ++ [(j+3,fetched x t 1 c)]) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  have h := H.final_text (t:=t) ht
  have h' := hc.trans_le (H.inputs t.1).width.2.2
  have P := P.alu (ns:=[c,2]) h rfl rfl rfl rfl rfl (shift (by omega))
  have P := P.alu (ns:=[3084]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[3084,4*c]) (w:=3084+4*c) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have P := loadAdd H (t:=t) ht ok lead (s:=1) (c:=c) (p:=205) (d:=212) (l:=211)
    (a:=.disp 210 32 0) P rfl rfl rfl
    (disp32 (p:=3084+4*c) rfl (by omega) (by omega)) rfl (by decide) hc
  have P := P.alu (ns:=[pref x b (c+1),y]) h rfl rfl rfl rfl rfl (threshold hy c)
  have P := P.alu (ns:=[c]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=if test x b c then 1 else 0) h rfl rfl rfl
  have Q := P.keep (looked x t y c)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change T.Walk k (j+8) (if test x b c then 287 else 275) 1 _ _
  cases e : test x b c <;> rw [e] at Q <;> exact Q

end Lachesis.SpeculativeTree.CoarseStage
