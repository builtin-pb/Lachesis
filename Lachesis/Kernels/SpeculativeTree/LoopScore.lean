import Kernels.SpeculativeTree.LoopCore

/-! PC 59–67. A child's label selects the column, but the parent
still supplies the row. Keep the sibling offset and cell index for the rejection path. -/

namespace Lachesis.SpeculativeTree.History
open Front Flow Loop

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 (Initial (S:=S) (calls (t.1.val/3)) t))}
  {b p j i a k : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

include H

theorem loop_score (ht : t.1.val%3 = 0)
    (hb : b < (calls (t.1.val/3)).size) (hp : p < (calls (t.1.val/3)).nodes)
    (hi : i ∈ ((calls (t.1.val/3)).tree b).children p)
    (P : T.Walk k k 59 0 (scan (calls (t.1.val/3)) b p j i a) []) :
    let x := calls (t.1.val/3)
    ∃ rs, T.Walk k (k+9) 68 0 (loaded x b p j i a) rs ∧ Effects (S:=S) x t rs [] := by
  let x := calls (t.1.val/3)
  let z := (x.tree b).token i
  let q := (x.tree b).prob p z
  let r := x.row b i
  let base := x.row b p * x.vocab
  let cell := x.cell b p z
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  obtain ⟨rank,hr⟩ := (hx.trees b hb).acyclic
  obtain ⟨_,hin,_,hz⟩ := hr p hp i hi
  have hrow : r < x.rows := Batch.row_lt hb hin
  have h32 : r < 2^32 := hrow.trans_le (hx.batch.2.trans (by decide))
  have h64 : r < 2^64 := h32.trans (by decide)
  have hc : cell < x.rows * x.vocab := Batch.cell_lt hb hp hz
  have hc32 : cell < 2^32 := hc.trans_le (hx.rows32.trans (by decide))
  have hc64 : cell < 2^64 := hc32.trans (by decide)
  have hb32 : base < 2^32 := (Nat.le_add_right base z).trans_lt hc32
  have hz64 : z < 2^64 := hz.trans_le (hx.chunks.2.2.2.trans (by decide))
  have hlabel := hx.labels b hb p hp i hi
  have hprob := H.input_word t.1 .target cell (by simp) hc
  rw [← hx.target b hb p hp z hz] at hprob
  have ha := H.addr_lt64 t .candidate r hrow
  have ha' := H.addr_lt64 t .target cell hc
  have P := P.alu (ns:=[i,x.row b 0]) (w:=r) h rfl rfl rfl rfl rfl (by
    rw [a_add, Nat.add_comm, show x.row b 0 + i = r by simp [r,Batch.row], Nat.mod_eq_of_lt h64])
  have P := P.alu (ns:=[r,3]) h rfl rfl rfl rfl rfl (shift3 h32)
  have P := P.alu (ns:=[x.ptr .candidate,8*r]) (w:=x.addr .candidate r) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt ha)
  have P := H.load (t:=t) (a:=.candidate) (i:=r) (v:=z) P h rfl rfl (disp rfl ha)
    hrow hz64 (H.initial (t:=t) (a:=.candidate) (i:=r) (by simp [InputView]) hrow hz64 hlabel)
  have P := P.alu (ns:=[base]) (w:=base) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt hb32,Nat.mod_eq_of_lt (by omega)])
  have P := P.alu (ns:=[z,base]) (w:=cell) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.add_comm]; exact Nat.mod_eq_of_lt hc64)
  have P := P.alu (ns:=[cell,2]) h rfl rfl rfl rfl rfl (shift2 hc32)
  have P := P.alu (ns:=[x.ptr .target,4*cell]) (w:=x.addr .target cell) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt ha')
  have P := H.load (t:=t) (a:=.target) (i:=cell) (v:=q) P h rfl rfl (disp rfl ha')
    hc hprob.2 (H.initial (t:=t) (a:=.target) (i:=cell) (by simp [InputView]) hc hprob.2 hprob.1)
  refine ⟨_,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
  exact (Effects.read (S:=S) (x:=x) (t:=t) (a:=.candidate) (i:=r) (v:=z) (by simp)
    hrow hz64 hlabel (k+3)).append (Effects.read (a:=.target) (i:=cell) (v:=q) (by simp)
      hc hprob.2 hprob.1 (k+8))

end Lachesis.SpeculativeTree.History
