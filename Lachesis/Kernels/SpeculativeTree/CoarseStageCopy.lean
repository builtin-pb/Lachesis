import Kernels.SpeculativeTree.CoarseStageAddr
import Kernels.SpeculativeTree.CoarseStageBits
import Kernels.SpeculativeTree.FinalSharedAccess

/-! # One thread per active chunk, PCs 53–73 -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
include H ht ok

theorem copy (hc : t.2.2.val < (calls (t.1.val/3)).chunks)
    (P : T.Walk 0 55 53 0 (pointers (calls (t.1.val/3)) t) (opened (calls (t.1.val/3)) t)) :
    let x := calls (t.1.val/3)
    T.Walk 0 76 145 0 (common x t) (setup x t) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let c := t.2.2.val
  let i := slot x b 0 c
  let i' := slot x b 1 c
  let z := x.chunks-1-c
  have h := H.final_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
  have hu : c < 512 := lt_of_lt_of_le hc hx.width.2.2
  have hz : z < 512 := by have := hx.width.2.2; unfold z; omega
  have hi : i < x.size*x.chunks ∧ x.size*x.chunks ≤ 1024*512 := hx.slot_lt hb hc
  have e : i' = x.size*x.chunks+i := rfl
  have hs0 : i < x.length .sums := by change i < 2*1024*512; omega
  have hs1 : i' < x.length .sums := by change i' < 2*1024*512; omega
  have hv : i < x.length .valid := by change i < 1024*512; omega
  have a0 := H.addr_lt64 t .sums i hs0
  have a1 := H.addr_lt64 t .sums i' hs1
  have a2 := H.addr_lt64 t .valid i hv
  have h0 := plane_lt hx.chunks.2.2.2 b 0 (by decide) c
  have h1 := plane_lt hx.chunks.2.2.2 b 1 (by decide) c
  have h2 := plane_lt hx.chunks.2.2.2 b 2 (by decide) c
  have P := P.alu (ns:=[i,4]) h rfl rfl rfl rfl rfl (wide 4 (by omega) (by decide))
  have P := P.alu (ns:=[x.ptr .sums,4*i]) (w:=x.addr .sums i) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt a0)
  have P := H.load (t:=t) (a:=.sums) (i:=i) (v:=plane x b 0 c) P h rfl rfl
    (Loop.disp rfl a0) hs0 h0 (ok.copy hc 0 (by decide))
  have P := FinalShared.store (t:=t) (a:=1036+4*c) (v:=plane x b 0 c) P h rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega))
    (FinalShared.plane H (t:=t) ht (s:=0) (by decide) hu) h0 rfl
  have P := P.alu (ns:=[i',4]) h rfl rfl rfl rfl rfl (wide 4 (by omega) (by decide))
  have P := P.alu (ns:=[x.ptr .sums,4*i']) (w:=x.addr .sums i') h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt a1)
  have P := H.load (t:=t) (a:=.sums) (i:=i') (v:=plane x b 1 c) P h rfl rfl
    (Loop.disp rfl a1) hs1 h1 (ok.copy hc 1 (by decide))
  have P := FinalShared.store (t:=t) (a:=3084+4*c) (v:=plane x b 1 c) P h rfl rfl
    (disp32 (p:=3084+4*c) rfl (by omega) (by omega))
    (FinalShared.plane H (t:=t) ht (s:=1) (by decide) hu) h1 rfl
  have P := P.alu (ns:=[x.ptr .valid,4*i]) (w:=x.addr .valid i) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt a2)
  have P := H.load (t:=t) (a:=.valid) (i:=i) (v:=plane x b 2 c) P h rfl rfl
    (Loop.disp rfl a2) hv h2 (ok.copy hc 2 (by decide))
  have P := FinalShared.store (t:=t) (a:=5132+4*c) (v:=plane x b 2 c) P h rfl rfl
    (disp32 (p:=5132+4*c) rfl (by omega) (by omega))
    (FinalShared.plane H (t:=t) ht (s:=2) (by decide) hu) h2 rfl
  have P := P.alu (ns:=[5132+4*c,4096]) h rfl rfl rfl rfl rfl (a_add ..)
  have P := P.alu (ns:=[3084+4*c,4096]) h rfl rfl rfl rfl rfl (a_add ..)
  have P := P.alu (ns:=[i',1024]) h rfl rfl rfl rfl rfl (a_add ..)
  have P := P.alu (ns:=[1036+4*c,4096]) h rfl rfl rfl rfl rfl (a_add ..)
  have P := P.alu (ns:=[i,1024]) h rfl rfl rfl rfl rfl (a_add ..)
  have P := P.alu (ns:=[2^32-1,1]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have P := P.branch (w:=0) h rfl rfl rfl
  have P := P.alu (ns:=[z,3072]) (w:=1) h rfl rfl rfl rfl rfl
    (by rw [a_ltu]; exact ind_one (by omega))
  have P := P.branch (w:=1) h rfl rfl rfl
  have Q := P.keep (common x t) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  simp only [List.append_assoc,List.cons_append,List.nil_append] at Q
  dsimp only [setup]
  rw [ite_eq_left hc]
  exact Q

theorem arrive (start : T.state 0 = (S.prog.env t).start)
    (ha : (Chunk.path (calls (t.1.val/3)) t.2.1.val).accepted.length < 2^32) :
    let x := calls (t.1.val/3)
    T.Walk 0 (first x t) 145 0 (common x t) (setup x t) := by
  have P := metadata H (t:=t) ht ok start ha
  dsimp only at P ⊢
  by_cases hc : t.2.2.val < (calls (t.1.val/3)).chunks
  · rw [ite_eq_left hc] at P
    rw [first,ite_eq_left hc]
    exact copy H ht ok hc (prepare H ht hc P)
  · rw [ite_eq_right hc] at P
    rw [first,ite_eq_right hc,setup,ite_eq_right hc,List.append_nil]
    exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.CoarseStage
