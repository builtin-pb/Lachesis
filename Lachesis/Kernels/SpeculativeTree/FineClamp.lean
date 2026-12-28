import Kernels.SpeculativeTree.FineLocal

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base row path weights)
open FinalShared (dynName scalarName read)
open CoarseStage (best pref)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

include H

theorem local_words (ht : t.1.val%3 = 2) (hc : c < (calls (t.1.val/3)).chunks)
    (hy : y < 2^32) (ok : ScalarReads (S:=S) (calls (t.1.val/3)) t c y allow)
    (p : T.Walk j j 325 2 (at325 (calls (t.1.val/3)) t c) []) :
    let x := calls (t.1.val/3)
    T.Walk j (j+38) 363 2 (at363 x t c y) (scalarEvents x t c y j) := by
  intro x
  let u := t.2.2.val
  let b := t.2.1.val
  let z := base c u
  let r := weights x b
  have hr : ∀ i, r i ≤ 0x7f800000 := Chunk.residual_le _ _ _
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have h := H.final_text (t:=t) ht
  have hv : x.vocab ≤ 2097152 := (H.inputs t.1).chunks.2.2.2
  have hz (i : Nat) (hi : i < 4) : z+i < 2^32 := by
    have hl : z+3 < 2^32 := ((H.inputs t.1).vector_lt hc hu).1
    omega
  have cmp (i : Nat) (hi : i < 4) :
      (AluOp.setp .lt 32 false).apply [z+i,x.vocab] = ind (z+i < x.vocab) := by
    rw [a_ltu,Nat.mod_eq_of_lt (hz _ hi),Nat.mod_eq_of_lt (by omega : x.vocab < 2^32)]
  have diff (i : Nat) (hi : i < 4) :
      fp (.pick true false 2) (fp .sub (raw x b c u .target i) (raw x b c u .draft i)) 0 =
        r (z+i) := by
    by_cases he : z < x.vocab
    · have hl : z+3 < x.vocab := ((H.inputs t.1).vector_lt hc hu).2 he
      unfold raw
      rw [ite_eq_left he,ite_eq_left he]
      exact Chunk.residual_word (x:=x) (z:=z+i) (by omega) b
    · have hl : ¬z+i < x.vocab := by omega
      unfold raw r weights residual
      rw [ite_eq_right he,ite_eq_right he,ite_eq_right hl]
      rfl
  have p := p.alu (ns:=[z,x.vocab]) h rfl rfl rfl rfl rfl (cmp 0 (by decide))
  obtain ⟨_,p⟩ := Chunk.difference p h rfl rfl rfl rfl (diff 0 (by decide))
  obtain ⟨_,p⟩ := Chunk.difference p h rfl rfl rfl rfl (diff 1 (by decide))
  obtain ⟨_,p⟩ := Chunk.difference p h rfl rfl rfl rfl (diff 2 (by decide))
  obtain ⟨_,p⟩ := Chunk.difference p h rfl rfl rfl rfl (diff 3 (by decide))
  have hp : pref x b c < 2^32 := (CoarseStage.pref_le x b c).trans_lt (by decide)
  have hs : best x b c < 2^32 := by have := best_cases x b c; omega
  have p := FinalShared.load p h rfl rfl rfl
    (FinalShared.scalar H ht (s:=1) (by decide)) hp ok.prefixWord
  have mem : (S.prog.env t).elems (.sp .shared) 4 1 9236 =
      some [FinalShared.bytes t dynName 2052] :=
    FinalShared.dynamic H ht (o:=2052) (k:=4) (u:=1) (by decide) (by decide) rfl rfl
  have p := FinalShared.load p h rfl rfl rfl mem hs ok.previous
  have p := p.alu (ns:=[7184]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := FinalShared.load p h rfl rfl rfl
    (FinalShared.scalar H ht (s:=0) (by decide)) hy ok.threshold
  have p := p.alu (ns:=[r z,0]) h rfl rfl rfl rfl rfl (Chunk.positive _)
  have p := p.alu (ns:=[r z,0,ind (below 0 (r z))]) h rfl rfl rfl rfl rfl (Chunk.keep_positive (hr z))
  have p := p.alu (ns:=[ind (below 0 (r (z))),ind (z < x.vocab)]) h rfl rfl rfl rfl rfl
    (candidate (x:=x) (b:=b) (z:=z))
  have p := p.alu (ns:=[r (z+1),0]) h rfl rfl rfl rfl rfl (Chunk.positive _)
  have p := Chunk.pick_again p h rfl rfl rfl (hr (z+1))
  have p := p.alu (ns:=[z,1]) (w:=z+1) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (hz 1 (by decide))])
  have p := p.alu (ns:=[z+1,x.vocab]) h rfl rfl rfl rfl rfl (cmp 1 (by decide))
  have p := p.alu (ns:=[ind (below 0 (r (z+1))),ind (z+1 < x.vocab)]) h rfl rfl rfl rfl rfl
    (candidate (x:=x) (b:=b) (z:=z+1))
  have p := p.alu (ns:=[r (z+2),0]) h rfl rfl rfl rfl rfl (Chunk.positive _)
  have p := Chunk.pick_again p h rfl rfl rfl (hr (z+2))
  have p := p.alu (ns:=[z,2]) (w:=z+2) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (hz 2 (by decide))])
  have p := p.alu (ns:=[z+2,x.vocab]) h rfl rfl rfl rfl rfl (cmp 2 (by decide))
  have p := p.alu (ns:=[ind (below 0 (r (z+2))),ind (z+2 < x.vocab)]) h rfl rfl rfl rfl rfl
    (candidate (x:=x) (b:=b) (z:=z+2))
  have p := p.alu (ns:=[r (z+3),0]) h rfl rfl rfl rfl rfl (Chunk.positive _)
  have p := Chunk.pick_again p h rfl rfl rfl (hr (z+3))
  have p := p.alu (ns:=[z,3]) (w:=z+3) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (hz 3 (by decide))])
  have p := p.alu (ns:=[z+3,x.vocab]) h rfl rfl rfl rfl rfl (cmp 3 (by decide))
  have p := p.alu (ns:=[ind (below 0 (r (z+3))),ind (z+3 < x.vocab)]) h rfl rfl rfl rfl rfl
    (candidate (x:=x) (b:=b) (z:=z+3))
  have p := Chunk.add_step p h rfl rfl rfl (hr z) (hr (z+1))
  have p := Chunk.add_step p h rfl rfl rfl (hr (z+2)) (hr (z+3))
  have p := Chunk.add_step p h rfl rfl rfl (Chunk.balanced_le hr 1 z) (Chunk.balanced_le hr 1 (z+2))
  have p := p.alu (ns:=[u%32]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[1]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[31]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[4294967295]) h rfl rfl rfl rfl rfl (a_mov _)
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
