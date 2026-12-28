import Kernels.SpeculativeTree.ChunkPrologue
import Kernels.SpeculativeTree.ChunkRead

/-! # PC 43 sees the input vector, padded by whole groups of four

At the depth cap the draft vector is not fetched. The acyclicity part
of the contract ensures no rejection at that final row. -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {T : LaneTrack (calls (t.1.val/3)) t}

def inputWord (x : Batch) (t : S.Thread) (a : Tensor) (j : Nat) : Nat :=
  let z := base (chunk x t) t.2.2.val
  if z < x.vocab then token x (batch x t) a (z+j) else 0

def loaded (x : Batch) (t : S.Thread) : Regs :=
  let v := inputWord x t .target
  let r := inputWord x t .draft
  [(21,v 0),(26,v 1),(27,v 2),(28,v 3),(22,r 0),(23,r 1),(24,r 2),(25,r 3)] ++ inputs x t

private theorem disp0 {a : Nat} (ha : a < 2^64) :
    some (ofInt 64 ((a : Int) + 0)) = some a := congrArg some (ofInt_add (by omega) ha)

include H ht

set_option maxHeartbeats 1500000 in
theorem vector_load (start : T.state 0 = (S.prog.env t).start) :
    let x := calls (t.1.val/3)
    T.Walk 0 (at43 x t) 43 0 (loaded x t) (headEvents t ++ vectorEvents x t) := by
  intro x
  have p := vector_start H ht (T:=T) start (arg_ok H ht)
  dsimp only at p
  have h := H.chunk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  obtain ⟨hb,hc,hu⟩ := bounds H ht
  let b := batch x t
  let c := chunk x t
  let u := t.2.2.val
  let z := base c u
  by_cases active : base (chunk x t) t.2.2.val < x.vocab
  case neg =>
    simp only [at43,loaded,inputWord,vectorEvents,ite_eq_right active,List.append_nil]
    rw [ite_eq_right active] at p
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [ite_eq_left active] at p
  let a := (path x b).accepted.length
  let off := row x b*x.vocab
  let i := arrayIndex x b c u
  have bound : b < 1024 := hb.trans_le hx.sizes.2.1
  have hb32 : 3*b < 2^32 := by omega
  have ha32 : a < 2^32 := ((path_info hx hb).2.1.trans (Nat.sub_le _ _)).trans_lt hx.depth.2.1
  have hf32 : off < 2^32 := off_lt hx hb
  have hz32 : z < 2^32 := active.trans_le (hx.chunks.2.2.2.trans (by decide))
  have hi64 : i < 2^64 := by change off+z < _; omega
  have hi4 : i*4 < 2^64 := by change (off+z)*4 < _; omega
  have im := meta_lt H ht 0 (by decide)
  have im' := meta_lt H ht 1 (by decide)
  have am := H.addr_lt64 t .metadata (3*b) im
  have am' := H.addr_lt64 t .metadata (3*b+1) im'
  have ai (a : Tensor) (ha : a = .target ∨ a = .draft) : i < x.length a :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (index_lt hx hb hc hu active ha)
  have atgt := H.addr_lt64 t .target i (ai _ (.inl rfl))
  have adrf := H.addr_lt64 t .draft i (ai _ (.inr rfl))
  have p := p.alu (ns:=[b,3]) (w:=3*b) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm]; exact Nat.mod_eq_of_lt hb32)
  have p := p.alu (ns:=[3*b,8]) (w:=8*(3*b)) h rfl rfl rfl rfl rfl
    (by rw [a_wide hb32 (by decide),Nat.mul_comm (3*b) 8])
  have p := p.alu (ns:=[x.ptr .metadata,8*(3*b)]) (w:=x.addr .metadata (3*b)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt am)
  have disp : some (ofInt 64 (↑(x.addr .metadata (3*b)) + 8)) =
      some (x.addr .metadata (3*b+1)) := by
    exact congrArg some (ofInt_add (by simp only [Batch.addr,Tensor.width]; omega) am')
  have p := FinalShared.metadata H (t:=t) (i:=3*b+1) (v:=a) p h rfl rfl disp im' ha32
    (meta_ok H ht 1 (by decide) active)
  have p := p.alu (ns:=[x.depth,4294967295]) (w:=x.depth-1) h rfl rfl rfl rfl rfl
    (by rw [a_add]; have := hx.depth;omega)
  have p := p.alu (ns:=[x.depth-1,a]) (w:=ind (x.depth-1=a)) h rfl rfl rfl rfl rfl
    (by rw [a_eq,Nat.mod_eq_of_lt (show x.depth-1 < 2^32 by have := hx.depth;omega),
      Nat.mod_eq_of_lt ha32])
  have p := FinalShared.metadata H (t:=t) (i:=3*b) (v:=off) p h rfl rfl (disp0 am) im hf32
    (meta_ok H ht 0 (by decide) active)

  have p := p.alu (ns:=[x.ptr .target]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[z]) (w:=z) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt hz32,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns:=[off,z]) (w:=i) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hi64)
  have p := p.alu (ns:=[i,2]) (w:=4*i) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=4) rfl,Nat.mod_eq_of_lt hi4,Nat.mul_comm])
  have p := p.alu (ns:=[x.ptr .target,4*i]) (w:=x.addr .target i) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt atgt)
  have p := loadFour H ht (a:=.target) (.inl rfl) active p rfl rfl (disp0 atgt)
  have p := p.branch (w:=ind (x.depth-1=a)) h rfl rfl rfl
  by_cases cap : x.depth-1 = (path x (batch x t)).accepted.length
  · rw [ind_one cap,ite_eq_right (by decide : ¬ (1:Nat) = 0)] at p
    have zer : ∀ z, token x (batch x t) .draft z = 0 := draft_zero hx hb cap
    simp only [at43,loaded,inputWord,vectorEvents,ite_eq_left active,ite_eq_left cap,zer]
    simp only [List.append_assoc] at p
    refine p.keep _ ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ind_zero cap,ite_eq_left rfl] at p
    have p := p.alu (ns:=[x.ptr .draft]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[x.ptr .draft,4*i]) (w:=x.addr .draft i) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt adrf)
    have p := loadFour H ht (a:=.draft) (.inr rfl) active p rfl rfl (disp0 adrf)
    simp only [at43,loaded,inputWord,vectorEvents,ite_eq_left active,ite_eq_right cap]
    simp only [List.append_assoc] at p
    refine p.keep _ ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Chunk
