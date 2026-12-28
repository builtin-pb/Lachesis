import Kernels.SpeculativeTree.EntryWalk
import Kernels.SpeculativeTree.LoopSpec

/-! # Install the root before testing the depth limit

The first coin is fetched even at depth one. The root row computed from
the request number is the first path entry in either branch. -/

namespace Lachesis.SpeculativeTree.History
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 (Initial (S:=S) (calls (t.1.val/3)) t))}

private theorem disp0 {a : Nat} (ha : a < 2^64) :
    some (ofInt 64 ((a : Int) + 0)) = some a := congrArg some (ofInt_add (by omega) ha)

include H
set_option maxHeartbeats 1500000 in
theorem walk_path {k : Nat} (ht : t.1.val%3 = 0)
    (hb : request t < (calls (t.1.val/3)).size)
    (P : T.Walk k k 22 0 (walkBranch t (calls (t.1.val/3))) []) :
    let x := calls (t.1.val/3)
    let b := request t
    ∃ j rs, j ≤ k+30 ∧ T.Walk k j (if x.depth < 2 then 110 else 51) 0
      (if x.depth < 2 then afterLoop x b 0 0 else beforeLoop x b 0 0) rs ∧
      Effects (S:=S) x t rs [(Tensor.path, b*x.depth, x.row b 0)] := by
  let x := calls (t.1.val/3)
  let b := request t
  let row := x.row b 0
  let d := b*x.depth
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have hn := hx.sizes.2.2.1
  have hi : row < x.rows := Batch.row_lt hb hn
  have hi32 : row < 2^32 := Nat.lt_of_lt_of_le hi (hx.batch.2.trans (by decide))
  have hi64 : row < 2^64 := hi32.trans (by decide)
  have hv : row*x.vocab < 2^32 :=
    Nat.lt_of_le_of_lt ((Nat.mul_le_mul_right _ hi.le).trans hx.rows32) (by decide)
  obtain ⟨hd,hd32⟩ := hx.path_lt hb hx.depth.1 hn
  have ac := H.addr_lt64 t .coins row hi
  have ap := H.addr_lt64 t .path d hd
  have coin := H.input_word t.1 .coins row (by simp) hi
  rw [← hx.coins b hb 0 hn] at coin
  let rs := [(k+6, wordRead (S:=S) x t .coins row (.num (x.coin b 0))),
    (k+10, wordWrite (S:=S) x t .path d row)]
  have eff : Effects (S:=S) x t rs [(Tensor.path,d,row)] := by
    constructor
    · intro j r hr
      simp only [rs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl ⟨.coins,by simp,row,hi,x.coin b 0,coin.2,coin.1,rfl⟩
      · exact .inr ⟨.path,d,row,by simp,rfl⟩
    · intro a i v hm
      simp only [List.mem_singleton,Prod.mk.injEq] at hm
      obtain ⟨rfl,rfl,rfl⟩ := hm
      exact ⟨k+10, by simp [rs]⟩
  have p := P.alu (ns:=[x.nodes,b]) (w:=row) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm]; exact Nat.mod_eq_of_lt hi32)
  have p := p.alu (ns:=[row,x.vocab]) (w:=row*x.vocab) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mod_eq_of_lt hv])
  have p := p.alu (ns:=[row]) (w:=row) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt hi32,Nat.mod_eq_of_lt hi64])
  have p := p.alu (ns:=[x.ptr .coins]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[row,4]) (w:=4*row) h rfl rfl rfl rfl rfl
    (by rw [a_wide hi32 (by decide), Nat.mul_comm])
  have p := p.alu (ns:=[x.ptr .coins,4*row]) (w:=x.addr .coins row) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt ac)
  have p := H.load (t:=t) (a:=.coins) (i:=row) (v:=x.coin b 0) p h rfl rfl
    (disp0 ac) hi coin.2 (H.initial (t:=t) (a:=.coins) (i:=row) (by simp [InputView]) hi coin.2 coin.1)
  have p := p.alu (ns:=[x.depth,b]) (w:=d) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm]; exact Nat.mod_eq_of_lt hd32)
  have p := p.alu (ns:=[d,4]) (w:=4*d) h rfl rfl rfl rfl rfl
    (by rw [a_wide (show d < 2^32 from hd32) (by decide),Nat.mul_comm])
  have p := p.alu (ns:=[x.ptr .path,4*d]) (w:=x.addr .path d) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt ap)
  have p := H.store (t:=t) (a:=.path) (i:=d) (v:=row) p h rfl rfl (disp0 ap) hd hi32 rfl
  have p := p.alu (ns:=[x.depth,2]) (w:=ind (x.depth < 2)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt hx.depth.2.1]; rfl)
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[row]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.branch (w:=ind (x.depth < 2)) h rfl rfl rfl
  dsimp only
  by_cases low : x.depth < 2
  · rw [ite_eq_left low,ite_eq_left low]
    rw [ind_one low,ite_eq_right (by decide)] at p
    exact ⟨k+15,rs,by omega,p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,eff⟩
  · rw [ite_eq_right low,ite_eq_right low]
    rw [ind_zero low,ite_eq_left rfl] at p
    have rows32 := hx.batch.2.trans_lt (show 1024 < 2^32 by decide)
    have cells32 := hx.rows32.trans_lt (show 2^31 < 2^32 by decide)
    have p := p.alu (ns:=[x.nodes,x.size]) (w:=x.rows) h rfl rfl rfl rfl rfl
      (by rw [a_mul,Nat.mul_comm]; exact Nat.mod_eq_of_lt rows32)
    have p := p.alu (ns:=[x.rows,x.vocab]) (w:=x.rows*x.vocab) h rfl rfl rfl rfl rfl
      (by rw [a_mul]; exact Nat.mod_eq_of_lt cells32)
    have p := p.alu (ns:=[x.rows*x.vocab]) (w:=x.rows*x.vocab) h rfl rfl rfl rfl rfl
      (by rw [a_cvt,Nat.mod_eq_of_lt cells32,Nat.mod_eq_of_lt (cells32.trans (by decide : 2^32 < 2^64))])
    have p := p.alu (ns:=[x.ptr .child]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[x.ptr .candidate]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[x.ptr .target]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[x.ptr .draft]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[x.ptr .sibling]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[x.ptr .predict]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[1]) h rfl rfl rfl rfl rfl (a_mov _)
    have p := p.alu (ns:=[row]) h rfl rfl rfl rfl rfl (a_mov _)
    exact ⟨k+29,rs,by omega,p.keep _
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,eff⟩

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.walk_path
