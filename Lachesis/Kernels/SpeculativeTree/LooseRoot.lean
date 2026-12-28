import Kernels.SpeculativeTree.Loose

namespace Lachesis.SpeculativeTree.Loose
open Front Lachesis.Flow History

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {T : Unchecked (S:=S) t}

private theorem disp0 {a : Nat} (ha : a < 2^64) :
    some (ofInt 64 ((a : Int) + 0)) = some a := congrArg some (ofInt_add (by omega) ha)

include H
set_option maxHeartbeats 1500000 in
theorem start {k : Nat} (ht : t.1.val%3 = 0)
    (hb : request t < (calls (t.1.val/3)).size)
    (P : T.Walk k k 22 0 (walkBranch t (calls (t.1.val/3))) []) :
    Advances T (calls (t.1.val/3)) (request t) k := by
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
  obtain ⟨u,rr,p,R⟩ := History.arbitraryRead (x:=x) (y:=x.addr .coins row) p h rfl rfl rfl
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
  have G := (Confinement.one R (k+6)).append
    (Confinement.one (.write (a:=.path) (by simp) hd row) (k+10))
  by_cases low : x.depth < 2
  · rw [ind_one low,ite_eq_right (by decide)] at p
    exact ⟨k+15,_,_,_,by omega,p.keep (last x b 0 row (row*x.vocab))
      ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,G,.last hx.depth.1 hi32 hv⟩
  · rw [ind_zero low,ite_eq_left rfl] at p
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
    exact ⟨k+29,_,_,_,by omega,p.keep (parent x b 0 row (row*x.vocab) u 0)
      (by repeat' first | refine ⟨rfl,?_⟩ | trivial),G,.parent (by change 1 < x.depth; omega) hi32 hv⟩

end Lachesis.SpeculativeTree.Loose
