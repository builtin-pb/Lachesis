import Kernels.SpeculativeTree.LooseStore
namespace Lachesis.SpeculativeTree.Loose
open Front Lachesis.Flow

variable {S : Launches} {t : S.Thread} {T : Unchecked (S:=S) t}
  {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
  {b j r s k i a c o z d q : Nat}

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
include H

/-- The only path store inside the loop is indexed by a counter.
While the tree is unknown, the mathematical index may wrap but the
low word stays within the allocated length. -/
theorem accept (ht : t.1.val%3 = 0) (hb : b < (calls (t.1.val/3)).size)
    (hd : j+1 < (calls (t.1.val/3)).depth) (hr : r < 2^32)
    (P : T.Walk k k 76 0 (scores (calls (t.1.val/3)) b j r s c i a o z d q) []) :
    Advances T (calls (t.1.val/3)) b k := by
  let x := calls (t.1.val/3)
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have hd' := hx.depth.2.1
  change j+1 < x.depth at hd
  have hj := hd.trans hd'
  have hj' : j+2 < 2^32 := by omega
  obtain ⟨l,rs,u,hk,W,F⟩ := predict H ht hr P
  let slot := (j+1+b*x.depth)%2^32
  have slot32 : slot < 2^32 := Nat.mod_lt _ (by decide)
  have live : slot < x.length .path := by
    have lt := Nat.mul_le_mul_right x.depth hb
    rw [Nat.succ_mul] at lt
    change slot < x.size*x.depth
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by rw [Nat.add_comm]; exact (Nat.add_lt_add_left hd _).trans_le lt)
  let v := (x.row b 0+i%2^64%2^32)%2^32
  let y := v*x.vocab%2^32
  have hv : v < 2^32 := Nat.mod_lt _ (by decide)
  have hy : y < 2^32 := Nat.mod_lt _ (by decide)
  have pos := H.addr_lt64 t .path slot live
  have W := W.alu (ns:=[j,1]) (w:=j+1) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hj)
  have W := W.alu (ns:=[j+1,b*x.depth]) (w:=slot) h rfl rfl rfl rfl rfl (a_add _ _)
  have W := W.alu (ns:=[slot,4]) (w:=4*slot) h rfl rfl rfl rfl rfl
    (by rw [a_wide slot32 (by decide),Nat.mul_comm])
  have W := W.alu (ns:=[x.ptr .path,4*slot]) (w:=x.addr .path slot) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt pos)
  have W := H.store (a:=.path) (i:=slot) (v:=v) W h rfl rfl (Loop.disp rfl pos) live hv rfl
  have G := F.append (Confinement.one (.write (a:=.path) (by simp) live v) (l+4))
  have W := W.alu (ns:=[v,x.vocab]) (w:=y) h rfl rfl rfl rfl rfl (a_mul _ _)
  have W := W.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have W := W.alu (ns:=[1]) h rfl rfl rfl rfl rfl (a_mov _)
  have W := W.alu (ns:=[i]) h rfl rfl rfl rfl rfl (a_mov _)
  have W := W.alu (ns:=[v]) h rfl rfl rfl rfl rfl (a_mov _)
  have W := W.jump h rfl rfl
  have W := W.alu (ns:=[j+1,1]) (w:=j+2) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hj')
  have W := W.alu (ns:=[j+2,x.depth]) (w:=ind (j+2 < x.depth)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt hj',Nat.mod_eq_of_lt hd'])
  have W := W.alu (ns:=[1,ind (j+2 < x.depth)]) (w:=ind (j+2 < x.depth)) h rfl rfl rfl rfl rfl
    (by unfold ind;split <;> rfl)
  have W := W.branch (w:=ind (j+2 < x.depth)) h rfl rfl rfl
  by_cases more : j+2 < x.depth
  · rw [ind_one more,ite_eq_right (by decide : (1:Nat) ≠ 0)] at W
    exact ⟨l+15,_,_,_,by omega,W.keep (parent x b (j+1) v y u i)
      (by repeat' first | refine ⟨rfl,?_⟩ | trivial),G,.parent more hv hy⟩
  · rw [ind_zero more,ite_eq_left rfl] at W
    exact ⟨l+15,_,_,_,by omega,W.keep (last x b (j+1) v y)
      (by repeat' first | refine ⟨rfl,?_⟩ | trivial),G,.last hd hv hy⟩

end Lachesis.SpeculativeTree.Loose
