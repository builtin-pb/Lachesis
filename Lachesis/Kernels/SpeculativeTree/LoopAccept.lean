import Kernels.SpeculativeTree.LoopCore

/-! PCs 76–96 and the continue test. On acceptance the child supplies
the next coin, the next probability row and the next path entry. The
prediction is written at the old parent row. -/

namespace Lachesis.SpeculativeTree.History
open Front Flow Loop

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 (Initial (S:=S) (calls (t.1.val/3)) t))}
  {b p j i a k : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

include H

theorem loop_accept (ht : t.1.val%3 = 0)
    (hb : b < (calls (t.1.val/3)).size) (hp : p < (calls (t.1.val/3)).nodes)
    (hi : i ∈ ((calls (t.1.val/3)).tree b).children p)
    (hd : j+1 < (calls (t.1.val/3)).depth) (hn : j+1 < (calls (t.1.val/3)).nodes)
    (P : T.Walk k k 76 0 (loaded (calls (t.1.val/3)) b p j i a) []) :
    let x := calls (t.1.val/3)
    ∃ rs, T.Walk k (k+25) (if j+2 < x.depth then 51 else 110) 0
      (beforeLoop x b i (j+1)) rs ∧
      Effects (S:=S) x t rs [(Tensor.predict,x.row b p,(x.tree b).token i),
        (Tensor.path,b*x.depth+j+1,x.row b i)] := by
  let x := calls (t.1.val/3)
  let r := x.row b i
  let r₀ := x.row b 0
  let r' := x.row b p
  let z := (x.tree b).token i
  let slot := b*x.depth+j+1
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  obtain ⟨rank,hr⟩ := (hx.trees b hb).acyclic
  obtain ⟨_,hin,_,hz⟩ := hr p hp i hi
  have hr₀ : r₀ < x.rows := Batch.row_lt hb hx.sizes.2.2.1
  have hrow : r < x.rows := Batch.row_lt hb hin
  have hrow' : r' < x.rows := Batch.row_lt hb hp
  have hbnd := hx.batch.2
  have hd' := hx.depth.2.1
  have hn' := hx.sizes.2.2.2
  have hi32 : i < 2^32 := by omega
  have hr32 : r < 2^32 := by omega
  have hr'32 : r' < 2^32 := by omega
  have hv : r*x.vocab < 2^32 :=
    Nat.lt_of_le_of_lt ((Nat.mul_le_mul_right _ hrow.le).trans hx.rows32) (by decide)
  have hz32 : z < 2^32 := hz.trans_le (hx.chunks.2.2.2.trans (by decide))
  have hslot : slot < x.size*x.depth ∧ slot < 2^32 := by
    simpa only [slot,Nat.add_assoc] using hx.path_lt hb hd hn
  have hj32 : j+1 < 2^32 := hd.trans hd'
  have hj'32 : j+2 < 2^32 := Nat.lt_of_le_of_lt hd hd'
  have ac := H.addr_lt64 t .coins r hrow
  have ay := H.addr_lt64 t .predict r' hrow'
  have ap := H.addr_lt64 t .path slot hslot.1
  have coin := H.input_word t.1 .coins r (by simp) hrow
  rw [← hx.coins b hb i hin] at coin
  have hradd : r₀ + i = r := by simp [r₀,r,Batch.row]
  have P := P.alu (ns:=[i]) (w:=i) h rfl rfl rfl rfl rfl (by
    rw [a_cvt,Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt hi32])
  have P := P.alu (ns:=[r₀,i]) (w:=r) h rfl rfl rfl rfl rfl
    (by rw [a_add,hradd,Nat.mod_eq_of_lt hr32])
  have P := P.alu (ns:=[i,2]) h rfl rfl rfl rfl rfl (shift2 hi32)
  have P := P.alu (ns:=[x.addr .coins r₀,4*i]) (w:=x.addr .coins r)
    h rfl rfl rfl rfl rfl (by
      rw [a_add,show x.addr .coins r₀ + 4*i = x.addr .coins r by
        change x.ptr .coins + 4*r₀ + 4*i = x.ptr .coins + 4*r
        omega,Nat.mod_eq_of_lt ac])
  have P := H.load (t:=t) (a:=.coins) (i:=r) (v:=x.coin b i) P h rfl rfl (disp rfl ac)
    hrow coin.2 (H.initial (t:=t) (a:=.coins) (i:=r) (by simp [InputView]) hrow coin.2 coin.1)
  have P := P.alu (ns:=[r',x.rows]) (w:=0) h rfl rfl rfl rfl rfl (by
    rw [a_geu,Nat.mod_eq_of_lt hr'32,Nat.mod_eq_of_lt (show x.rows < 2^32 by omega),
      ind_zero hrow'.not_ge])
  have P := P.branch (w:=0) h rfl rfl rfl
  have P := P.alu (ns:=[r',4]) (w:=4*r') h rfl rfl rfl rfl rfl (by
    rw [a_wide hr'32 (by decide),Nat.mul_comm])
  have P := P.alu (ns:=[x.ptr .predict,4*r']) (w:=x.addr .predict r')
    h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt ay)
  have P := H.store (t:=t) (a:=.predict) (i:=r') (v:=z) P h rfl rfl (disp rfl ay)
    hrow' hz32 rfl
  have P := P.alu (ns:=[j,1]) (w:=j+1) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hj32)
  have P := P.alu (ns:=[j+1,b*x.depth]) (w:=slot) h rfl rfl rfl rfl rfl (by
    rw [a_add,Nat.add_comm,← Nat.add_assoc]; exact Nat.mod_eq_of_lt hslot.2)
  have P := P.alu (ns:=[slot,4]) (w:=4*slot) h rfl rfl rfl rfl rfl (by
    rw [a_wide hslot.2 (by decide),Nat.mul_comm])
  have P := P.alu (ns:=[x.ptr .path,4*slot]) (w:=x.addr .path slot)
    h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt ap)
  have P := H.store (t:=t) (a:=.path) (i:=slot) (v:=r) P h rfl rfl (disp rfl ap)
    hslot.1 hr32 rfl
  have P := P.alu (ns:=[r,x.vocab]) (w:=r*x.vocab) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hv)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[1]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[i]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[r]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.jump h rfl rfl
  have P := P.alu (ns:=[j+1,1]) (w:=j+2) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hj'32)
  have P := P.alu (ns:=[j+2,x.depth]) (w:=ind (j+2 < x.depth)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt hj'32,Nat.mod_eq_of_lt hd'])
  have P := P.alu (ns:=[1,ind (j+2 < x.depth)]) (w:=ind (j+2 < x.depth))
    h rfl rfl rfl rfl rfl (by unfold ind; split <;> rfl)
  have P := P.branch (w:=ind (j+2 < x.depth)) h rfl rfl rfl
  have P := P.keep (beforeLoop x b i (j+1)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have eff := ((Effects.read (S:=S) (x:=x) (t:=t) (a:=.coins) (i:=r) (v:=x.coin b i)
    (by simp) hrow coin.2 coin.1 (k+4)).append (Effects.write .predict r' z (k+9))).append
      (Effects.write .path slot r (k+14))
  refine ⟨_,?_,eff⟩
  by_cases yes : j+2 < x.depth
  · rw [ind_one yes,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    rw [ite_eq_left yes]
    exact P
  · rw [ind_zero yes,ite_eq_left rfl] at P
    rw [ite_eq_right yes]
    exact P

end Lachesis.SpeculativeTree.History
