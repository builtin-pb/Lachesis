import Kernels.SpeculativeTree.Loose

/-! # Both rejection and prediction stores stay in bounds for arbitrary replies -/
namespace Lachesis.SpeculativeTree.Loose
open Front Lachesis.Flow
variable {S : Launches} {t : S.Thread} {T : Unchecked (S:=S) t}
  {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
  {x : Batch} {b j r s k p i a c o z d q : Nat}

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

include H

private theorem store {pc : Nat} {buf : Tensor} {regs : Regs} {addr src : Src Reg} {v : Nat}
    (P : T.Walk k k pc 0 regs [])
    (h : OfText (S.prog.env t) walkText.line 134 0) (hp : Nat.blt pc 134 = true)
    (hc : walkText.line pc = (none,.st .weak (.sp .global) buf.width addr [src]))
    (ha : opd 0 regs addr = some ((calls (t.1.val/3)).addr buf i))
    (hi : i < (calls (t.1.val/3)).length buf)
    (ok : opd 0 regs src = some v) (hw : buf ∈ [Tensor.path,.predict,.draft,.metadata,.count]) :
    ∃ rs, T.Walk k (k+1) (pc+1) 0 regs rs ∧ Confinement (S:=S) (calls (t.1.val/3)) t rs := by
  have hs : vals 0 regs [src] = some [v] := by simp [vals,ok]
  have step := P.put h hp hc ha hs (H.elements_word t buf i hi)
  exact ⟨_,step,Confinement.one (.write hw hi (v % 2^(8*buf.width))) _⟩

theorem reject (ht : t.1.val%3 = 0)
    (hd : j+1 < (calls (t.1.val/3)).depth) (hr : r < 2^32) (hs : s < 2^32) (hd' : d < 2^64)
    (P : T.Walk k k 97 0 (scores (calls (t.1.val/3)) b j r s c i a o z d q) []) :
    Advances T (calls (t.1.val/3)) b k := by
  let x := calls (t.1.val/3)
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have L32 : x.rows*x.vocab < 2^32 := hx.rows32.trans_lt (by decide)
  have L64 : x.rows*x.vocab < 2^64 := L32.trans (by decide)
  have P := P.alu (ns:=[d,x.rows*x.vocab]) (w:=ind (x.rows*x.vocab ≤ d)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt hd',Nat.mod_eq_of_lt L64])
  have P := P.branch (w:=ind (x.rows*x.vocab ≤ d)) h rfl rfl rfl
  have through : ∃ l rs, k < l ∧ T.Walk k l 102 0 (scores x b j r s c i a o z d q) rs ∧
      Confinement (S:=S) x t rs := by
    by_cases guard : x.rows*x.vocab ≤ d
    · rw [ind_one guard,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
      exact ⟨k+2,_,by omega,P.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial),
        by simp [Confinement]⟩
    rw [ind_zero guard,ite_eq_left rfl] at P
    have live := lt_of_not_ge guard
    have pos := H.addr_lt64 t .draft d live
    have P := P.alu (ns:=[d,2]) (w:=4*d) h rfl rfl rfl rfl rfl (Loop.shift2 (live.trans L32))
    have P := P.alu (ns:=[x.ptr .draft,4*d]) (w:=x.addr .draft d) h rfl rfl rfl rfl rfl
      (Nat.mod_eq_of_lt pos)
    obtain ⟨rs,W,F⟩ := store H (buf:=.draft) (i:=d) (v:=q) P.resume h rfl rfl (Loop.disp rfl pos)
      live rfl (by simp)
    exact ⟨k+5,rs,by omega,(P.join W).keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial),F⟩
  obtain ⟨l,rs,hk,W,F⟩ := through
  let y := (x.ptr .sibling+o)%2^64
  have W := W.alu (ns:=[x.ptr .sibling,o]) (w:=y) h rfl rfl rfl rfl rfl (a_add _ _)
  obtain ⟨i',rr,W,R⟩ := History.arbitraryRead (x:=x) (y:=y) W h rfl rfl rfl
  have W := W.alu (ns:=[i',2^64-1]) h rfl rfl rfl rfl rfl (a_ne _ _)
  have W := W.branch (w:=ind (¬i'%2^64 = (2^64-1)%2^64)) h rfl rfl rfl
  split at W
  · exact ⟨l+4,_,_,_,by omega,W.keep (stopped x b j r s) (by repeat' first | refine ⟨rfl,?_⟩ | trivial),
      F.append (Confinement.one R _),.stopped hd hr hs⟩
  · exact ⟨l+4,_,_,_,by omega,W.keep (child x b j r s c i' a) (by repeat' first | refine ⟨rfl,?_⟩ | trivial),
      F.append (Confinement.one R _),.child hd hr hs⟩

def accepted (x : Batch) (b j r s i u : Nat) : Regs :=
  [(52,i),(70,(x.row b 0+i%2^64%2^32)%2^32)] ++ common x b j r s u

theorem predict (ht : t.1.val%3 = 0) (hr : r < 2^32)
    (P : T.Walk k k 76 0 (scores (calls (t.1.val/3)) b j r s c i a o z d q) []) :
    let x := calls (t.1.val/3)
    ∃ l rs u, k < l ∧ T.Walk k l 86 0 (accepted x b j r s i u) rs ∧
      Confinement (S:=S) x t rs := by
  let x := calls (t.1.val/3)
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have L32 : x.rows < 2^32 := hx.batch.2.trans_lt (by decide)
  let w := i%2^64%2^32
  let g := x.row b 0
  let off := (i*4)%2^64
  let y := (x.addr .coins g+off)%2^64
  have P := P.alu (ns:=[i]) (w:=w) h rfl rfl rfl rfl rfl (a_cvt _)
  have P := P.alu (ns:=[g,w]) (w:=(g+w)%2^32) h rfl rfl rfl rfl rfl (a_add _ _)
  have P := P.alu (ns:=[i,2]) (w:=off) h rfl rfl rfl rfl rfl (a_shl (P:=4) rfl)
  have P := P.alu (ns:=[x.addr .coins g,off]) (w:=y) h rfl rfl rfl rfl rfl (a_add _ _)
  obtain ⟨u,rr,P,R⟩ := History.arbitraryRead (x:=x) (y:=y) P h rfl rfl rfl
  have P := P.alu (ns:=[r,x.rows]) (w:=ind (x.rows ≤ r)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt L32])
  have P := P.branch (w:=ind (x.rows ≤ r)) h rfl rfl rfl
  dsimp only
  by_cases guard : x.rows ≤ r
  · rw [ind_one guard,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    exact ⟨k+7,_,u,by omega,P.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial),Confinement.one R _⟩
  rw [ind_zero guard,ite_eq_left rfl] at P
  have live := lt_of_not_ge guard
  have pos := H.addr_lt64 t .predict r live
  have P := P.alu (ns:=[r,4]) (w:=4*r) h rfl rfl rfl rfl rfl (by rw [a_wide hr (by decide),Nat.mul_comm])
  have P := P.alu (ns:=[x.ptr .predict,4*r]) (w:=x.addr .predict r) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt pos)
  obtain ⟨rs,W,F⟩ := store H (buf:=.predict) (i:=r) (v:=z) P.resume h rfl rfl (Loop.disp rfl pos)
    live rfl (by simp)
  exact ⟨k+10,_,u,by omega,(P.join W).keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial),
    (Confinement.one R _).append F⟩

end Lachesis.SpeculativeTree.Loose
