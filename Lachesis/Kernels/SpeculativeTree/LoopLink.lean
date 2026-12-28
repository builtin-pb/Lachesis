import Kernels.SpeculativeTree.LoopCore

/-! The child and sibling links both use the 64-bit all-ones sentinel.
Only the rejection path reads the next link. -/

namespace Lachesis.SpeculativeTree.History
open Front Flow Loop

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 (Initial (S:=S) (calls (t.1.val/3)) t))}
  {b p j i a k : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000



private theorem link_word {x : Batch} {k : KLaunch} {cs : List Nat} {u : Nat}
    (hx : x.Inputs k) (hl : x.Links k b u cs) (hi : ∀ i ∈ cs, i < x.nodes) :
    k.Holds u 8 (cs.headD (2^64-1)) ∧ cs.headD (2^64-1) < 2^64 ∧
    (cs.headD (2^64-1) = 2^64-1 ↔ cs = []) := by
  cases cs with
  | nil => exact ⟨hl,by decide,by simp⟩
  | cons i cs =>
    have h := (hi i List.mem_cons_self).trans_le hx.sizes.2.2.2
    rw [Batch.Links] at hl
    exact ⟨hl.1,by simp; omega,by simp; omega⟩

include H

theorem loop_child (ht : t.1.val%3 = 0) (hb : b < (calls (t.1.val/3)).size)
    (hp : p < (calls (t.1.val/3)).nodes)
    (P : T.Walk k k 51 0 (beforeLoop (calls (t.1.val/3)) b p j) []) :
    let x := calls (t.1.val/3)
    ∃ rs, Effects (S:=S) x t rs [] ∧
      match (x.tree b).children p with
      | [] => T.Walk k (k+8) 106 0 (stopped x b p j) rs
      | i::_ => T.Walk k (k+8) 59 0 (scan x b p j i 0) rs := by
  let x := calls (t.1.val/3)
  let cs := (x.tree b).children p
  let r := x.row b p
  let z := cs.headD (2^64-1)
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  obtain ⟨rank,hr⟩ := (hx.trees b hb).acyclic
  have hrow : r < x.rows := Batch.row_lt hb hp
  have h32 : r < 2^32 := hrow.trans_le (hx.batch.2.trans (by decide))
  have h64 : r < 2^64 := h32.trans (by decide)
  obtain ⟨hv,hz,hnull⟩ := link_word hx (hx.children b hb p hp)
    (fun i hi => (hr p hp i hi).2.1)
  have ha := H.addr_lt64 t .child r hrow
  have P := P.alu (ns:=[p,x.row b 0]) (w:=r) h rfl rfl rfl rfl rfl (by
    rw [a_add,Nat.add_comm,show x.row b 0+p = r by simp [r,Batch.row],Nat.mod_eq_of_lt h64])
  have P := P.alu (ns:=[r,3]) h rfl rfl rfl rfl rfl (shift3 h32)
  have P := P.alu (ns:=[x.ptr .child,8*r]) (w:=x.addr .child r) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt ha)
  have P := H.load (t:=t) (a:=.child) (i:=r) (v:=z) P h rfl rfl (disp rfl ha)
    hrow hz (H.initial (t:=t) (a:=.child) (i:=r) (by simp [InputView]) hrow hz hv)
  have P := P.alu (ns:=[z,2^64-1]) (w:=ind (cs = [])) h rfl rfl rfl rfl rfl (by
    change z < 2^64 at hz
    change z = 2^64-1 ↔ cs = [] at hnull
    rw [a_eq,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt (by decide : 2^64-1 < 2^64)]
    simp only [ind,hnull])
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[2^64-1]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=ind (cs = [])) h rfl rfl rfl
  refine ⟨_,Effects.read (a:=.child) (i:=r) (v:=z) (by simp) hrow hz hv (k+3),?_⟩
  by_cases hc : cs = []
  · rw [ind_one hc,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    rw [show (x.tree b).children p = [] from hc]
    exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ind_zero hc,ite_eq_left rfl] at P
    obtain ⟨i,tail,he⟩ := List.exists_cons_of_ne_nil hc
    have PP := P.keep (scan x b p j z 0) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have he' : z = i := by simp [z,he]
    rw [show scan x b p j z 0 = scan x b p j i 0 by rw [he']] at PP
    rw [show (x.tree b).children p = i::tail from he]
    exact PP

theorem loop_reject {cs : List Nat} (ht : t.1.val%3 = 0)
    (hb : b < (calls (t.1.val/3)).size) (hp : p < (calls (t.1.val/3)).nodes)
    (hi : i ∈ ((calls (t.1.val/3)).tree b).children p)
    (hs : ∀ i ∈ cs, i ∈ ((calls (t.1.val/3)).tree b).children p)
    (hl : (calls (t.1.val/3)).Links S.launches[t.1].ℓ b
      ((calls (t.1.val/3)).addr .sibling ((calls (t.1.val/3)).row b i)) cs)
    (P : T.Walk k k 97 0 (loaded (calls (t.1.val/3)) b p j i a) []) :
    let x := calls (t.1.val/3)
    let z := (x.tree b).token i
    ∃ rs, Effects (S:=S) x t rs [(Tensor.draft,x.cell b p z,(x.tree b).prob p z)] ∧
      match cs with
      | [] => T.Walk k (k+9) 106 0 (stopped x b p j) rs
      | y::_ => T.Walk k (k+9) 59 0 (scan x b p j y a) rs := by
  let x := calls (t.1.val/3)
  let z := (x.tree b).token i
  let q := (x.tree b).prob p z
  let cell := x.cell b p z
  let r := x.row b i
  let y := cs.headD (2^64-1)
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  obtain ⟨rank,hr⟩ := (hx.trees b hb).acyclic
  obtain ⟨_,hin,_,hz⟩ := hr p hp i hi
  have hrow : r < x.rows := Batch.row_lt hb hin
  have hc : cell < x.rows * x.vocab := Batch.cell_lt hb hp hz
  have hprob := H.input_word t.1 .target cell (by simp) hc
  rw [← hx.target b hb p hp z hz] at hprob
  obtain ⟨hv,hy,hnull⟩ := link_word hx hl (fun i hi => (hr p hp i (hs i hi)).2.1)
  have ha := H.addr_lt64 t .draft cell hc
  have ha' := H.addr_lt64 t .sibling r hrow
  have hc32 : cell < 2^32 := hc.trans_le (hx.rows32.trans (by decide))
  have hsize : x.rows*x.vocab < 2^64 := hx.rows32.trans_lt (by decide)
  have P := P.alu (ns:=[cell,x.rows*x.vocab]) (w:=0) h rfl rfl rfl rfl rfl (by
    rw [a_geu,Nat.mod_eq_of_lt (hc.trans hsize),Nat.mod_eq_of_lt hsize,ind_zero hc.not_ge])
  have P := P.branch (w:=0) h rfl rfl rfl
  have P := P.alu (ns:=[cell,2]) h rfl rfl rfl rfl rfl (shift2 hc32)
  have P := P.alu (ns:=[x.ptr .draft,4*cell]) (w:=x.addr .draft cell)
    h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt ha)
  have P := H.store (t:=t) (a:=.draft) (i:=cell) (v:=q) P h rfl rfl (disp rfl ha) hc hprob.2 rfl
  have P := P.alu (ns:=[x.ptr .sibling,8*r]) (w:=x.addr .sibling r)
    h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt ha')
  have P := H.load (t:=t) (a:=.sibling) (i:=r) (v:=y) P h rfl rfl (disp rfl ha')
    hrow hy (H.initial (t:=t) (a:=.sibling) (i:=r) (by simp [InputView]) hrow hy hv)
  have P := P.alu (ns:=[y,2^64-1]) (w:=ind (cs ≠ [])) h rfl rfl rfl rfl rfl (by
    change y < 2^64 at hy
    change y = 2^64-1 ↔ cs = [] at hnull
    rw [a_ne,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt (by decide : 2^64-1 < 2^64)]
    simp only [ind,hnull,ne_eq])
  have P := P.branch (w:=ind (cs ≠ [])) h rfl rfl rfl
  have eff := (Effects.write (S:=S) (x:=x) (t:=t) .draft cell q (k+4)).append
    (Effects.read (a:=.sibling) (i:=r) (v:=y) (by simp) hrow hy hv (k+6))
  refine ⟨_,eff,?_⟩
  by_cases he : cs = []
  · rw [ind_zero (not_not.mpr he),ite_eq_left rfl] at P
    rw [he]
    exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ind_one he,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    obtain ⟨i,tail,he'⟩ := List.exists_cons_of_ne_nil he
    have PP := P.keep (scan x b p j y a) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have hy' : y = i := by simp [y,he']
    rw [show scan x b p j y a = scan x b p j i a by rw [hy']] at PP
    rw [he']
    exact PP

end Lachesis.SpeculativeTree.History
