import Kernels.AllReduce.Norm.LoadShape
import Kernels.AllReduce.Poll.Path
import Kernels.AllReduce.Ring.Layout

/-! # Polling the sum and writing the first shared row -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {j r n x u i : ℕ} {v : VectorRead}

theorem ptr_eq (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (hr : r < 8) (hx : x < 2048) (hu : u < 896)
    (turn : v.get 0 = (C.turn+j)%3) (size : v.get 2 = C.size) :
    ptr C r x u v = C.buffer r r + C.sumSlot j x u := by
  have half : ((v.get 0 * 2 % 2^32 ||| 1) % 2^32) = (C.turn+j)%3*2+1 := by
    rw [turn]
    have bound := Nat.mod_lt (C.turn+j) (show 0<3 by decide)
    generalize (C.turn+j)%3 = k at *
    interval_cases k <;> rfl
  have bound := (hl.buffers_at (H.admits t.1) hr).bound
  have fits := (H.contract.slot_in (j:=j) (p:=1) (by decide) hx hu).1
  unfold Calls.slot at fits
  simp only [ptr,Calls.sumSlot,Calls.slot]
  rw [half,size,Nat.mod_eq_of_lt H.contract.room.2.2,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem receive (P : H.Prefix t) (hn : 8 ≤ t.1.val%16) (hu : u<896) (block : t.2.1.val=x)
    (p : P.toTrack.Walk i i 55 1 (atLoad C r n x u v) []) (hx : x<2048) :
    ∃ k out V, P.toTrack.Walk i (k+5) 100 1
        (atRows n x u (C.place (8+r)) (v.get 0) (v.get 1) (v.get 2) (v.get 3))
        (out ++ save t.1.val x u k V) ∧
      P.toTrack.Path (i+12) k out ∧
      Poll.Result (S.prog.env t) 1 (fun _ => ptr C r x u v) out (fun _ => V) 1 4 ∧ k ≤ i+40 := by
  subst x
  let x := t.2.1.val
  have h := H.norm_text t hn
  have small : AluOp.apply (.setp .ge 32 false) [8*u,7168] = 0 := by
    rw [a_geu]; exact ind_zero (by omega)
  have p := p.alu (ns:=[8*u,7168]) (w:=0) h rfl rfl rfl rfl rfl small
  have p := p.alu (ns:=[1280]) (w:=1280) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[1280,16*u]) (w:=1280+16*u) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.alu (ns:=[7168,x,8*u]) (w:=7168*x+8*u) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mod_eq_of_lt (by omega)])
  let half := v.get 2 % 2^32 / 2
  let twice := v.get 0 * 2 % 2^32
  let odd := (twice ||| 1) % 2^32
  let base := (C.buffer r r + odd*half)%2^64
  have p := p.alu (ns:=[v.get 2,1]) (w:=half) h rfl rfl rfl rfl rfl (a_shr_div rfl)
  have p := p.alu (ns:=[v.get 0,1]) (w:=twice) h rfl rfl rfl rfl rfl (a_shl rfl)
  have p := p.alu (ns:=[twice,1]) (w:=odd) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[odd,half]) (w:=odd*half) h rfl rfl rfl rfl rfl
    (a_wide (Nat.mod_lt _ (by decide)) (by omega))
  have p := p.alu (ns:=[C.buffer r r,odd*half]) (w:=base) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[7168*x+8*u,2]) (w:=14336*x+16*u) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; omega)
  have p := p.alu (ns:=[base,14336*x+16*u]) (w:=ptr C r x u v) h rfl rfl rfl rfl rfl rfl
  let keep := atRows n x u (C.place (8+r)) (v.get 0) (v.get 1) (v.get 2) (v.get 3)
  obtain ⟨k,out,V,q,path,result,len⟩ := Poll.norm P hn p (v:=ptr C r x u v) rfl keep
    (by repeat' first | refine ⟨rfl,?_⟩ | trivial) (by
      have bound : keep.all (fun z => decide (z.1 < 68)) = true := rfl
      exact fun z hz => .inl (of_decide_eq_true (List.all_eq_true.mp bound z hz)))
  have q := q.put (xs:=[V 0,V 1,V 2,V 3]) h rfl rfl
    (show some (ofInt 32 (↑(1280+16*u)+0)) = some (1280+16*u) from
      congrArg some (ofInt_add (by omega) (by omega))) rfl (H.row_vec t hn (by omega) (by omega))
  have q := q.alu (ns:=[8*u,7168]) (w:=0) h rfl rfl rfl rfl rfl small
  have q := q.one (out:=⟨[[.asyncWait (.group false 1)]],[]⟩) h (pc:=Site.residual)
    rfl rfl (fun _ _ => rfl)
  have q := q.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have q := q.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl,List.append_assoc] at q
  exact ⟨k,out,V,q.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial),path,result,by omega⟩

end Lachesis.AllReduce.Norm
#print axioms Lachesis.AllReduce.Norm.receive
#print axioms Lachesis.AllReduce.Norm.ptr_eq
