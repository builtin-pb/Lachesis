import Kernels.FA4Backward.Main.ComputeValueRetire

/-! # Last possible wait for each kind of transfer -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Load Script
open private Forward.consumer from Kernels.FA4Backward.Main.ForwardClose

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {t : S.Thread}
  {d i g n k m pc s : Nat} {pos : S.Thread → Nat → Nat} {b : Bool} {x : Grad}
  {a : Act} {op : AsyncOp} {c r : Nat}

open Final in
private theorem lastBurst (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12)
    (ha : (burst t 2852 .k 1 ++ k1 D t)[k]? = some a) :
    (Main.actions D t)[(statBook D t).baseAt (work D t)+atBurst D t .k 1+k]? = some a := by
  have eq : Main.actions D t = (statBook D t).pre ++ (statBook D t).page (work D t) ++
      Final.program D t := by
    simp only [Main.actions,role,ite_eq_right (not_lt.mpr hw.1),ite_eq_left hw.2,Compute.program,
      statBook,Book.page,lead,Compute.iterations,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq,Book.baseAt,← List.length_append,Nat.add_assoc]
  apply Load.Feed.follow_get
  unfold Final.program Final.path
  apply Load.Feed.prior_get
  rw [List.append_assoc _ (burst t 2852 .k 1)]
  have pos : atBurst D t .k 1 = (opening D t ++ burst t 2769 .v 0 ++ v0 D t ++
      burst t 2800 .v 1 ++ v1 D t ++ burst t 2828 .k 0 ++ k0 D t).length := by
    simp [atBurst,Nat.add_assoc]
  rw [pos]
  exact Load.Feed.follow_get ha

open Final in
theorem finalDrain (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) (x : Grad) (s : Nat) :
    ∃ k, Drain D t ((statBook D t).baseAt (work D t)+Final.atBurst D t x s) false k := by
  let base := (statBook D t).baseAt (work D t)+atBurst D t .k 1
  let pre := syncActs t 2863 ++ issue D t 2865 .k 1
  refine ⟨base+(10+pre.length+1),
    ⟨base+1,2853,?_,by omega,lastBurst D hw (k:=1) rfl⟩,?_⟩
  · simp only [base,atBurst,show (Grad.k = .v) = False by decide,
      show (1 = (0:Nat)) = False by decide,ite_false]
    split_ifs <;> omega
  rw [show base+(10+pre.length+1)+1 = base+(10+(pre.length+2)) by omega]
  apply lastBurst D hw
  change (burst t 2852 .k 1 ++ k1 D t)[(burst t 2852 .k 1).length+(pre.length+2)]? = _
  apply Load.Feed.follow_get
  unfold k1
  apply Load.Feed.follow_get; rfl

theorem Label.drained (h : Active D t) (a : Label D H pos e t c r d n op)
    (notMma : op.committed = false) :
    warp t < 12 ∧ block t = c ∧ ∃ (b : Bool) (k : Nat), op = (if b then .tcSt else .tcLd) ∧ Drain D t n b k := by
  cases a with
  | multiply => cases notMma
  | @read i x g hw hi _ hg owner _ _ _ _ =>
    obtain ⟨k,drain,_⟩ := readDrain hw hi hg x
    exact ⟨hw.2,owner,false,k,rfl,drain⟩
  | @store i x g _ _ _ _ hw hi _ hg owner _ _ _ _ _ =>
    exact ⟨hw.2,owner,true,_,rfl,storeDrain h hw hi hg x⟩
  | @final s x hw _ _ owner _ _ _ _ =>
    obtain ⟨k,drain⟩ := finalDrain D hw x s
    exact ⟨hw.2,owner,false,k,rfl,drain⟩
  | query hw hi hk owner _ _ _ _ =>
    exact ⟨by omega,owner,false,_,rfl,queryDrain hw hi hk⟩

theorem fence_before_close (h : Active D t) (hw : warp t < 12)
    (hit : (Main.actions D t)[i]? = some (fixed Compute.tcBefore)) :
    i < Forward.atClose D t := by
  obtain ⟨pc,mid,z,eq,_⟩ := Forward.consumer h hw
  have ne : fixed Compute.tcBefore ≠ fixed exitRecord := by
    intro hyp
    have same := congrFun (Act.localStep.inj hyp) Compute.tcBefore
    have falseEq : Compute.tcBefore = exitRecord := Eq.mp same rfl
    cases falseEq
  let pre := prologue D t ++ [firstAction t] ++ (.barrier t pc 5 416 true :: mid)
  rw [Forward.atClose,ite_eq_right (show warp t ≠ 12 by omega),eq,List.length_append]
  change i < pre.length + 2 - 2
  by_contra! no
  rw [eq,List.getElem?_append_right (show pre.length ≤ i by omega)] at hit
  change ([Act.barrier t z 5 416 false,fixed exitRecord] : List Act)[i-pre.length]? =
    some (fixed Compute.tcBefore) at hit
  cases hc : i-pre.length with
  | zero => rw [hc] at hit; cases hit
  | succ j =>
    rw [hc] at hit
    cases j
    · exact ne (Option.some.inj hit).symm
    cases hit

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.fence_before_close
#print axioms Lachesis.Backward.Main.Tensor.Label.drained
