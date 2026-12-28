import Kernels.FA4Backward.Main.ComputeValueCensus
import Kernels.FA4Backward.Main.TensorDoor
import Kernels.FA4Backward.Main.LoadReadEvidence

/-! # The first door protects all tensor operations -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Forward Load
open Pulse (reduceBook reduce_exact)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {t : S.Thread}
  {p : Product t} {c r d i n k m : Nat} {slot : Option Nat} {pos : S.Thread → Nat → Nat}
  {a : Act} {q : Record} {op : AsyncOp}

theorem Kind.later (a : Kind D t k p slot) : 2 < k := by
  cases a <;>
    simp only [Issuer.scoreAt,Issuer.gvAt,Issuer.dkAt,Issuer.dvAt,Issuer.dqAt] <;>
    split <;> omega

def After (D : Setup S) (t : S.Thread) (n : Nat) :=
  ∃ k, atGate D t < k ∧ k < n ∧ (actions D t)[k]? = some Issuer.after

private theorem afterMultiply (hw : warp t = 12) (even : block t%2 = 0)
    (kind : Kind D t k p slot) : After D t (Issuer.site D t k) := by
  have later := kind.later
  refine ⟨Issuer.site D t 2,?_,?_,?_⟩
  · rw [atGate,atTake,ite_eq_left hw,Issuer.site]; omega
  · unfold Issuer.site; omega
  rw [Issuer.site,issuer_path D hw,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    Nat.add_comm 1,List.getElem?_cons_succ,Issuer.program,Issuer.leg,ite_eq_left even,List.append_assoc,
    List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

private theorem afterStat (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (lt : 2 < n) :
    After D t ((statBook D t).baseAt i+n) := by
  refine ⟨(statBook D t).baseAt i+2,?_,by omega,?_⟩
  · simp only [atGate,atTake,ite_eq_right (show warp t ≠ 12 by omega),statBook,
      Book.baseAt,Load.lead,List.length_append,List.length_singleton]
    omega
  exact (stat_exact D hw).get (i:=i) (x:=2) hi rfl

private theorem afterQuery (hw : warp t < 4) (hi : i < work D t) :
    After D t ((reduceBook D t).baseAt i+2+k) := by
  refine ⟨(reduceBook D t).baseAt i+1,?_,by omega,?_⟩
  · simp only [atGate,atTake,ite_eq_right (show warp t ≠ 12 by omega),reduceBook,
      Book.baseAt,Load.lead,List.length_append,List.length_singleton]
    omega
  exact (reduce_exact D hw).get (i:=i) (x:=1) hi rfl

private theorem afterFinal (hw : 4 ≤ warp t ∧ warp t < 12)
    (x : Grad) (s : Nat) :
    After D t ((statBook D t).baseAt (work D t)+Final.atBurst D t x s) := by
  refine ⟨Final.waitAt D t x+1,?_,?_,(Final.location D hw x).2⟩
  · simp only [atGate,atTake,ite_eq_right (show warp t ≠ 12 by omega),Final.waitAt,statBook,
      Book.baseAt,Load.lead,List.length_append,List.length_singleton]
    omega
  unfold Final.waitAt
  have := Final.burst_past D t x s
  omega

theorem Label.after (a : Label D H pos e t c r d n op) :
    After D t n ∧ Named.Seat t 5 ∧ block t/2*2 = c/2*2 ∧ op.tcgen05 = true := by
  have seat (h : warp t ≤ 12) : Named.Seat t 5 := by
    refine ⟨by decide,Nat.zero_le _,?_⟩
    change tid t < 416
    unfold warp at h
    omega
  have size (i g : Nat) : 2 < Compute.Transfer.dStart D t i g := by
    simp only [Compute.Transfer.dStart,Compute.probabilities,Compute.a1723,List.length_append,
      List.length_cons,List.length_nil]
    omega
  cases a with
  | multiply hw even _ kind _ owner _ _ =>
    obtain ⟨j,hj,eq⟩ := owner
    exact ⟨afterMultiply hw even kind,seat hw.le,by omega,rfl⟩
  | @read i x g hw hi _ _ _ _ _ _ _ =>
    refine ⟨afterStat hw hi ?_,seat hw.2.le,by omega,rfl⟩
    split
    · omega
    exact size _ _
  | @store i x g _ _ _ _ hw hi _ _ _ _ _ _ _ _ =>
    refine ⟨afterStat hw hi ?_,seat hw.2.le,by omega,rfl⟩
    have := size i g
    split <;> omega
  | final hw _ _ _ _ _ _ _ => exact ⟨afterFinal hw _ _,seat hw.2.le,by omega,rfl⟩
  | query hw hi _ _ _ _ _ _ => exact ⟨afterQuery hw hi,seat (by omega),by omega,rfl⟩

theorem Data.grant (a : Data D H pos c r d e t n op) (path : Load.Evidence D H pos) :
    ∃ g, GrantCells D H pos c g ∧ H.X.BaseCause g e := by
  obtain ⟨⟨k,lo,hi,hit⟩,seat,eq,tc⟩ := a.label.after
  obtain ⟨o,issue,effect⟩ := a.work
  have mono : StrictMono (pos t) := (path.emb a.active).mono
  obtain ⟨g,z,v,w,⟨u,hu,role,lane,cta,recG⟩,wait,early⟩ :=
    after_grant (fun _ ht => path.emb ht) (.inl path.runs) path.proto a.active seat
      ⟨o,0,_,issue⟩ (lo.trans hi)
  obtain ⟨f,hf⟩ := path.fence a.active issue hit hi
  refine ⟨g,⟨u,hu,role,lane,cta.trans eq,recG⟩,early.path ?_⟩
  have fence := path_after hf (H.po wait hf (.inl (mono lo))) (H.po hf issue (.inl (mono hi)))
    (by simp [tcgen05,issue,tc]) (by simp [allocator,tcgen05,wait,Named.waitFor])
  exact fence.trans (IssueEdge.base ⟨a.payload.1.1,effect⟩)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Data.grant
