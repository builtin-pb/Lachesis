import Kernels.FA4SplitContext.SoftPath

/-! # Every byte of an mbarrier comes from one of its updates or its creator -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow Exec W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {i k x o : Nat} {d b : H.E}
  {l : Location}

def Sender (H : History c S p f a) (x o : Nat) (d : H.E) :=
  (∃ t : S.Thread, ∃ i n tx v, t.1.val=1 ∧ t.2.1.val=x ∧
    (apart o ∨ t.2.2.val/128=2 ∧ n=1 ∧ tx=0) ∧
    Soft.Link.Stage H t i 0 (shared x o 8)
      (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v) d) ∨
  Emission H x o d

theorem slot.small (ok : slot o) : o+8 ≤ 272 := by unfold slot at ok; omega

theorem write (F : Frame H) (ok : slot o) (wr : H.X.Writes d) (ni : ¬ H.X.IsInit d)
    (mem : l ∈ shared x o 8) (hit : H.X.In d l) :
    Initial H x o d ∨ Sender H x o d := by
  rcases access F ok.1 ok.small ni (.inl wr) mem hit with ⟨t,i,k,pc,op,ht,rfl,corr,stage,act⟩|sig
  · cases act with
    | fresh _ h =>
      subst k
      exact .inl (initial F ht stage.event)
    | arrived n tx v h source =>
      subst k
      exact .inr (.inl ⟨t,i,n,tx,v,ht,rfl,source.imp_right (fun h =>
        ⟨corr h.1,h.2⟩),stage⟩)
    | query =>
      rw [Writes,acc?,stage.event] at wr
      cases wr
  exact .inr (.inr sig)

private theorem query_obj {o q v} (h : (Op.read (.strong o .cta) q v : Op Empty .thread).query) :
    (Op.read (.strong o .cta) q v : Op H.E .thread).obj := by
  cases q <;> first | contradiction | rename_i cond; cases cond <;> first | contradiction | rfl

theorem read (F : Frame H) (G : H.Barriers (secondIndex H)) (ok : slot o)
    (rd : H.X.Reads d) (step : H.X.obj d ∨ H.X.blocks d)
    (mem : l ∈ shared x o 8) (hit : H.X.In d l) :
    H.X.obj d ∧ ∃ z, Initial H x o z ∧ H.X.Cause z d := by
  rcases access F ok.1 ok.small rd.not_init (.inr step) mem hit with ⟨t,i,k,pc,op,ht,rfl,corr,stage,act⟩|sig
  · cases act with
    | fresh =>
      rw [Exec.Reads,acc?,stage.event] at rd
      cases rd
    | arrived =>
      exact ⟨by rw [obj,acc?,stage.event]; rfl, ready F G ok ht stage.event rfl⟩
    | query o q v sample =>
      refine ⟨?_,ready F G ok ht stage.event rfl⟩
      rw [obj,acc?,stage.event]
      exact query_obj (H:=H) sample
  refine ⟨?_,sig.ready F G ok⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ev,_⟩ := sig
  rw [obj,acc?,ev]
  rfl

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.read
