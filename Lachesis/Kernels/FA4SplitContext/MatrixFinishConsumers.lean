import Kernels.FA4SplitContext.MatrixReserveJoin

/-! # The release gate receives one arrival from every consumer -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {r : Record} {pc i j k l m n u x : Nat} {o : Access Location Empty .thread}
  {xs : List (Entry Location)} {y : Entry Location}


namespace Finish

def Retired (H : History c S p f a) (t : S.Thread) :=
  ∃ e, (Gate.phases H).arr t.2.1.val 1 t.2.2.val e

theorem seen (F : Frame H) (ht : t.1.val=1)
    (rank : Gate.rank (t.2.2.val/32) (Gate.region pc)=1) {sync : Bool}
    (hr : (H.runs t)[i]?=some r)
    (hs : (named (S.prog.env t) pc 2 416 sync).shape m r)
    (ok : (named (S.prog.env t) pc 2 416 sync).reply r)
    (vis : H.Visible t i r) : Retired H t := by
  obtain ⟨s,v,rfl,_,rfl⟩ := named_done hs ok
  have hit : Gate.Hit H t i 1 := ⟨s,v,sync,hr,rank,by simp⟩
  have bar : (S.prog.env t).bar 2 = Gate.loc t.2.1.val := by rw [History.bar,ht];rfl
  obtain ⟨w,ev⟩ := vis (k:=2) (j:=0) (x:=Gate.inc t.2.1.val (v.own 2))
    (by rw [Gate.inc,←bar]; cases sync <;> rfl)
  exact ⟨w,t,i,_,Gate.located F ht ev hit,rfl,ev⟩

private theorem closing (F : Frame H) (ht : t.1.val=1)
    (rank : Gate.rank (t.2.2.val/32) (Gate.region pc)=1)
    (exit : ∃ q k e, H.X.ev e=.own t q k .exit)
    (path : Corr.Fix.FitsRun H t xs n)
    (mem : named (S.prog.env t) pc 2 416 false ∈ xs) : Retired H t := by
  obtain ⟨along⟩ := path.complete exit
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨r,hr,hs,ok⟩ := along.visit get
  obtain ⟨_,_,_,ev⟩ := exit
  exact seen F ht rank hr hs ok ((H.exit_last ev).1.visible H hr)

theorem consumer (F : Frame H) (C : Soft.Certified H) (R : Corr.Fix.Certified H)
    (ht : t.1.val=1) (lane : t.2.2.val<384)
    (exit : ∃ q k e, H.X.ev e=.own t q k .exit) : Retired H t := by
  rcases lt_or_ge t.2.2.val 256 with soft|corr
  · rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
    · obtain ⟨B,owner⟩ := Soft.live_block H live
      refine closing F ht (pc:=3317) rfl exit (C.active ht soft B owner) ?_
      exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    refine closing F ht (pc:=3317) rfl exit (C.idle ht soft idle) ?_
    exact List.mem_append_right _ (.tail _ (.head _))
  have warp : t.2.2.val/128=2 := by omega
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := Soft.live_block H live
    refine closing F ht (pc:=5306) rfl exit (R.active ht warp B owner) ?_
    simp [Corr.Fix.Block.itinerary,Corr.Fix.Block.trace,Corr.Fix.Block.script,Corr.Fix.Block.ending,
      Corr.Fix.handoff,Corr.Fix.pickup,Corr.Fix.closing]
  refine closing F ht (pc:=5306) rfl exit (R.idle ht warp idle) ?_
  exact List.mem_append_right _ (List.mem_append_right _ (.head _))

end Finish
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Finish.consumer
