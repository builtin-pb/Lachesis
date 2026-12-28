import Kernels.FA4SplitContext.MatrixCellObject
import Kernels.FA4SplitContext.MatrixCellGrant
import Kernels.FA4SplitContext.MatrixPath
import Kernels.FA4SplitContext.MatrixMate
import Kernels.FA4SplitContext.MatrixFollowSame

/-! # A transfer completes before its lane returns the cells

The second phase of barrier 2 takes an arrival from every potential
reader and releases warp 12 to deallocate. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {u : S.Thread} {i j k x row col : Nat} {e d w : H.E}
  {v : Val} {s : State} {r : Dispatch.Record}

theorem before_close (F : Frame H) (L : LoadsMet H ∨ ∀ t, H.Present t)
    (joint : AgreedLoad H d)
    (he : H.X.ev e = .unit d ⟨[(some 1,.cell x row col)],.read .weak (.feed .tmem) v⟩)
    (hot : Hot s.pc) (pos : Track H u i s) (ld : H.X.ev d = .own u (u,i) 0 (.issue .tcLd))
    (rec : (H.runs u)[i]? = some r) (low : 33 ≤ i) (load : Load r)
    (site : Gate.At H x u 1 j)
    {z} (arr : H.X.ev w = .own u (u,j) 2 (Gate.inc x z)) : H.X.Before e w := by
  have lt : i < j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact lt
    · obtain ⟨a,b,d,hr,_⟩ := site.hit
      cases Option.some.inj (rec.symm.trans hr)
      obtain ⟨us,hu,_⟩ := load
      contradiction
    have no := pos.gate.past.below j gt 1 site.hit
    rcases hot.2 with h|h <;> rw [h] at no <;> exact (Nat.lt_irrefl 1 no).elim
  obtain ⟨a,b,z',hr,_⟩ := site.hit
  have nonempty := site.hit.used hr site.launch
  obtain ⟨s',z'',atEnd,next⟩ := track F site.launch arr hr (fun q => nonempty (Gate.clean q))
  obtain ⟨wait,u',site',_⟩ := (Gate.step H site.launch atEnd.gate.body atEnd.gate.regs next).resolve_left nonempty
  have cold : running s'.pc = false := by
    have phase := (Gate.selected atEnd.gate.ok site').2.1
    simp [Gate.visiting,Gate.retired,Gate.syncPC,Nat.beq_eq] at phase
    rcases phase with (h|h)|h|h|h|h <;> rw [h] <;> rfl
  obtain ⟨n,lt',nj,finish⟩ := atEnd.waited cold _ lt low r rec load
  have answered : ∃ m, i < m ∧ m < j ∧
      ∃ q, H.X.ev q = .own u (u,m) 2 (.asyncWait (.tc false)) := by
    rcases L with accepted|all
    · exact ⟨n,lt',nj,finish.done accepted site.launch arr nj⟩
    obtain ⟨v,l,w,pc,addr,m,ins,who,hw,agrees,offer⟩ := joint
    cases ld.symm.trans who
    cases Option.some.inj (rec.symm.trans hw)
    obtain ⟨a,h1,h2,resp⟩ := mate all ((follow (t:=u) H).same F all) site.launch rec load
      agrees offer lt' finish
    exact ⟨a,h1,h2.trans_lt nj,resp⟩
  obtain ⟨m,im,mj,q,completed⟩ := answered
  have arm : H.X.CompletedBy e q := by
    refine ⟨by rw [obj,acc?,he]; rfl, .inr ⟨d,.tcLd,⟨by rw [issueOf,he],by rw [asyncOp,ld]⟩,?_⟩⟩
    simp [TrackedByArm,completed,H.po ld completed (.inl im)]
  have left : H.X.Before e q := .single (.inl (.inr (.inr (.inl
    ⟨arm,fun h => by have := h.2; rw [Writes,acc?,he] at this; cases this⟩))))
  exact left.trans (.single (.inl (.inl
    ⟨.inr ⟨_,.inl arm⟩,H.po completed arr (.inl mj),.inr
      ⟨.inl (by rw [Writes,acc?,arr]; rfl),.inl (by simp [Exec.Reads,acc?,completed])⟩⟩)))

theorem before_release (F : Frame H) (L : LoadsMet H ∨ ∀ t, H.Present t)
    (joint : AgreedLoad H d)
    (he : H.X.ev e = .unit d ⟨[(some 1,.cell x row col)],.read .weak (.feed .tmem) v⟩)
    (free : FreeAt H x w) : H.X.Before e w := by
  obtain ⟨⟨u,i,r,s,ht,cta,hot,pos,ld,rec,low,load⟩,_,_⟩ := load_info F he
  have lane : u.2.2.val < 416 := by
    have allowed := pos.gate.ok
    rcases hot.2 with reg|reg <;> rw [reg] at allowed <;>
      simp only [Gate.allowed,Nat.beq_eq,Nat.blt_eq] at allowed <;> omega
  obtain ⟨t,j,k,b,s',ht',ct,place,pc,ev,_⟩ := free
  obtain ⟨m,lt,hit⟩ := place.closed (by rw [pc]; rfl)
  obtain ⟨q,y,hr,_⟩ := id hit
  have vis := H.visible_before ev lt hr
  obtain ⟨_,first⟩ := vis (j:=0) (k:=0) rfl
  have site : Gate.At H x t 1 m := ct ▸ Gate.located F ht' first hit.hit
  obtain ⟨a',arr⟩ := vis (j:=0) (k:=2)
    (x:=Gate.inc x (y.own 2)) (by rw [Gate.mark,site.word]; rfl)
  obtain ⟨z,seen⟩ := vis (j:=0) (k:=3)
    (x:=Gate.checkPhase x (y.own 2) (y.own 3)) (by rw [Gate.mark,site.word]; rfl)
  obtain ⟨n,b',value,return_,ack,prior,_⟩ := Gate.joined F site arr seen ht cta lane
  have before := (before_close F L joint he hot pos ld rec low load return_ ack).trans prior
  exact before.trans (.single (.inl (.inl ⟨.inl (by rw [Exec.blocks,acc?,seen]; rfl),
    H.po seen ev (.inl lt),.inl (by rw [acq,acc?,seen]; rfl)⟩)))

theorem cells_numeric (F : Frame H) (L : LoadsMet H ∨ ∀ t, H.Present t) : Numeric.Cells H := by
  intro x i j y d v he joint w l rf
  obtain ⟨wr,_,hit,mem⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,fp_unit he,List.map_singleton,List.mem_singleton] at mem
  subst l
  have ni := granted F he rf
  cases obj : (H.X.wv w).obj
  · rfl
  obtain ⟨_,free⟩ := cell_object F wr ni hit obj
  exact (H.ok.noThinAir y ((before_release F L joint he free).trans (.single (.inr (.inr ⟨_,rf⟩))))).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.cells_numeric
