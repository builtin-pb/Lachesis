import Kernels.FA4Backward.Main.LoadReadBay
import Kernels.FA4Backward.Main.LoadReadCompare

/-! # Every source-store lane has reached the issue barrier -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


open Final (leftAt rightAt stageRound headAt issueAt)

variable {d d' : Grad} {s s' : Nat}

namespace Transfer

theorem drain (z : Transfer D H pos t d s x) :
    Draining H t (pos t (issueAt D t d s)) x := by
  obtain ⟨o,v,h,ev⟩ := z.event
  exact ⟨o,_,_,v,h,ev⟩

theorem published (z : Transfer D H pos t d s x) (path : Evidence D H pos)
    (hu : Active D u) (hw : 4 ≤ warp u ∧ warp u < 12)
    (cta : block u = block t) (eq : Final.group u = Final.group t)
    (issue : H.X.ev f = .own t (t,pos t (issueAt D t d s)) 0 (.issue .bulkGroup)) :
    ∃ a v, H.X.ev a = .own u (u,pos u (leftAt D u d s+1)) 2
      (Named.arrive (block t) (Final.bid t) v) ∧ H.X.BasePath a f := by
  have source := Final.left_gate D hw z.grad z.strip
  have sender := Final.seat hw
  have same : Final.bid u = Final.bid t := Fin.ext (congrArg (·+1) eq)
  have send := source.tag
  have phase := source.phase
  rw [same] at send phase sender
  have consume := Final.left_gate D z.role z.grad z.strip
  exact path.publishes hu z.active cta sender (Final.seat z.role)
    send consume.tag (by rw [phase,consume.phase] <;> exact le_rfl) issue (by rw [tcgen05,issue]; rfl)
    (by unfold issueAt; omega)

theorem from_store (z : Transfer D H pos t d s x) (path : Evidence D H pos)
    (w : Spill D H pos u d' s' j y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (le : s' ≤ s) :
    H.X.Cause y x ∧ H.X.BasePath y x := by
  obtain ⟨cta,grad,eq⟩ := (w.bay hy).1.equal (z.bay hx)
  subst d'
  obtain ⟨o,_,issue,read⟩ := z.event
  obtain ⟨_,_,_,spill⟩ := w.event
  obtain ⟨_,_,send,via⟩ := z.published path w.active w.role cta eq issue
  have edge := Final.left_gate D w.role w.grad z.strip
  have bound : spillAt D u d s' j < leftAt D u d s := by
    have lo := w.vector
    have hi := z.strip
    have lt := w.strip
    unfold spillAt leftAt
    rcases le.eq_or_lt with rfl|lt'
    · unfold headAt; omega
    obtain rfl : s' = 0 := by omega
    obtain rfl : s = 1 := by omega
    rw [← Final.before_next D u w.grad]
    unfold rightAt leftAt headAt
    omega
  have late := (path.emb w.active).mono (Nat.lt_succ_self (leftAt D u d s))
  obtain ⟨q,hq⟩ := path.prior_fixed (z:=.fence (.proxy (.sp .shared))) w.active send
    edge.proxy (Nat.lt_succ_self _)
  have reach := (CausalPo.ordinary (H.po hq send (.inl late))
    (by simp [tcgen05,hq]) (by simp [tcgen05,send,Named.arrive])).base.trans via
  have before := (path.emb w.active).mono bound
  have start := (CausalPo.ordinary (H.po spill hq (.inl before))
    (by simp [tcgen05,spill]) (by simp [tcgen05,hq])).base
  have tail : H.X.IssueEdge o x := ⟨obj_unit read,by rw [issueOf,read]⟩
  exact ⟨Draining.to_read issue read hx w.active cta spill hq before reach,
    start.trans (reach.trans tail.base)⟩

theorem covered (z : Transfer D H pos t d s x) (path : Evidence D H pos)
    (hx : H.X.In x (some 1,sm c p)) :
    ∃ u j y, Spill D H pos u d s j y ∧ H.X.In y (some 1,sm c p) := by
  obtain ⟨_,_,_,read⟩ := z.event
  rw [In,Load.source_fp read] at hx
  obtain ⟨l,hl,hp⟩ := mem_sharedBytes.mp hx
  obtain ⟨⟨u,j,r⟩,⟨hu,cta,low,high,hj,hr,spot⟩,_⟩ :=
    Final.owner z.active z.role d (show l/4 < 4096 by omega)
  change 4 ≤ warp u at low
  change warp u < 12 at high
  change j < 8 at hj
  change r < 4 at hr
  change Final.offset u d j + 4*r = Final.src t d+4*(l/4) at spot
  have same : Final.group u = Final.group t := by
    unfold Final.offset Final.src at spot
    omega
  obtain ⟨o,_,issue,_⟩ := z.event
  obtain ⟨_,_,send,_⟩ := z.published path hu ⟨low,high⟩ cta same issue
  have earlier : spillAt D u d s j < leftAt D u d s+1 := by
    unfold spillAt leftAt headAt
    omega
  have before := (path.emb hu).mono earlier
  obtain ⟨_,_,store,form,_⟩ := (path.emb hu).prior (i:=pos u (leftAt D u d s+1))
    ⟨_,_,_,send⟩ before (Final.at_write D ⟨low,high⟩ z.grad z.strip hj)
  obtain ⟨ws,rfl⟩ := form.1.1
  obtain ⟨v,hv⟩ := spill_event ws u (Final.offset u d j) hr
  obtain ⟨y,own⟩ := H.earlier send (n:=0) (j:=r)
    (z:=.acc ⟨sharedBytes (block u) (Final.offset u d j+r*4) 4,.write .weak v⟩)
    (.inl before) (by rw [ownAt,store]; exact hv)
  refine ⟨u,j,y,⟨hu,⟨low,high⟩,z.grad,z.strip,hj,r,hr,v,own⟩,?_⟩
  change block u = block t at cta
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ 4)]
  exact mem_sharedBytes.mpr ⟨l%4,by omega,by rw [cta,show Final.offset u d j+r*4+l%4 =
    Final.src t d + l by omega,hp]⟩

end Transfer
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Transfer.covered
