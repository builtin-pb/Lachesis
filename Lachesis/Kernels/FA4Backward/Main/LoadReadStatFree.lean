import Kernels.FA4Backward.Main.LoadReadStatCover

/-! # Reuse of a statistics address forces an earlier consumer release -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}
  {w : Told} {d : Ev Place}


theorem Feed.Ticket.release_heard (ticket : z.Ticket false D t (block t) i k)
    (path : Evidence D H pos) (localEq : z.localWord = true)
    (wait : H.X.ev q = .own u (u,n) 1 (.acc ⟨sharedBytes (block u) (z.ready+8) 8,
      .read (.strong .acquire .cta) (.wait (.parity (m%2 == 0))) v⟩))
    (hu : Active D u) (cta : block t = block u)
    (ask : (plan D H pos).wait (.mb (block u) (z.ready+8)) m q) (lt : i < m) :
    ∃ e w, H.X.ev e = .own t (t,pos t (z.sendAt false D t i k)) 0
        (.acc ⟨sharedBytes (block t) (z.ready+8) 8,
          .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) w⟩) ∧
        H.X.BasePath e q := by
  classical
  rw [← cta] at ask
  have domain := z.full_or_empty false fun e => (ticket.kt e).1
  have bound : k < (Word.mode (.mb (block t) (z.offset false)) i).slots := by
    rw [z.slots false (block t) i fun e => (ticket.kt e).1]
    exact ticket.limit
  obtain ⟨e,pay,_,heard⟩ := ((path.proto.good H.ok q).wait ask).reached i lt k bound
  obtain ⟨w,z',d,c,other,eq,mark,eff⟩ := plan.load domain pay
  obtain ⟨rfl,eq'⟩ := Word.mb.inj eq
  obtain ⟨rfl,rfl⟩ := Feed.index_eq (show z.offset false = z'.offset d from eq')
  obtain rfl := ticket.unique other
  rw [show z.offset false = z.ready+8 from rfl,ticket.return_update] at eff
  obtain ⟨name,_,_,named,_,ct,_⟩ := H.graph
  cases eff with
  | remote d p diff same _ _ =>
    have eq := (Word.mb.inj same).1
    exact (diff eq.symm).elim
  | unit o op v own ev =>
    obtain ⟨_,_,_,_,_,_,hn,_⟩ := Prog.unit_name named ev
    rw [mark name named,Feed.stamp,ite_eq_right (by decide : ¬false=true),ite_eq_left localEq] at hn
    cases hn
  | localRmw w ev =>
    have ms : H.X.MorallyStrong e q := by
      refine MorallyStrong.of_strong ?_ ?_ ?_ ?_ ?_ ?_
      · simp [strong,scope?,acc?,ev,Op.scope?]
      · simp [strong,scope?,acc?,wait,Op.scope?]
      · rw [ctaOf_own ev,ctaOf_own wait,ct]
        exact Prod.ext (ticket.active.launch.trans hu.launch.symm) cta
      · rw [proxy_own ev,proxy_own wait]
      · rw [← cta] at wait
        exact (fp_own ev).trans (fp_own wait).symm
      rw [← cta] at wait
      exact (Exec.address_own ev).trans (Exec.address_own wait).symm
    exact ⟨e,w,ev,((heard ms).2 (by simp [rel,acc?,ev,Op.rel]) (by simp [acq,acc?,wait,Op.acq])).base
      (not_restrictedFence_acc ev) (not_restrictedFence_acc wait)⟩

theorem StatFill.release (w : StatFill D H pos u z j y) (path : Evidence D H pos)
    (lt : i < j) (issue : H.X.ev x = .own u (u,pos u (z.sendAt true D u j 1)) 0
      (.issue .bulkMb)) :
    ∃ t e v, Active D t ∧ block t = block u ∧ warp t = 4 ∧ lane t = 0 ∧
      i < work D t ∧
      H.X.ev e = .own t (t,pos t (z.sendAt false D t i 0)) 0
        (.acc ⟨sharedBytes (block t) (z.ready+8) 8,
          .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩) ∧
      ∃ f, H.X.ev f = .own u (u,pos u (z.pollAt true D u j+1)) 0
        (.fence (.proxy (.sp .shared))) ∧ H.X.BasePath e f ∧ H.X.BasePath f x := by
  have hu := w.ticket.active
  obtain ⟨t,⟨hv,clu,rank,tidEq⟩,_⟩ := D.rank_thread (t:=u) hu.launch
    (Nat.mod_lt (block u) Nat.two_pos) (show 128 < 512 by decide)
  rw [D.main u hu.launch,D.main_rank] at rank
  rw [D.main u hu.launch,(D.main_even _).1,(D.main_even _).1] at clu
  have cta : block t = block u := by omega
  have role : warp t = 4 := by unfold warp; rw [tidEq]
  have lane0 : lane t = 0 := by unfold lane; rw [tidEq]
  have valid : i < work D t := by rw [work_eq D cta]; exact lt_trans lt w.ticket.turn
  have localEq : z.localWord = true := by rcases w.kind with rfl|rfl <;> rfl
  have ticket := Feed.release_ticket (t:=t) (D:=D) ⟨hv⟩ (by omega) lane0 valid localEq
  rw [show warp t-4 = 0 by omega] at ticket
  obtain ⟨q,_,wait,ask⟩ := w.free path issue
  obtain ⟨e,v,ev,edge⟩ := ticket.release_heard path localEq wait hu cta ask lt
  have hw : warp u = 13 := by rcases w.kind with rfl|rfl <;> exact w.ticket.role
  obtain ⟨get,before⟩ := Feed.stat_fence hw w.ticket.turn (by omega) w.kind
  obtain ⟨f,hf⟩ := path.prior_fixed hu issue (z:=.fence (.proxy (.sp .shared))) get before
  have earlier := CausalPo.ordinary
    (H.po wait hf (.inl ((path.emb hu).mono (Nat.lt_succ_self _))))
    (by simp [tcgen05,wait]) (by simp [tcgen05,hf])
  have later := CausalPo.ordinary (H.po hf issue (.inl ((path.emb hu).mono before)))
    (by simp [tcgen05,hf]) (by simp [tcgen05,issue] <;> rfl)
  exact ⟨t,e,v,⟨hv⟩,cta,role,lane0,valid,ev,f,hf,edge.trans earlier.base,later.base⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.StatFill.release
