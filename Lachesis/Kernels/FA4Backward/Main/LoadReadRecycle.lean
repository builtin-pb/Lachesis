import Kernels.FA4Backward.Main.LoadReadSupply

/-! # A source is reusable after wait_group.read 0

Only strip zero gets overwritten. Its elected lane commits,
waits for the read, fences and arrives at the second barrier. -/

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

theorem Transfer.reuse (z : Transfer D H pos t d s x)
    (path : Evidence D H pos) (w : Spill D H pos u d' s' j y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (lt : s < s') : H.X.Cause x y := by
  have := w.strip
  obtain rfl : s = 0 := by omega
  obtain rfl : s' = 1 := by omega
  obtain ⟨cta,eq,same⟩ := (z.bay hx).equal (w.bay hy).1
  subst d'
  obtain ⟨_,_,_,own⟩ := w.event
  have src := Final.right_gate D z.role z.grad
  have dst := Final.right_gate D w.role w.grad
  have phase := src.phase
  have sender := src.tag
  have seat := Final.seat z.role
  have bid : Final.bid t = Final.bid u := Fin.ext (congrArg (·+1) same)
  rw [bid] at phase sender seat
  have next : Final.rightAt D u d 0+1 < spillAt D u d 1 j := by
    have bound := Final.before_next D u z.grad
    unfold headAt at bound
    unfold spillAt
    omega
  obtain ⟨a,_,ev,via⟩ := path.publishes z.active w.active cta seat (Final.seat w.role)
    sender dst.tag (by rw [phase,dst.phase] <;> exact le_rfl) own (by simp [tcgen05,own]) next
  obtain ⟨arm,test,fit⟩ := Final.at_commit D z.role z.first z.chosen z.grad
  obtain ⟨q,hq⟩ := path.prior_fixed (z:=.fence (.proxy (.sp .shared))) z.active ev
    src.proxy (Nat.lt_succ_self _)
  obtain ⟨b,hb⟩ := path.prior_fixed (z:=.asyncWait (.groupRead 0)) z.active hq test fit
  obtain ⟨r,hr⟩ := path.prior_fixed (z:=.commitGroup true) z.active hb arm (Nat.lt_succ_self _)
  have tick := (path.emb z.active).mono
  have done := z.drain.commit hr (tick (Nat.lt_succ_self _)) hb (tick (Nat.lt_succ_self _))
  exact z.drain.reuse hx z.active own done hq
    (CausalPo.ordinary (H.po hb hq (.inl (tick fit))) (by simp [tcgen05,hb])
      (by simp [tcgen05,hq])).base
    ((CausalPo.ordinary (H.po hq ev (.inl (tick (Nat.lt_succ_self _))))
      (by simp [tcgen05,hq]) (by simp [tcgen05,ev,Named.arrive])).base.trans via)

theorem Transfer.from_tile (z : Transfer D H pos t d s x)
    (path : Evidence D H pos) (w : Writer D H pos u a i j y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (ne : y ≠ x) : H.X.Cause y x := by
  obtain ⟨_,_,_,store,hit⟩ := z.covered path hx
  have reach := (w.before_store store path hy hit).reach
  have next := (z.from_store path store hx hit le_rfl).2
  have left := w.page path.runs hy
  have right := z.drain.page D hx
  have cta := (w.contains path.runs hy).1.trans (z.bay hx).cta.symm
  rw [cta] at left
  exact .inl ((reach.path next).one_proxy ne (left.proxy.trans right.proxy.symm)
    (.inr (left.cta.trans right.cta.symm)) (left.address.trans right.address.symm))

theorem Spill.order (w : Spill D H pos t d s k x)
    (path : Evidence D H pos) (v : Spill D H pos u d' s' j y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (lt : s < s') : H.X.Cause x y := by
  obtain ⟨eu,ed,ej⟩ := w.meet_store v hx hy
  subst u d' j
  have := v.strip
  obtain rfl : s = 0 := by omega
  obtain rfl : s' = 1 := by omega
  obtain ⟨_,_,_,a⟩ := w.event
  obtain ⟨_,_,_,b⟩ := v.event
  have lt' : spillAt D t d 0 k < spillAt D t d 1 k := by
    have span := Final.before_next D t w.grad
    unfold rightAt leftAt headAt at span
    unfold spillAt
    omega
  have causal := CausalPo.ordinary (H.po a b (.inl ((path.emb w.active).mono lt')))
    (by simp [tcgen05,a]) (by simp [tcgen05,b])
  refine H.ok.base_cause causal.base (proxy_own a) (proxy_own b) ?_
  rw [Exec.address_own a,Exec.address_own b]
  simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact (Launches.address_own (by simp [FA4Causal.sm_eq]) _).trans
    (Launches.address_own (by simp [FA4Causal.sm_eq]) _).symm

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Transfer.reuse
#print axioms Lachesis.Backward.Main.Load.Spill.order
