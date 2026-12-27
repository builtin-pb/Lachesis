import Kernels.GatedDelta.ProtocolScope

/-! # At a task boundary, word 464 carries the preceding returns

The return in the epilogue belongs to the task's last use of 328.
The next task's rounded-state publication follows that epilogue in
the same thread. All 128 publications are needed by B's wait on 464.
This gives a causal lower bound even for a nonconsecutive query. -/

namespace Lachesis.GatedDelta.Protocol

open Front Exec.Ring

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {J : Journal H c} {a b q : H.E} {x : MbWord} {i j m p : Nat} {s : Place k c}
    {t : Thread k}

namespace Journal

theorem markAt.direct (h : J.markAt t i (.arrive x m p)) (kind : x = returned ∨ x = rounded) :
    signal (wp t) x p = none := by
  obtain ⟨hc,_,here,mark⟩ := h
  obtain ⟨j,z,pos,eq⟩ := locateTick (J.front hc) here mark
  let s : Place k c := ⟨wp t,ln t,J.elect t,j,z,Nat.mod_lt _ (by decide),pos.listed⟩
  have sel : s.Selected J.lead := ⟨H.setup.wp_lt t,rfl⟩
  have small : wp t < 8 := by
    change s.w < 8
    rcases kind with rfl | rfl
    · obtain ⟨small,seat,_⟩ := s.release eq sel
      omega
    · obtain ⟨_,hb,seat,word,_⟩ := s.arrived eq
      have name : s.tick.channel = .rounded := congrArg MbWord.channel word
      exact ((body_linked _ _ _ _ _ hb (by simp [seat])).2.2.2
        (by rw [name]; decide)).2.1
  rcases kind with rfl | rfl <;>
    simp [signal,returned,rounded,show wp t ≠ 8 by omega,show wp t ≠ 9 by omega,
      show wp t ≠ 10 by omega]

theorem markAt.before (h : J.markAt t i (.arrive returned m p)) {u y}
    (he : H.X.ev b = .own t (t,j) u y) (lt : i < j) :
    ∃ a, J.happened (.arrive returned m p) a ∧ H.X.po a b := by
  have direct := h.direct (.inl rfl)
  obtain ⟨r,hr,v,hv⟩ := h.record
  simp only [direct] at hv
  have hy : ownAt H.runs t i 0 0 = some (.acc ⟨mb t.1 returned.off,
      .rmw (.strong (.relaxed,.release) .cta) (returned.mode.upd p) (some .ret) v⟩) := by
    simp [ownAt,hr,hv]
  obtain ⟨a,ha⟩ := H.earlier he (.inl lt) hy
  obtain ⟨_,o,hp,hn,hh⟩ := Prog.own_name (names H) ha
  simp only [Prod.mk.injEq,true_and] at hp
  subst_vars
  have zero : o = 0 := by cases o <;> simp [ownAt,hr,hv] at hh ⊢
  subst o
  exact ⟨a,⟨_,_,h,by simp only [position,direct,hn]⟩,H.po ha he (.inl lt)⟩

theorem atEvent.priorReturn (h : J.atEvent s b) (thread : H.X.IsThread b)
    (path : s.EarlierOp (.arrive returned m p)) :
    ∃ a, J.happened (.arrive returned m p) a ∧ H.X.CausalPo a b := by
  have hb := h.happened rfl
  obtain ⟨_,_,hc,hw,hl,he,ht,e⟩ := h
  obtain ⟨_,_,mem,lt,eq⟩ := path
  obtain ⟨_,lt',mark⟩ := priorMark hc hw hl he ht mem lt eq
  obtain ⟨_,_,_,origin,iss,_⟩ := position_issuer e
  rcases iss with rfl | issue
  · obtain ⟨a,ha,po⟩ := mark.before origin lt'
    exact ⟨a,ha,ha.causal hb po⟩
  · obtain ⟨_,_,_,_,hy⟩ := thread
    simp [Exec.issueOf,hy] at issue

/-- The first publication of 464 from each lane of S has that lane's
last return of 328 in program order before it. -/
theorem previousPublication
    (h : J.happened (.arrive rounded (prior k c (i+1)) p) b)
    (hi : i+1 < tasks k c) :
    ∃ a, J.happened (.arrive returned (prior k c (i+1)+i) p) a ∧ H.X.CausalPo a b := by
  obtain ⟨s,here,hs⟩ := h.locate
  obtain ⟨_,hb,seat,word,phase⟩ := s.arrived hs
  have name : s.tick.channel = .rounded := congrArg MbWord.channel word
  obtain ⟨lo,up,sp,_⟩ := (body_linked _ _ _ _ _ hb (by simp [seat])).2.2.2
    (by rw [name]; decide)
  have pos := Option.some.inj (sp.symm.trans seat)
  have sj := ((s.turn hs).resolve_right (fun z => by cases z.1)).1
  have count := H.setup.chunks_pos c.isLt hi
  simp [name,Channel.turn,Channel.depth] at phase
  have idx := locate_unique (k := k) (c := c) (x := .rounded)
    (i := s.i) (l := i+1) (j := s.tick.j) (r := 0) sj count
    (by simp [offset,extra,phase])
  obtain ⟨_,_,mark,here'⟩ := h
  obtain ⟨_,he⟩ := mark.record.direct (mark.direct (.inr rfl)) here'
  exact here.priorReturn ⟨_,_,_,_,he⟩
    (s.priorFinish (i := i) (by omega) (by omega) lo up (by rw [prior]) (by omega))

end Journal

namespace ReturnWord

variable (W : ReturnWord J) (rules : J.plan.Rules H.X)

theorem after464
    (h : J.happened (.wait returned (m+1)) q) (here : J.atEvent s q)
    (query : s.op = .wait returned (m+1)) (hi : s.i = i+1)
    (hm : m = prior k c (i+1) + (i+1))
    (seen : s.EarlierOp (.wait rounded (prior k c (i+1)+1))) :
    (W.returns rules).Anchor m q := by
  obtain ⟨_,r,there,op,_,_,_,po,_⟩ := here.prior seen
  have hr := there.happened op
  have wait : J.plan.wait rounded (prior k c (i+1)+1) r := ⟨.inl (by decide),hr⟩
  have reached := ((rules.good H.ok r).wait wait).reached
  have live : i+1 < tasks k c := by
    rcases s.mem with ⟨ht,_⟩ | ⟨_,hd⟩
    · omega
    obtain ⟨_,hy,hb,phase⟩ := s.waiting query
    obtain ⟨_,_,hj,hu,_⟩ := drain_wait hd
    change s.tick.channel = .state at hy
    change s.tick.back = true at hb
    simp [hy,hb,Channel.turn,Channel.depth,hi] at hj phase
    omega
  have eq : m = prior k c (i+1) + i + 1 := by omega
  rw [eq] at h ⊢
  refine Returns.first_after_464 (R := W.returns rules) H.ok
    (show 128 ≤ rounded.mode.slots by decide)
    reached (hr.causal h (po _ _ query)) hr.wait h ?_
  intro l b hb
  obtain ⟨a,ha,ab⟩ := Journal.previousPublication hb.2 live
  exact ⟨hb.2.strong hr,(hb.2.update.modifies (Mode.upd_obj ..)).writes,
    a,(W.members a).mpr ⟨_,_,ha⟩,Fin.ext ha.slot.1,ha.slot.2,ab,ha.arrScope.2.2⟩

theorem anchored : (W.returns rules).Anchored := by
  intro m q pos h
  change J.happened (.wait returned (m+1)) q at h
  obtain ⟨s,here,hs⟩ := h.locate
  rcases s.returnPaths hs pos (fun _ hi => H.setup.chunks_pos c.isLt hi)
    with path | ⟨p,path⟩ | ⟨i,hi,hm,seen⟩
  · obtain ⟨_,r,there,op,_,_,_,po,_⟩ := here.prior path
    have hr := there.happened op
    exact .prior r hr (hr.causal h (po _ _ hs)).base
  · obtain ⟨_,_,_,_,_,_,ev⟩ := h.wait
    obtain ⟨a,ha,po⟩ := here.priorReturn ⟨_,_,_,_,ev⟩ path
    exact .own a ((W.members a).mpr ⟨_,_,ha⟩) ha.slot.2
      (H.ok.causalPo_cause po ha.arrScope.2.2 h.waitScope.2.2)
  · exact W.after464 rules h here hs hi hm seen

end ReturnWord
end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.ReturnWord.anchored
