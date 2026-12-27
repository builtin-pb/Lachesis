import Kernels.MoeDispatch.Finish.Joined

/-! # A lane leaving the shuffle knows the real winner

The completed wait guarantees the offer even if the next recorded
event is a failure stage of this same instruction. Lane zero issued
its release increment before offering, unless its rank was empty. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Finish Warp Exchange

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {t u : S.Thread} {e : H.E} {i k j r : Nat} {x : Ev Location}

theorem arrived_before {hk : t.1.val/8%6 = 1} (lane : t.2.2.val = 0)
    (live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0)
    (he : H.X.ev e = .own t (t,i) k x)
    (lt : (D.plan t hk).triggerAt+9 < i) : D.Arrived t hk := by
  have g := done_at (D.plan t hk).post.path lane live
  obtain ⟨a,ha⟩ := (D.path t).earlier (D.aligned t hk) he g
    (b:=0) (y:=.acc ⟨heapBytes t.1.val (t.1.val%8) At.done 4,
      .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4)
        (some .ret) ((D.plan t hk).last.bid.done.told.own 0)⟩) ⟨0,rfl⟩ (.inl lt)
  exact ⟨a,_,ha⟩

private theorem source_step (D : H.Sends) {h : u.1.val/8%6 = 1}
    (lane : u.2.2.val = 0) {m b : Nat} {sm y o ins}
    (ord : m = Send.beforeDone (C.rows (u.1.val/48) (u.1.val%8)) u.2.2.val)
    (loc : (S.prog.env t).meet Lachesis.full m = (S.prog.env u).meet Lachesis.full m)
    (ha : H.X.ev e = .own u (u,b) 0 (.acc ⟨[(S.prog.env t).meet Lachesis.full m],
        .rmw sm .rendezvousArrive none y⟩))
    (off : ownAt H.runs u b 0 0 = some (.meet ((S.prog.env t).meet Lachesis.full m) o ins)) :
    o = ⟨Site.lastWarp,vote (C.rows (u.1.val/48) (u.1.val%8)) 0 (D.plan u h).last.bid.done⟩ ∧
      (C.rows (u.1.val/48) (u.1.val%8) ≠ 0 → D.Arrived u h) := by
  let p := D.plan u h
  let n := C.rows (u.1.val/48) (u.1.val%8)
  have small : u.2.2.val < 32 := by omega
  have hb := (D.aligned u h).seen ha
  rw [ownAt,(D.path u).agree _ hb,Option.bind_some,loc,ord] at off
  have eq : b = shuffleAt p.triggerAt n u.2.2.val := by
    exact Meet.equal p.walk (hb.trans_le ((D.path u).upper p.walk)) ⟨0,0,off⟩
      (shuffle_lt p small) ⟨0,0,shuffle_offer p small⟩
  subst b
  have arg := (Ev.meet.inj (Option.some.inj (off.symm.trans (shuffle_offer p small)))).2.1
  refine ⟨?_,fun live => arrived_before lane live ha ?_⟩
  · simpa only [lane] using arg
  · rw [shuffleAt,ite_eq_right (by simp [lane,n,live])]
    unfold p; omega

theorem source (D : H.Sends) {hk : t.1.val/8%6 = 1}
    (hw : t.2.2.val < 32) (he : H.X.ev e = .own t (t,i) k x)
    (after : let a := shuffleAt (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val
             a < i ∨ a = i ∧ 1 < k) :
    ∃ u : S.Thread, ∃ h, u.1.val = t.1.val ∧ u.2.1.val = t.2.1.val ∧ u.2.2.val = 0 ∧
      (D.plan t hk).last.bid.offers.ins 0 =
        some ⟨Site.lastWarp,vote (C.rows (t.1.val/48) (t.1.val%8)) 0 (D.plan u h).last.bid.done⟩ ∧
      (C.rows (t.1.val/48) (t.1.val%8) ≠ 0 → D.Arrived u h) := by
  let p := D.plan t hk
  let n := C.rows (t.1.val/48) (t.1.val%8)
  let a := shuffleAt p.triggerAt n t.2.2.val
  let m := Send.beforeDone n t.2.2.val
  let l := (S.prog.env t).meet Lachesis.full m
  have hi : a < (D.path t).cut := by
    have := (D.aligned t hk).seen he
    change a < i ∨ a = i ∧ 1 < k at after
    omega
  have me : ownAt H.runs t a 0 0 = some (.meet l
      ⟨Site.lastWarp,vote n t.2.2.val p.last.bid.done⟩ p.last.bid.offers.ins) := by
    rw [ownAt,(D.path t).agree _ hi,Option.bind_some]
    exact shuffle_offer p hw
  have ready : ownAt H.runs t a 1 0 = some (.acc ⟨[l],
      .read .weak (.wait (.reached 32)) (p.last.bid.offers.own 1)⟩) := by
    rw [ownAt,(D.path t).agree _ hi,Option.bind_some,shuffle_wait p hk hw]
    rfl
  obtain ⟨b,wait⟩ := H.earlier he after ready
  obtain ⟨u,e,d,sm,y,o,ins,idx,cta,warp,rem,arr,off⟩ := H.lane_joined wait 0
  have h : u.1.val/8%6 = 1 := by rw [idx,hk]
  have lane : u.2.2.val = 0 := by change u.2.2.val%32 = 0 at rem; omega
  have lane' : (S.prog.env u).lane = 0 := by
    apply Fin.ext
    change (S.prog.env u).tid % 32 = 0
    rw [History.env_tid,lane]
  have eq := (H.issued.2.1 _ _ _ _ _ _ _ me 0 o).mpr ⟨u,d,0,0,ins,off,lane'⟩
  have ord : m = Send.beforeDone (C.rows (u.1.val/48) (u.1.val%8)) u.2.2.val := by
    simp [m,n,idx,Send.beforeDone,Send.firstMeet,hw,lane]
  have loc : l = (S.prog.env u).meet Lachesis.full m := by
    unfold l
    rw [History.meet,History.meet,idx,cta,warp]
  obtain ⟨arg,present⟩ := source_step D (h:=h) lane ord loc arr off
  have dim : C.rows (u.1.val/48) (u.1.val%8) = n := by unfold n; rw [idx]
  have val := congrArg (fun b => Offer.mk Site.lastWarp (Finish.vote b 0 (D.plan u h).last.bid.done)) dim
  refine ⟨u,h,idx,cta,lane,eq.trans (congrArg some (arg.trans val)),?_⟩
  intro live
  exact present (by rw [idx]; exact live)

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.source
