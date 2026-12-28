import Kernels.MoeDispatch.Finish.Advertised
import Kernels.MoeDispatch.Finish.Warp
import Kernels.MoeDispatch.Combine.Pending

/-! # Answers at the final warp and at the flag

The elected warp agrees on its branch even with a pending wait. All
of its pass-barrier arrivals can therefore be counted. -/

namespace Lachesis.Dispatch.Stall
open Front Exec Finish Exchange Send

variable {S : Launches} {C : Calls} {σ : Stall S C} {D : σ.H.Sends}
    {n i k j m z : Nat} {t : S.Thread} {b : σ.E} {x y : Ev Location}
    {hk : t.1.val/8%6 = 1}

private theorem single (w : σ.Waiting t b) (ev : σ.X.ev b = .own t (t,i) k x)
    (ha : (D.path t).Aligned) (one : ((D.path t).recd i).own[k]? = some [y]) :
    σ.X.ev b = .own t (t,i) k y := by
  obtain ⟨l,h⟩ := σ.wait_own _ checks_pair ha w.1 ev
  rw [one,Option.bind_some] at h
  rw [← List.mem_singleton.mp (List.mem_of_getElem? h)]
  exact ev

private theorem shuffle_done {v : Told} (done : σ.H.Posted t i 0)
    (rec : (σ.H.runs t)[i]? = some (shuffle (S:=S) t m z v)) :
    ∃ a q k s v, σ.H.X.ev a = .own t q k
      (.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩) := by
  obtain ⟨a,ev⟩ := done (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none (v.own 0)⟩) (by rw [ownAt,rec,shuffle]; split <;> rfl)
  exact ⟨_,_,_,_,_,ev⟩

private theorem pass_done {v : Told} (done : σ.H.Posted t i 0)
    (rec : (σ.H.runs t)[i]? = some (pass (S:=S) t m v)) :
    ∃ a val, σ.H.X.ev a = .own t (t,i) 0
      (.acc ⟨[(S.prog.env t).meet full m],
        .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none val⟩) := by
  obtain ⟨a,ev⟩ := done (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full m],
      .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none (v.own 0)⟩)
    (by rw [ownAt,rec]; rfl)
  exact ⟨_,_,ev⟩

namespace Earliest

theorem shuffle_answer (a : σ.Earliest D n 8) (here : t.1.val/8 = n)
    (w : σ.Waiting t b) (hu : t.2.2.val < 32)
    (ev : let i := shuffleAt (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val
          σ.X.ev b = .own t (t,i) 1 x) : False := by
  have wait := single (D:=D) w ev (D.aligned t hk) (shuffle_wait (D.plan t hk) hk hu)
  rw [← peers (t:=t) σ.H hk] at wait
  apply σ.meet_answer (a.blocked t here b w) wait
  intro u l _ warp
  have hw : u.2.2.val < 32 := by omega
  have ku : u.1.val/8%6 = 1 := by rw [l,hk]
  obtain ⟨cut,done⟩ := a.posted (t:=u) (hk:=ku) (by rw [l,here]) (.shuffle hw)
  have recd := (D.path u).agree _ cut
  rw [Send.Plan.triggerAt,shuffle_at (D.plan u ku).post.path hw] at recd
  simpa only [l,beforeDone,firstMeet,hu,hw,↓reduceIte] using shuffle_done (σ:=σ) done recd

theorem pass_answer (a : σ.Earliest D n 9) (here : t.1.val/8 = n)
    (w : σ.Waiting t b) (hu : t.2.2.val < 32) (yes : (D.plan t hk).last.bid.chosen)
    (ev : let i := passAt (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val
          σ.X.ev b = .own t (t,i) 1 x) : False := by
  let p := D.plan t hk
  have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
  have idx : t.1.val = launch (t.1.val/48) 1 (t.1.val%8) := by unfold launch; omega
  obtain ⟨cut,done⟩ := a.posted here (hk:=hk) (.pass hu yes)
  have recd := (D.path t).agree _ cut
  rw [Send.Plan.triggerAt,pass_at p.post.path hu yes] at recd
  obtain ⟨_,_,he⟩ := pass_done (σ:=σ) done recd
  have won := (D.won (hk:=hk) hr idx hu he (by unfold passAt; split <;> omega)).mp yes
  have wait := single (D:=D) w ev (D.aligned t hk) (pass_wait p hk hu yes)
  rw [← peers (t:=t) σ.H hk] at wait
  apply σ.meet_answer (a.blocked t here b w) wait
  intro u l cta warp
  have hw : u.2.2.val < 32 := by omega
  have ku : u.1.val/8%6 = 1 := by rw [l,hk]
  have head : u.1.val/8 = n := by rw [l,here]
  have selected := a.selected (t:=u) (hk:=ku) (by decide) head hr (by rw [l]; exact idx)
    hw (by rw [cta]; exact won)
  obtain ⟨cut,done⟩ := a.posted head (hk:=ku) (.pass hw selected)
  have recd := (D.path u).agree _ cut
  rw [Send.Plan.triggerAt,pass_at (D.plan u ku).post.path hw selected] at recd
  obtain ⟨_,_,he⟩ := pass_done (σ:=σ) done recd
  simp only [l,beforeDone,firstMeet,hu,hw,↓reduceIte] at he ⊢
  exact ⟨_,_,_,_,_,he⟩

theorem poll_answer (a : σ.Earliest D n 10) (E : D.Election) (K : Clock σ.H)
    (cov : Covered σ.H 0 D.Sent) (A : Exchange.Side σ.H 1)
    (here : t.1.val/8 = n) (w : σ.Waiting t b)
    (hu : t.2.2.val < 8) (yes : (D.plan t hk).last.bid.chosen)
    (ev : let i := postAt (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val+24
          σ.X.ev b = .own t (t,i) 1 x) : False := by
  let p := D.plan t hk
  have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
  have idx : t.1.val = launch (t.1.val/48) 1 (t.1.val%8) := by unfold launch; omega
  obtain ⟨e,x,he⟩ := a.test here hu yes
  have word := p.flag_value K (D.aligned t hk) hr idx (by omega) yes he (by unfold p; omega)
  have wait := single (D:=D) w ev (D.aligned t hk) (p.poll_word hu yes)
  rw [word] at wait
  obtain ⟨g,hg⟩ := a.advertised E (by omega) (σ.H.contract.bound t.1) hu hr
  refine a.toRound.spin (Exchange.Side.both (D.side E K cov) A) (w:=g)
    (i:=2*(t.1.val/48)) (q:=(t,postAt p.triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val+24))
    (k:=1) (v:=p.last.flag.spin.own 1) here (idx.trans (Exchange.dispatch _ _).symm) hu hr w.1 ?_ ?_
  · rw [dispatch_offset]; exact wait
  rw [Exchange.Side.d_sent]; exact hg

end Earliest
end Lachesis.Dispatch.Stall
#print axioms Lachesis.Dispatch.Stall.Earliest.poll_answer
