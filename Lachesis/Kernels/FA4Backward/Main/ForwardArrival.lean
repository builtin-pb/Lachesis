import Kernels.FA4Backward.Main.ForwardTransfer

/-! # Thirty-two arrivals and the leader's extra one

A received base or a written base alone does not wake up the
warp. The leader arrives a second time after its stores and its
optional wait. Keep the stage number to distinguish its two votes. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named Alloc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {i j k n m : Nat} {b : σ.E} {v : Val}

private theorem first (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12) :
    ∃ e i v, σ.H.X.ev e = .own t (t,i) 0
      (.acc ⟨[(S.prog.env t).meet full (slot D t (atTake D t))],
       .rmw .weak .rendezvousArrive none v⟩) := by
  have start : Past σ D t 0 := past h before hw (fun _ _ _ halt _ =>
    lt_of_lt_of_le (by decide) halt.past)
  obtain ⟨i,r,hr,sh,pass,seen⟩ := start
  obtain ⟨v,p,_,rr⟩ := passed (grant_clean t _) sh pass
  obtain ⟨e,he⟩ := seen (k:=0) (j:=1) (y:=.acc
    ⟨[(S.prog.env t).meet full (slot D t (atTake D t))],
     .rmw .weak .rendezvousArrive none (v.own 0)⟩)
    le_rfl (by rw [ownAt,hr,rr]; rfl)
  exact ⟨_,_,_,he⟩

private theorem done_arrival (h : Active D t) (before : σ.Earlier 1)
    (hw : warp t = 12) (lead : lane t = 0) :
    ∃ i r, (σ.H.runs t)[i]? = some r ∧ shape t (.alloc t) (slot D t (atTake D t)) r ∧
      r.fails = false ∧
      ∀ k, (block t%2 = 0 → k ≤ 8) → (block t%2 = 1 → k ≤ 5) →
      ∀ v, r.own[k]? = some [.acc ⟨[(S.prog.env t).meet full (slot D t (atTake D t))],
        .rmw .weak .rendezvousArrive none v⟩] →
      ∃ e, σ.H.X.ev e = .own t (t,i) k
        (.acc ⟨[(S.prog.env t).meet full (slot D t (atTake D t))],
         .rmw .weak .rendezvousArrive none v⟩) := by
  rcases reached_action h before (take_at D hw) (prior_common h before) with seen|pend
  · obtain ⟨i,r,hr,cov,sh,_,pass⟩ := seen _ (take_at D hw)
    refine ⟨_,_,hr,sh,pass,?_⟩
    intro k _ _ v eq
    exact cov (j:=0) (by rw [ownAt,hr]; simp [eq])
  obtain ⟨i,n,b,stop,late,w,wait⟩ := final_wait h before hw pend
  obtain ⟨r,hr,sh,pass⟩ := stop.record
  refine ⟨_,_,hr,sh,pass,?_⟩
  intro k even odd v eq

  have le : k ≤ n := by
    rcases Nat.mod_two_eq_zero_or_one (block t) with e|o
    · exact (even e).trans ((late lead).1 e)
    exact (odd o).trans (le_trans (by decide) ((late lead).2 o))
  have ne : k ≠ n := by
    rintro rfl
    obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
    obtain ⟨d,j,hq,_,atJ⟩ := Prog.own_name hn wait
    have di : d = i := congrArg Prod.snd hq.symm
    subst d
    cases j <;> simp [ownAt,hr,eq] at atJ
  exact stop.prior (j:=0) (lt_of_le_of_ne le ne) (by rw [ownAt,hr]; simp [eq])

private theorem extra (h : Active D t) (before : σ.Earlier 1)
    (hw : warp t = 12) (lead : lane t = 0) :
    ∃ e i k v, 0 < k ∧ σ.H.X.ev e = .own t (t,i) k
      (.acc ⟨[(S.prog.env t).meet full (slot D t (atTake D t))],
       .rmw .weak .rendezvousArrive none v⟩) := by
  obtain ⟨i,r,hr,sh,pass,done⟩ := done_arrival h before hw lead
  obtain ⟨u,p,_,rr⟩ := passed (grant_clean t _) sh pass
  rcases Nat.mod_two_eq_zero_or_one (block t) with e|o

  · by_cases tail : p.num 1 = 0
    · obtain ⟨j,hj⟩ := done 7 (by omega) (by omega) (u.own 5)
        (by simp [rr,grant,lead,e,tail,syncEvs])
      exact ⟨j,i,7,_,by decide,hj⟩
    obtain ⟨j,hj⟩ := done 8 (by omega) (by omega) (u.own 5)
      (by simp [rr,grant,lead,e,tail,syncEvs])
    exact ⟨j,i,8,_,by decide,hj⟩
  obtain ⟨j,hj⟩ := done 5 (by omega) (by omega) (u.own 5)
    (by simp [rr,grant,lead,o,syncEvs])
  exact ⟨j,i,5,_,by decide,hj⟩


theorem peers (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12)
    (hu : Active D u) (same : SameWarp t u) :
    (∃ e i v, σ.H.X.ev e = .own u (u,i) 0
        (.acc ⟨[(S.prog.env t).meet full (slot D t (atTake D t))],
         .rmw .weak .rendezvousArrive none v⟩)) ∧
    (lane u = 0 → ∃ e i k v, 0 < k ∧ σ.H.X.ev e = .own u (u,i) k
      (.acc ⟨[(S.prog.env t).meet full (slot D t (atTake D t))],
       .rmw .weak .rendezvousArrive none v⟩)) := by
  obtain ⟨j,y,ha,hp,eq⟩ := peer (take_at D hw) rfl same
  obtain ⟨wu,atJ⟩ := identify ha hp rfl
  have hit : j = atTake D u := by
    rcases atJ with ⟨p,_⟩|⟨_,_,bad⟩|⟨_,_,bad⟩
    · exact p
    · cases bad
    cases bad
  subst j
  have slotEq : (S.prog.env t).meet full (slot D t (atTake D t)) =
      (S.prog.env u).meet full (slot D u (atTake D u)) := by
    rw [shuffle_slot,shuffle_slot,eq,h.launch,hu.launch,same.2.1,same.2.2]
  rw [slotEq]
  exact ⟨first hu before wu,extra hu before wu⟩


theorem allocated (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12) :
    ¬ Pending σ D t (atTake D t) := by
  classical
  intro pending
  obtain ⟨i,k,b,stop,_,v,wait⟩ := final_wait h before hw pending
  rw [shuffle_slot] at wait
  let m := slot D t (atTake D t)
  let l := (some t.1.val, Loc.meet (block t) (warp t) full m)
  have counted : σ.H.X.Counted l := by
    unfold l
    rw [h.launch]
    exact Meeting.counted D σ.sound _ _ _ _
  let A := (Counted.finite σ.H.graph l).toFinset
  have hA (a) : a ∈ A ↔ σ.H.X.Arrival l a := by simp [A]
  have size : (job t).ℓ.nthreads % 32 = 0 := by rw [h.threads]
  have inside (q : Fin 32) : t.2.2.val/32*32 + q.val < S.launches[t.1].ℓ.nthreads := by
    have := q.isLt
    have := t.2.2.isLt
    unfold job at size
    omega
  let member (q : Fin 32) : S.Thread :=
    ⟨t.1,t.2.1,⟨t.2.2.val/32*32+q.val,inside q⟩⟩
  have inWarp (q : Fin 32) : SameWarp t (member q) :=
    ⟨rfl,rfl,by dsimp [warp,tid,member]; have := q.isLt; omega⟩
  have reached (q : Fin 32) := peers h before hw (u:=member q) ⟨h.launch⟩ (inWarp q)
  simp only [shuffle_slot] at reached

  have all (q : Fin 32) : ∃ a r w, σ.H.X.ev a = .own (member q) (member q,r) 0
      (.acc ⟨[l],.rmw .weak .rendezvousArrive none w⟩) := (reached q).1
  choose a r z has using all
  have leader : lane (member 0) = 0 := by dsimp [lane,tid,member]; omega
  obtain ⟨e,_,_,_,pos,he⟩ := (reached 0).2 leader
  have insideA : insert e (Finset.univ.image a) ⊆ A := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|mem
    · exact (hA _).mpr ⟨_,_,_,_,_,he⟩
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp mem
    exact (hA _).mpr ⟨_,_,_,_,_,has q⟩
  have inj : Function.Injective a := by
    intro q q' eq
    have same := has q
    rw [eq,has q'] at same
    have hl := congrArg (fun v : S.Thread => v.2.2.val) (Event.own.inj same).1
    dsimp [member] at hl
    exact Fin.ext (by omega)
  have other : e ∉ Finset.univ.image a := by
    intro mem
    obtain ⟨q,_,eq⟩ := Finset.mem_image.mp mem
    rw [← eq,has q] at he
    exact pos.ne (Event.own.inj he).2.2.1
  have le : 33 ≤ A.card := by
    have card := Finset.card_le_card insideA
    rw [Finset.card_insert_of_notMem other,Finset.card_image_of_injective _ inj,
      Finset.card_univ,Fintype.card_fin] at card
    exact card

  obtain ⟨w,ww,wl,last,val⟩ := σ.counted_last counted hA
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone l := inferInstance
  apply σ.answer stop.blocked ww wl last rfl val
  · intro l'; simp [In,fp_own wait,Ev.fp,lone.byte,l,m]
  simp [acc?,wait,Op.withVal,Op.answers,Cond.eval,le]

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.allocated
