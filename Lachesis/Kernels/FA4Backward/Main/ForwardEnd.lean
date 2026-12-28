import Kernels.FA4Backward.Main.ForwardTransfer

/-! # The two optional peer waits

Relinquishing the permit and freeing the cells each consist of
a warp rendezvous, an update by lane zero, then an optional wait
for the other rank. Neither lane zero waits for the other before
updating. Both updates of the same kind therefore suffice. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named Alloc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {i j k m n : Nat} {r : Record} {a : Act} {w : σ.E} {y : Ev Place} {f : Bool}

def ending (f : Bool) (D : Setup S) (t : S.Thread) :=
    if f then atFree D t else atStop D t

def release (f : Bool) (t : S.Thread) : Act :=
    if f then .dealloc t else .relinquish t

def changeAt (f : Bool) (q : Fin 2) : Alloc.Tag :=
    if f then .give q else .stop q

def expect (f : Bool) (q : Nat) : Cond :=
    if f then .freed q 0 16 else .relinquished q

theorem close_at (D : Setup S) (hw : warp t = 12) (j : Nat) :
    (actions D t)[atStop D t+j]? = (Issuer.close t ++ [fixed exitRecord])[j]? := by
  have order : actions D t =
      (((prologue D t ++ [firstAction t]) ++ Issuer.start t) ++
        Issuer.leg D t) ++ (Issuer.close t ++ [fixed exitRecord]) := by
    rw [issuer_path D hw,Issuer.program]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have len : (((prologue D t ++ [firstAction t]) ++ Issuer.start t) ++
        Issuer.leg D t).length = atStop D t := by
    simp only [atStop,atTake,List.length_append,List.length_singleton]
    rfl
  rw [order,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]

theorem release_at (D : Setup S) (hw : warp t = 12) (f : Bool) :
    (actions D t)[ending f D t]? = some (release f t) := by
  cases f
  · exact close_at D hw 0
  exact close_at D hw 8

private theorem early (ha : (actions D u)[j]? = some a)
    (same : point a = point (release f t)) : j = ending f D u := by
  cases f
  · obtain ⟨_,⟨_,_,bad⟩|⟨eq,_,_⟩|⟨_,_,bad⟩⟩ :=
      identify ha (x:=.check 1595 0) same rfl
    · cases bad
    · exact eq
    cases bad
  obtain ⟨_,⟨_,_,bad⟩|⟨_,_,bad⟩|⟨eq,_,_⟩⟩ :=
    identify ha (x:=.check 1609 (Nat.pair 512 0)) same rfl
  · cases bad
  · cases bad
  exact eq

def Prior (σ : Stall S) (D : Setup S) (f : Bool) : Prop :=
  ∀ t, Active D t → warp t = 12 → ∀ j < ending f D t, ¬Pending σ D t j


private theorem released (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12)
    (prior : Prior σ D f) (sh : shape t (release f t) (slot D t (ending f D t)) r)
    (wait : σ.Waiting t w) (blocked : σ.X.Blocked σ.D σ.G w)
    (ev : σ.X.ev w = .own t (t,i) k y)
    (atJ : (r.own[k]?).bind (·[j]?) = some y) :
    r.fails = false ∧ 2 ≤ k := by
  have atR := release_at D hw f
  have hit : ∃ x, point (release f t) = some x := by cases f <;> exact ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := hit
  have arr := arrival h before atR hx (prior _ h hw)
  have ready : ¬σ.WarpWait t (slot D t (ending f D t)) := by
    apply warp_ready h before atR hx
    intro u hu same n a ha hp _
    rw [early ha (hp.trans hx.symm)]
    exact prior _ hu (same.2.2.symm.trans hw)
  cases f
  · exact after_request (pc:=1595) (x:=0) (valid:=fun _ _ => true) (after:=giveUp t)
      (giveUp_clean t _) arr ready sh wait blocked ev atJ
  exact after_request (pc:=1609) (x:=Nat.pair 512 0) (valid:=fun _ _ => true)
    (after:=free t) (free_clean t _) arr ready sh wait blocked ev atJ

private theorem tail (sh : shape t (release f t) m r)
    (pass : r.fails = false) (past : 2 ≤ k)
    (wait : σ.Waiting t w) (ev : σ.X.ev w = .own t (t,i) k y)

    (atJ : (r.own[k]?).bind (·[j]?) = some y) :
    (lane t = 0 → 2 < k) ∧ ∃ v, σ.X.ev w = .own t (t,i) k
        (.acc ⟨[word (block t)],.read .weak (.wait (expect f (1-block t%2))) v⟩) := by
  have b := wait.1.2.1
  cases y <;> simp [blocks,acc?,ev] at b
  case acc z =>
    obtain ⟨q,rfl⟩ : ∃ q, k = q+2 := ⟨k-2,by omega⟩
    cases f
    · obtain ⟨v,p,_,rr⟩ := passed (giveUp_clean t _) sh pass
      by_cases lead : lane t = 0 <;> by_cases tail : p.num 0 = 0
      all_goals
        rcases q with _|_|q <;> cases j <;>
          simp [rr,giveUp,syncEvs,lead,bne_iff_ne,tail] at atJ
      all_goals subst z
      all_goals first | exact ⟨by omega,_,ev⟩ | cases b
    obtain ⟨v,p,_,rr⟩ := passed (free_clean t _) sh pass
    by_cases lead : lane t = 0 <;> by_cases tail : p.num 0 = 0
    all_goals
      rcases q with _|_|q <;> rcases j with _|_|j <;>
        simp [rr,free,syncEvs,lead,bne_iff_ne,tail] at atJ
    all_goals subst z
    all_goals first | exact ⟨by omega,_,ev⟩ | cases b


theorem late (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12)
    (prior : Prior σ D f) (p : Pending σ D t (ending f D t)) :
    ∃ i k w v r, (σ.runs t)[i]? = some r ∧ shape t (release f t) (slot D t (ending f D t)) r ∧
      r.fails = false ∧ (lane t = 0 → 2 < k) ∧ σ.Waiting t w ∧ σ.X.Blocked σ.D σ.G w ∧
      σ.X.ev w = .own t (t,i) k
        (.acc ⟨[word (block t)],.read .weak (.wait (expect f (1-block t%2))) v⟩) := by
  obtain ⟨a,ha,b,wait,bad,i,k,j,y,r,ev,hr,atJ,sh⟩ := p
  obtain rfl := Option.some.inj (ha.symm.trans (release_at D hw f))
  obtain ⟨pass,past⟩ := released h before hw prior sh wait bad ev atJ
  obtain ⟨lt,v,he⟩ := tail sh pass past wait ev atJ
  exact ⟨i,k,b,v,r,hr,sh,pass,lt,wait,bad,he⟩

theorem changed (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12)
    (lead : lane t = 0) (prior : Prior σ D f) (q : Fin 2) (rank : block t%2 = q.val) :
    ∃ a, Changed σ.H (block t) a (changeAt f q) := by
  have done : ∃ i r, (σ.H.runs t)[i]? = some r ∧
      shape t (release f t) (slot D t (ending f D t)) r ∧ r.fails = false ∧
      ∀ y, ownAt σ.H.runs t i 2 0 = some y → ∃ a, σ.H.X.ev a = .own t (t,i) 2 y := by
    rcases reached_action h before (release_at D hw f) (prior _ h hw) with visit|p
    · obtain ⟨i,r,hr,cov,sh,_,pass⟩ := visit _ (release_at D hw f)
      exact ⟨_,_,hr,sh,pass,fun _ atY => cov atY⟩
    obtain ⟨i,k,b,v,r,hr,sh,pass,lt,wait,_,ev⟩ := late h before hw prior p
    exact ⟨_,_,hr,sh,pass,fun _ atY => σ.before_wait wait.1 ev (.inr ⟨rfl,lt lead⟩) atY⟩
  obtain ⟨i,r,hr,sh,pass,seen⟩ := done
  cases f
  · obtain ⟨v,p,_,rr⟩ := passed (giveUp_clean t _) sh pass
    obtain ⟨a,ha⟩ := seen (.acc ⟨[word (block t)],
      .rmw .weak (.relinquish q.val) none (v.own 2)⟩)
      (by rw [ownAt,hr,rr]; simp only [giveUp,lead,rank,↓reduceIte]; rfl)
    exact ⟨a,t,i,0,v.own 2,ha,nofun⟩

  obtain ⟨v,p,_,rr⟩ := passed (free_clean t _) sh pass
  obtain ⟨a,ha⟩ := seen (.acc ⟨[word (block t)],
    .rmw .weak (.dealloc q.val 0 16) none (v.own 2)⟩)
    (by rw [ownAt,hr,rr]; simp only [free,lead,rank,↓reduceIte]; rfl)
  exact ⟨a,t,i,0,v.own 2,ha,nofun⟩

theorem end_progress (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12)
    (prior : Prior σ D f) : ¬Pending σ D t (ending f D t) := by
  intro p
  obtain ⟨i,k,b,v,_,_,_,_,_,_,bad,ev⟩ := late h before hw prior p
  let q : Fin 2 := ⟨1-block t%2,by omega⟩
  obtain ⟨u,hu,wu,lead,eq,side⟩ := pick_leader h q
  obtain ⟨a,ha⟩ := changed hu before wu lead prior q side
  have same : word (block u) = word (block t) := by
    rw [Alloc.word,Alloc.word,Loc.hand.inj (Prod.mk.inj eq.symm).2]
  have hq : Changed σ.H (block t) a (changeAt f q) := by
    simpa only [Changed,same] using ha
  have updates := (events D σ.sound (block t)).updates D (Handle.census D σ.sound)
  apply (Updates.answer D σ.hi σ.hx σ.hang σ.hp σ.ok updates ev ?_).not_blocked bad
  cases f
  · exact .inr (.inl ⟨q,v,a,rfl,hq⟩)
  exact .inr (.inr ⟨q,v,a,rfl,hq⟩)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.end_progress
