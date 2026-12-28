import Kernels.FA4Backward.Main.NamedReady
import Kernels.FA4Backward.Main.ForwardIndex

/-! # Warp 12 at the paired allocator

By the end of the common path, every lane of the issuing warp
can reach the request. If a lane is still waiting there, it is
already past the instruction's own warp rendezvous. Number the
remaining waits and give the exact test used at each stage. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named Alloc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {i j k m n pc x : Nat} {r : Record} {a : Act} {w : σ.E} {y : Ev Place}

open private no_pending from Kernels.FA4Backward.Main.NamedProgress in
theorem prior_common (h : Active D t) (before : σ.Earlier 1) :
    ∀ i < atTake D t, ¬Pending σ D t i := by
  intro i lt p
  have le : i ≤ (prologue D t).length := Nat.le_of_lt_succ lt
  obtain ⟨x,atI,_⟩ := p.early h le
  exact no_pending D before _ t h i x atI rfl p

theorem taking (h : Active D t) (before : σ.Earlier 1) (hw : warp t = 12) :
    ¬σ.WarpWait t (slot D t (atTake D t)) := by
  apply warp_ready h before (take_at D hw) rfl
  intro u hu same j y atJ hp _
  obtain ⟨_,casesJ⟩ := identify atJ hp rfl
  rcases casesJ with ⟨rfl,_⟩|⟨_,_,bad⟩|⟨_,_,bad⟩
  · exact prior_common hu before
  · cases bad
  cases bad

theorem after_request
    {after : Nat → Told → Pick → List (List (Ev Place))}
    {valid : Told → Pick → Bool}
    (clean : ∀ v p, Simple (after m v p))
    (arr : σ.H.Arrived t m) (ready : ¬σ.WarpWait t m)
    (hr : shape t (request t pc x after valid) m r)
    (wait : σ.Waiting t w) (blocked : σ.X.Blocked σ.D σ.G w)
    (ev : σ.X.ev w = .own t (t,i) k y)
    (atJ : (r.own[k]?).bind (·[j]?) = some y) :
    r.fails = false ∧ 2 ≤ k := by
  have b := wait.1.2.1
  cases y <;> simp [blocks,acc?,ev] at b
  case acc z =>
    obtain ⟨⟨v,p,_,rfl⟩,_⟩ := hr
    unfold sync at atJ
    dsimp only at atJ
    split at atJ
    · next ok =>
      refine ⟨(sync_pass (clean _ _)).mpr ok,?_⟩
      rcases k with _|_|k
      · rcases j with _|_|j <;> simp [syncEvs,meetEv] at atJ
        subst z; cases b
      · cases j <;> simp [syncEvs] at atJ
        subst z; exact (ready ⟨arr,_,_,_,blocked,ev⟩).elim
      omega
    rcases k with _|_|k <;> rcases j with _|j <;> simp [meetEv] at atJ


/-- A stopped grant has a real record and a strict stage prefix.
No claim that the prefix includes any of the other CTA's actions. -/
structure Halt (σ : Stall S) (D : Setup S) (t : S.Thread) (i k : Nat) (b : σ.E) : Prop where
  active : Active D t
  issuer : warp t = 12
  wait : σ.Waiting t b
  blocked : σ.X.Blocked σ.D σ.G b
  record : ∃ r, (σ.runs t)[i]? = some r ∧ shape t (.alloc t) (slot D t (atTake D t)) r ∧
    r.fails = false
  hereAt : ∃ y, σ.X.ev b = .own t (t,i) k y
  past : 2 ≤ k

inductive Test (σ : Stall S) (t : S.Thread) (m i k : Nat) (b : σ.E) : Prop where
  | room {p v} (lead : lane t = 0) (even : block t%2 = 0) (atK : k = 2)
      (ev : σ.X.ev b = .own t (t,i) 2 (.acc ⟨[word (block t)],
        .rmw .weak (.alloc p 16) (some (.wait (.room 16))) v⟩))
  | initial {v} (lead : lane t = 0) (even : block t%2 = 0) (atK : k = 4)
      (ev : σ.X.ev b = .own t (t,i) 4 (.acc ⟨[hand (block t)],
        .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) v⟩))
  | reset {v} (lead : lane t = 0) (even : block t%2 = 0) (atK : k = 7)
      (ev : σ.X.ev b = .own t (t,i) 7 (.acc ⟨[hand (block t)],
        .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) v⟩))
  | receive {v} (lead : lane t = 0) (odd : block t%2 = 1) (atK : k = 2)
      (ev : σ.X.ev b = .own t (t,i) 2 (.acc ⟨[hand (block t)],
        .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩))
  | finish {v} (late : lane t = 0 →
        (block t%2 = 0 → 8 ≤ k) ∧ (block t%2 = 1 → 6 ≤ k))
      (ev : σ.X.ev b = .own t (t,i) k (.acc ⟨[(S.prog.env t).meet full m],
        .read .weak (.wait (.reached 33)) v⟩))

private theorem test (hr : shape t (.alloc t) m r) (pass : r.fails = false)
    (past : 2 ≤ k) (wait : σ.Waiting t w)
    (ev : σ.X.ev w = .own t (t,i) k y)
    (atJ : (r.own[k]?).bind (·[j]?) = some y) : Test σ t m i k w := by
  have b := wait.1.2.1
  cases y <;> simp [blocks,acc?,ev] at b
  case acc z =>
    obtain ⟨v,p,_,rr⟩ := passed (grant_clean t m) hr pass
    obtain ⟨q,rfl⟩ : ∃ q, k = q+2 := ⟨k-2,by omega⟩
    simp only [rr,syncEvs,List.cons_append,List.nil_append,List.getElem?_cons_succ] at atJ
    change ((grant t m v p)[q]?).bind (·[j]?) = some (.acc z) at atJ

    by_cases lead : lane t = 0
    · rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
      · by_cases tail : p.num 1 = 0
        all_goals
          rcases q with _|_|_|_|_|_|_|_|q <;> cases j <;>
            simp [grant,lead,even,tail] at atJ
        all_goals subst z
        all_goals first
          | exact .room lead even rfl ev
          | exact .initial lead even rfl ev
          | exact .reset lead even rfl ev
          | exact .finish (by omega) ev
          | cases b
      rcases q with _|_|_|_|_|q <;> cases j <;> simp [grant,lead,odd] at atJ
      all_goals subst z
      all_goals first
        | exact .receive lead odd rfl ev
        | exact .finish (by omega) ev
        | cases b
    cases q <;> cases j <;> simp [grant,lead] at atJ
    subst z
    exact .finish (by intro; contradiction) ev

theorem stopped (h : Active D t) (before : σ.Earlier 1) (issuer : warp t = 12)
    (p : Pending σ D t (atTake D t)) :
    ∃ i k b, Halt σ D t i k b ∧ Test σ t (slot D t (atTake D t)) i k b := by
  obtain ⟨a,ha,b,wait,bad,i,k,j,y,r,ev,hr,atJ,sh⟩ := p
  obtain rfl := Option.some.inj (ha.symm.trans (take_at D issuer))
  have arr := arrival h before (take_at D issuer) rfl (prior_common h before)
  obtain ⟨pass,past⟩ := after_request (pc:=761) (x:=Nat.pair 512 (base t + 288))
    (valid:=permit t) (after:=grant t) (grant_clean t _) arr (taking h before issuer)
    sh wait bad ev atJ
  exact ⟨i,k,b,⟨h,issuer,wait,bad,⟨r,hr,sh,pass⟩,⟨y,ev⟩,past⟩,
    test sh pass past wait ev atJ⟩

theorem Halt.prior (stop : Halt σ D t i k w) {j n : Nat} {z : Ev Place}
    (lt : n < k) (atN : ownAt σ.runs t i n j = some z) :
    ∃ e, σ.H.X.ev e = .own t (t,i) n z := by
  obtain ⟨_,ev⟩ := stop.hereAt
  exact σ.before_wait stop.wait.1 ev (.inr ⟨rfl,lt⟩) atN

theorem Halt.granted (stop : Halt σ D t i k w) : Handle.Grant σ.H t i := by
  obtain ⟨r,hr,sh,pass⟩ := stop.record
  exact ⟨_,_,hr,sh,pass⟩

theorem Halt.present (stop : Halt σ D t i k w) : σ.H.Present t i := by
  obtain ⟨m,r,hr,h,pass⟩ := stop.granted
  obtain ⟨v,p,_,rr⟩ := passed (grant_clean t m) h pass
  obtain ⟨e,he⟩ := stop.prior (n:=0) (j:=0) (lt_of_lt_of_le (by decide) stop.past)
    (z:=.meet ((S.prog.env t).meet full m) ⟨761,Nat.pair 512 (base t+288)⟩ v.ins)
    (by change ownAt σ.H.runs t i 0 0 = _; rw [ownAt,hr,rr]; rfl)
  exact ⟨_,_,_,he⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.stopped
