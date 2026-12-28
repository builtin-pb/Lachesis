import Kernels.FA4SplitContext.W15Role
import Kernels.FA4SplitContext.W15Lane
import Kernels.FA4SplitContext.Frame
import Kernels.FA4SplitContext.Stall
import Kernels.FA4SplitContext.PrepareAnswer

/-! # Meeting 5 at the register adjustment

Warps 12 to 15 reach the same adjustment after CTA barrier 0.
The only possible wait in this record follows that lane's warp arrival.
A refusal cannot be the wait and would fail if fully performed.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {σ : Stall c S p f a} {i j k m : Nat} {r : Record} {b : σ.E}

structure Approach (σ : Stall c S p f a) (t : S.Thread) (i : Nat) (r : Record) : Prop where
  at_ : (σ.H.runs t)[i]? = some r
  shape : (Tile.adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128))).shape 5 r
  before : ∀ e j k y, σ.X.ev e = .own t (t,j) k y → j < i → σ.D e

def Adjusting (σ : Stall c S p f a) (t : S.Thread) : Prop :=
  ∀ u : S.Thread, u.1=t.1 → u.2.1.val=t.2.1.val → u.2.2.val/32=t.2.2.val/32 →
    ∃ i r, Approach σ u i r

def Joined (H : History c S p f a) (t : S.Thread) (m : Nat) : Prop :=
  ∃ a q k s v, H.X.ev a = .own t q k
    (.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩)

theorem wait_pos (wait : σ.Waiting t b) :
    ∃ n k j y, σ.X.ev b = .own t (t,n) k y ∧ ownAt σ.H.runs t n k j = some y := by
  obtain ⟨u,q,k,y,ev⟩ := blocks_thread wait.1.2.1
  obtain rfl : u=t := by simpa [thOf,ev] using wait.2
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨n,j,rfl,_,hx⟩ := Prog.own_name hn ev
  exact ⟨n,k,j,y,ev,hx⟩

theorem stage_before {x : Ev Location}
    (wait : σ.X.WaitsAt σ.D b) (ev : σ.X.ev b = .own t (t,i) k x)
    (lt : j < i) (hr : (σ.H.runs t)[j]? = some r) : σ.H.Visible t j r := by
  intro n l y hit
  exact σ.before_wait wait ev (j:=l) (.inl lt) (by
    change ownAt σ.H.runs _ _ _ _ = _
    rw [ownAt,hr]
    exact hit)

theorem all_done (fin : σ.Finished t) : σ.H.Present t := by
  obtain ⟨q,d,w,he⟩ := fin
  intro i k j x at_
  obtain ⟨n,rfl,hr,len,rfl,_⟩ := σ.H.exit_pos he
  obtain ⟨r,h,hit⟩ := Option.bind_eq_some_iff.mp at_
  have small := (List.getElem?_eq_some_iff.mp h).1
  rcases lt_or_eq_of_le (show i ≤ n by omega) with lt|rfl
  · exact σ.H.earlier he (j:=j) (.inl lt) at_
  rw [ownAt,hr] at at_
  cases k <;> cases j <;> simp at at_
  subst x
  exact ⟨_,he⟩


theorem Approach.le {n : Nat} {y : Ev Location}
    (h : Approach σ t i r) (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,n) k y) : i ≤ n :=
  Nat.le_of_not_lt (fun lt => wait.1.1 (h.before b n k y ev lt))

theorem Approach.obstacle (h : Approach σ t i r)
    (wait : σ.Waiting t b) {y : Ev Location}
    (ev : σ.X.ev b = .own t (t,i) k y)
    (hit : ownAt σ.H.runs t i k j = some y) :
    k = 1 ∧ Joined σ.H t 5 ∧ ∃ v,
      y = .acc ⟨[(S.prog.env t).meet full 5],.read .weak
        (.wait (.reached ((S.prog.env t).peers full))) v⟩ := by
  have blocked := wait.1.2.1
  rw [ownAt,h.at_,Option.bind_some] at hit
  obtain ⟨s,v,_,hm,eq⟩ := h.shape
  rcases eq with rfl|⟨rfl,_⟩
  · obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    have le : k < 3 := (List.getElem?_eq_some_iff.mp hs).1
    interval_cases k <;> simp [syncEvs] at hs <;> subst st
    · have h := List.mem_of_getElem? hj
      simp at h
      rcases h with rfl|rfl <;> simp [meetEv,blocks,acc?,ev,Op.blocks] at blocked
    · obtain rfl := (List.mem_singleton.mp (List.mem_of_getElem? hj)).symm
      refine ⟨rfl,?_,v.own 1,by rw [hm]⟩
      obtain ⟨a,ha⟩ := σ.before_wait wait.1 ev (m:=i) (n:=0) (j:=1)
        (y:=.acc ⟨[(S.prog.env t).meet full 5],.rmw .weak .rendezvousArrive none (v.own 0)⟩)
        (.inr ⟨rfl,by decide⟩) (by
          change ownAt σ.H.runs t i _ _ = _
          rw [ownAt,h.at_,← hm]
          rfl)
      exact ⟨a,_,_,_,_,ha⟩
    have h := List.mem_of_getElem? hj
    simp at h; subst y
    simp [meetEv,blocks,acc?,ev,Op.blocks] at blocked
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  simp [StepOut.fail] at mem
  rcases mem with rfl|rfl <;> simp [meetEv,blocks,acc?,ev] at blocked

theorem Approach.joined (h : Approach σ t i r) (rnd : σ.Round 1) (ht : t.1.val = 1) :
    Joined σ.H t 5 := by
  have vis : σ.H.Visible t i r ∨ Joined σ.H t 5 := by
    rcases rnd.peers t ht with fin | ⟨b,wait⟩
    · exact .inl (History.Present.visible σ.H (all_done fin) h.at_)
    obtain ⟨n,k,j,y,ev,hit⟩ := wait_pos wait
    rcases (h.le wait ev).eq_or_lt with rfl | lt
    · exact .inr (h.obstacle wait ev hit).2.1
    exact .inl (stage_before wait.1 ev lt h.at_)
  rcases vis with yes|done
  · obtain ⟨s,v,_,hm,rfl|⟨rfl,_⟩⟩ := h.shape
    · obtain ⟨a,ha⟩ := yes (k:=0) (j:=1)
        (x:=.acc ⟨[(S.prog.env t).meet full 5],.rmw .weak .rendezvousArrive none (v.own 0)⟩)
        (by rw [← hm]; rfl)
      exact ⟨a,_,_,_,_,ha⟩
    obtain ⟨a,ha⟩ := yes (k:=1) (j:=0) (x:=.fail) rfl
    exact (σ.clean ⟨a,_,_,_,ha⟩).elim
  exact done

theorem adjust_progress (rnd : σ.Round 1) (ht : t.1.val = 1)
    (ready : Adjusting σ t) (h : Approach σ t i r)
    (wait : σ.Waiting t b) {n y} (ev : σ.X.ev b = .own t (t,n) k y)
    (hit : ownAt σ.H.runs t n k j = some y) : i < n := by
  rcases (h.le wait ev).eq_or_lt with rfl|lt
  · obtain ⟨rfl,_,_,rfl⟩ := h.obstacle wait ev hit
    exfalso
    refine σ.meet_answer_counted ?_ (rnd.blocked t ht b wait) ev ?_
    · rw [History.meet,ht]
      exact counted σ.H _ _ _ _
    intro u hu ux uw
    obtain ⟨_,_,ap⟩ := ready u hu ux uw
    exact ap.joined rnd ((congrArg Fin.val hu).trans ht)
  exact lt

theorem adjusted (rnd : σ.Round 1) (ht : t.1.val = 1)
    (ready : Adjusting σ t) (h : Approach σ t i r) : σ.H.Visible t i r := by
  rcases rnd.peers t ht with fin|⟨b,wait⟩
  · exact History.Present.visible σ.H (all_done fin) h.at_
  obtain ⟨n,k,j,y,ev,hit⟩ := wait_pos wait
  exact stage_before wait.1 ev (adjust_progress rnd ht ready h wait ev hit) h.at_

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.adjusted
