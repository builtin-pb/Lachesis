import Kernels.FA4SplitContext.W15Early

/-! # Classification at a stalled grid

An unfinished scheduler lane has already met every earlier rendezvous.
At a meeting it needs an arrival missing from another lane. Otherwise
its dependencies are precisely publication and the last return.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {σ : Stall c S p f a} {b : σ.E} {stop n : Nat} {live : Bool}
  {xs : List (Entry Location)} {z : State} {P : Combine.Path σ.H t xs z n}

def Missing (H : History c S p f a) (x m : Nat) :=
  ¬∀ u : S.Thread, u.1.val = 1 → u.2.1.val=x → u.2.2.val/32=15 → Joined H u m

def Short (H : History c S p f a) (t : S.Thread) (stop : Nat) :=
  ∃ m, 6 ≤ m ∧ m < stop ∧ Through H t (m+1) ∧ Missing H t.2.1.val m

def Posted (H : History c S p f a) (x : Nat) :=
  ∃ e, Arrived H x false e

structure Reached (σ : Stall c S p f a) (t : S.Thread) (live : Bool) (stop : Nat) : Prop where
  exchanges : Through σ.H t stop
  posted : live = true → Released σ.H t
  returned : live = true → Posted σ.H t.2.1.val → ∃ e, Return σ.H t e
  finish : (live = true → Posted σ.H t.2.1.val ∧
    (arrivals σ.H t.2.1.val true).card = 512) → σ.Finished t

variable (D : Domains σ.H) (G : Setup σ.H) (R : Returns σ.H)
  (rnd : σ.Round 1) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
  (ready : Adjusting σ t)

include D G R rnd ht warp ready

set_option maxHeartbeats 1300000 in
theorem halt (A : Track σ.H t live stop xs) (good : Exact P) :
    Short σ.H t stop ∨ Reached σ t live stop := by
  rcases rnd.peers t ht with done|⟨b,wait⟩
  · have seen := Track.complete_seen good done
    refine .inr ⟨A.reaches seen ?_ le_rfl,
      fun yes => A.release_full seen ht warp yes ?_,
      fun yes _ => A.returned seen yes ?_,fun _ => done⟩
    · intro m _ _ _ k _ _ h _ _; exact (List.getElem?_eq_some_iff.mp h).1
    all_goals intro k hk; exact (List.getElem?_eq_some_iff.mp hk).1
  have blocked := rnd.blocked t ht b wait
  obtain ⟨i,j,x,r,k,l,o,point,hx,shape,kind,hr,ev,hit,block,rank,seen⟩ :=
    waiting_action A good rnd ht ready wait
  cases kind with
  | clear quiet =>
    obtain ⟨_,st,raw⟩ := Option.bind_eq_some_iff.mp hit
    have no := (quiet.2 _ _ shape).2 _ (List.mem_flatten.mpr
      ⟨_,List.mem_of_getElem? st,List.mem_of_getElem? raw⟩)
    cases block.symm.trans no
  | sync _ =>
    obtain ⟨joined,w,ev'⟩ := exchange_wait wait shape hr ev hit block
    obtain ⟨earlier,lt⟩ := A.before_sync seen hx
    refine .inl ⟨_,rank,lt,?_,?_⟩
    · intro m lo hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|sm
      · exact joined
      exact earlier m lo sm
    intro all
    refine σ.meet_answer_counted ?_ blocked ev' ?_
    · rw [History.meet,ht]
      exact counted σ.H _ _ _ _
    intro u hu ux uw
    exact all u ((congrArg Fin.val hu).trans ht) ux (uw.trans warp)

  | take =>
    obtain ⟨_,_,ew,test⟩ := parity_wait shape hr ev hit block
    exact (empty_answer G ht blocked wait.1 ew test
      (initial_empty A good D G R ht warp wait ev point hx (fun _ => le_rfl))).elim
  | hear =>
    obtain ⟨_,_,ew,test⟩ := parity_wait shape hr ev hit block
    have missing : ¬ Posted σ.H t.2.1.val := full_answer D G ht blocked wait.1 ew test
    refine .inr ⟨A.after_sync seen hx (Nat.ble_eq.mp rfl), fun yes => A.release_full seen ht warp yes ?_,
      fun _ posted => (missing posted).elim,fun all => (missing (all rfl).1).elim⟩
    intro k hk
    exact (tags_lt A.order hk hx).mpr (Nat.ble_eq.mp rfl)
  | drain =>
    obtain ⟨_,_,ew,test⟩ := parity_wait shape hr ev hit block
    cases live
    · exact (empty_answer G ht blocked wait.1 ew test
        (initial_empty A good D G R ht warp wait ev point hx (by simp))).elim
    refine .inr ⟨A.after_sync seen hx (Nat.ble_eq.mp rfl),fun yes => A.release_full seen ht warp yes ?_,
      fun yes _ => A.returned seen yes ?_,fun all =>
        (empty_answer G ht blocked wait.1 ew test (all rfl).2).elim⟩
    all_goals intro k hk; exact (tags_lt A.order hk hx).mpr (Nat.ble_eq.mp rfl)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.halt
