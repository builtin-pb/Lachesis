import Kernels.FA4SplitContext.MatrixReservePost

/-! # The three possible waits in tcgen05.alloc

The lane first needs its peers. The leader then needs room. Finally
everyone waits for the leader to post the extra credit. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a}
  {i j k l n : Nat} {b : σ.E} {r : Record}

set_option maxHeartbeats 1300000 in
theorem awaiting {o : Access Location Empty .thread}
    (ht : t.1.val=1) (hw : t.2.2.val/32=12) (wait : σ.Waiting t b)
    (block : σ.X.Blocked σ.D σ.G b)
    (hr : (σ.H.runs t)[i]?=some r) (hs : (initialGrant t).shape 6 r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (held : o.op.blocks)
    (room : ∀ d v, t.2.2.val=384 → σ.X.ev b = .own t (t,i) 2
      (.acc ⟨[(some 1,.alloc t.2.1.val 1)],.rmw .weak (.alloc d 16)
        (some (.wait (.room 16))) v⟩) → False) :
    Posted σ.H t 0 ∧ (Soft.Missing σ.H t 6 ∨
      (t.2.2.val=384 → Posted σ.H t 5) ∧ ¬Granted σ.H t) := by
  obtain ⟨s,u,d,rest,pc,meets,yes,rfl|⟨rfl,no⟩⟩ := hs
  swap
  · simp [StepOut.fail,meetEv] at hit
    rcases k with _|_|k <;> cases l <;> simp [meetEv] at hit
  have posted (lt : 0 < k) : Posted σ.H t 0 :=
    prior_post (l:=1) (v:=u.own 0) wait hr ev lt (by rw [← meets]; rfl)
  cases k with
  | zero =>
    cases l with
    | zero => cases hit
    | succ l =>
      cases l <;> cases hit
      cases held
  | succ k =>
    refine ⟨posted (Nat.zero_lt_succ _),?_⟩
    cases k with
    | zero =>
      cases l <;> cases hit
      rw [← meets]
      exact .inl (Soft.peer_missing ht block ev)
    | succ k =>
      unfold grant at yes
      by_cases winner : (S.prog.env t).leads = true
      · have lead : t.2.2.val=384 := by have := (leads σ.H ht).mp winner; omega
        simp only [if_pos winner] at yes
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp yes
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        rcases k with _|_|_|_|_|k <;> cases l <;> cases hit <;> try cases held
        · exact (room _ _ lead ev).elim
        refine .inr ⟨fun _ => prior_post (l:=0) (v:=u.own 5) wait hr ev
          (by decide) (by rw [← meets]; rfl),enough (i:=i) (k:=6) (v:=u.own 6) ht hw block ?_⟩
        rw [meets] at ev
        exact ev
      simp only [if_neg winner] at yes
      cases yes
      cases k <;> cases l <;> cases hit
      refine .inr ⟨fun h => (winner ((leads σ.H ht).mpr (by omega))).elim,enough (i:=i) (k:=2) (v:=u.own 6) ht hw block ?_⟩
      rw [meets] at ev
      exact ev

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.awaiting

