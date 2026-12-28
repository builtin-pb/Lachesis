import Kernels.FA4SplitContext.MatrixReservePath

/-! # In a stalled forward round W12 must post all its arrivals -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a}
  {i j k l n : Nat} {b : σ.E} {r : Record}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem status (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=12)
    (room : ∀ b, σ.Waiting t b → ∀ i d v, t.2.2.val=384 → σ.X.ev b = .own t (t,i) 2
      (.acc ⟨[(some 1,.alloc t.2.1.val 1)],.rmw .weak (.alloc d 16)
        (some (.wait (.room 16))) v⟩) → False) : Status σ.H t := by
  obtain ⟨tail,n,run⟩ := leading σ.frame (W15.election_stall _) ht hw
  let base := startup c f t (t.2.2.val/32)
  let set := adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128))
  let arg := Prepare.read 1360 (params t 17) c.batch
  let gate := named (S.prog.env t) 1363 2 416 true
  let xs := base ++ set :: arg :: initialGrant t :: gate :: tail
  let d := base.length
  have eq : startOf c t ++ tail = xs := by
    unfold xs base
    rw [hw]
    rfl
  rw [eq] at run
  have len : d+3 < xs.length := by simp [xs,d]
  have get0 : xs[d]?=some set := by simp [xs,d]
  have get1 : xs[d+1]?=some arg := by simp [xs,d]
  have get2 : xs[d+2]?=some (initialGrant t) := by simp [xs,d]
  have get3 : xs[d+3]?=some gate := by simp [xs,d]
  have num0 : meetings (xs.take d)=5 := by
    rw [show xs.take d = base by simp [xs,d]]
    simpa [base,setupCount,hw] using (setup_script σ.H ht (t.2.2.val/32)).total
  have num1 : meetings (xs.take (d+1))=6 := by
    rw [List.take_add_one,get0,W15.meetings_append,num0]
    rfl
  have num2 : meetings (xs.take (d+2))=6 := by
    rw [show d+2=d+1+1 by rfl,List.take_add_one,get1,W15.meetings_append,num1]
    rfl
  have num3 : meetings (xs.take (d+3))=7 := by
    rw [show d+3=d+2+1 by rfl,List.take_add_one,get2,W15.meetings_append,num2]
    rfl
  have zero : Gate.rank (t.2.2.val/32) (Gate.region 1363)=0 := by rw [hw]; rfl
  have allocated {j} (pre : Soft.Prefix σ.H t xs j) (lt : d+2 < j) :
      Posted σ.H t 0 ∧ (t.2.2.val=384 → Posted σ.H t 5) := by
    obtain ⟨_,_,_,_,_,_,hr,hs,ok,vis⟩ := pre.entry lt get2
    rw [num2] at hs
    exact reserved ht hr hs ok vis
  have both {j} (pre : Soft.Prefix σ.H t xs j) (lt : d+3 < j) : Status σ.H t := by
    obtain ⟨_,_,_,_,_,_,hr,hs,ok,vis⟩ := pre.entry lt get3
    rw [num3] at hs
    obtain ⟨a,b⟩ := allocated pre (by omega)
    obtain ⟨seen,arr⟩ := Soft.enter_visible σ.frame ht zero hr hs ok vis
    exact ⟨a,.inr ⟨b,.inr ⟨seen,.inr arr⟩⟩⟩
  rcases rnd.peers t ht with fin|⟨b,wait⟩
  · exact both (Soft.finished_prefix run fin) len
  obtain ⟨_,_,i,j,x,r,k,l,o,_,hx,after_,pre,hs,hr,ev,hit,block⟩ :=
    Soft.pending_record run rnd ht wait
  change d ≤ j at after_
  have denied := rnd.blocked t ht b wait
  rcases lt_or_ge (d+3) j with later|earlier
  · exact both pre later
  have place : j=d ∨ j=d+1 ∨ j=d+2 ∨ j=d+3 := by omega
  rcases place with rfl|rfl|rfl|rfl
  · cases Option.some.inj (get0.symm.trans hx)
    rw [num0] at hs
    exact (adjusted rnd ht hw.ge wait hs ev hit block).elim
  · cases Option.some.inj (get1.symm.trans hx)
    obtain ⟨_,rfl⟩ := hs
    cases k <;> cases l <;> simp at hit
    subst o; cases block
  · cases Option.some.inj (get2.symm.trans hx)
    rw [num2] at hs
    obtain ⟨post,miss|⟨lead,missing⟩⟩ := awaiting ht hw wait denied hr hs ev hit block (room b wait i)
    · exact ⟨post,.inl miss⟩
    exact ⟨post,.inr ⟨lead,.inl missing⟩⟩
  cases Option.some.inj (get3.symm.trans hx)
  rw [num3] at hs
  obtain ⟨post,lead⟩ := allocated pre (by omega)
  exact ⟨post,.inr ⟨lead,.inr (Soft.enter_wait σ.frame ht zero wait denied hr hs ev hit block)⟩⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.status
