import Kernels.FA4SplitContext.SoftEntrance

/-! # Reaching the transition from register adjustment to allocation -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile Exec
open Matrix.Gate (rank region)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {xs : List (Entry Location)} {i j k m n pc l : Nat} {r : Record}
  {o : Access Location Empty .thread}

def Leading (H : History c S p f a) (t : S.Thread) :=
  ∃ first second last tail n, rank (t.2.2.val/32) (region last)=0 ∧
    Corr.Fix.FitsRun H t (startup c f t (t.2.2.val/32) ++
      Prepare.read first (params t 17) c.batch ::
      adjust (S.prog.env t) second (some 1,.wg t.2.1.val (t.2.2.val/128)) ::
      Prepare.named (S.prog.env t) last 2 416 true :: tail) n

private theorem adjust_wait {w : Location} (ht : t.1.val=1) (wait : σ.Waiting t b)
    (blocked : σ.X.Blocked σ.D σ.G b)
    (hr : (σ.H.runs t)[i]?=some r)
    (hs : (adjust (S.prog.env t) pc w).shape m r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (block : o.op.blocks) :
    W15.Joined σ.H t m ∧ Missing σ.H t m := by
  obtain ⟨st,hst,ha⟩ := Option.bind_eq_some_iff.mp hit
  have delay := Pulse.adjust.delay hs hst _ (List.mem_of_getElem? ha) block
  cases delay with
  | peer send _ => exact ⟨posted wait send hr ev,peer_missing ht blocked ev⟩
  | group _ =>
    obtain ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ := hs <;> cases hst
  | test site => cases congrArg Entry.meets site

set_option maxHeartbeats 650000 in
theorem Leading.status (A : Leading σ.H t) (rnd : σ.Round 1) (ht : t.1.val=1) :
    EntryStatus σ.H t (setupCount (t.2.2.val/32)) := by
  obtain ⟨first,second,last,tail,n,zero,run⟩ := A
  let head_ := startup c f t (t.2.2.val/32)
  let read := Prepare.read first (params t 17) c.batch
  let set := adjust (S.prog.env t) second (some 1,.wg t.2.1.val (t.2.2.val/128))
  let gate := Prepare.named (S.prog.env t) last 2 416 true
  let xs := head_ ++ read :: set :: gate :: tail
  let d := head_.length
  let m := setupCount (t.2.2.val/32)
  have len : d+2 < xs.length := by simp [xs,d]
  have get0 : xs[d]?=some read := by simp [xs,d]
  have get1 : xs[d+1]?=some set := by simp [xs,d]
  have get2 : xs[d+2]?=some gate := by simp [xs,d]
  have count : meetings head_=m := by simpa [m,head_] using (setup_script σ.H ht (t.2.2.val/32)).total
  have num1 : meetings (xs.take (d+1))=m := by
    rw [List.take_add_one,get0]
    simp only [xs,d,List.take_append_of_le_length le_rfl,List.take_length,
      W15.meetings_append,count]
    rfl
  have num2 : meetings (xs.take (d+2))=m+1 := by
    rw [show d+2=d+1+1 by rfl,List.take_add_one,get1,W15.meetings_append,num1]
    rfl
  have firstSeen {i} (pre : Prefix σ.H t xs i) (lt : d+1 < i) : W15.Joined σ.H t m := by
    obtain ⟨_,_,_,_,_,_,_,shape,_,vis⟩ := pre.entry lt get1
    rw [num1] at shape
    exact Pulse.adjust.joined σ.clean shape rfl vis
  have both {i} (pre : Prefix σ.H t xs i) (lt : d+2 < i) : EntryStatus σ.H t m := by
    obtain ⟨_,_,_,_,_,_,hr,shape,ok,vis⟩ := pre.entry lt get2
    rw [num2] at shape
    obtain ⟨seen,arr⟩ := enter_visible σ.frame ht zero hr shape ok vis
    exact ⟨firstSeen pre (by omega),.inr ⟨seen,.inr arr⟩⟩
  rcases rnd.peers t ht with fin|⟨b,wait⟩
  · exact both (finished_prefix run fin) len
  obtain ⟨_,_,i,j,x,r,k,l,o,_,hx,after_,pre,hs,hr,ev,hit,block⟩ :=
    pending_record run rnd ht wait
  change d ≤ j at after_
  change xs[j]?=some x at hx
  change x.shape (meetings (xs.take j)) r at hs
  have denied := rnd.blocked t ht b wait
  rcases lt_or_ge (d+2) j with later|earlier
  · exact both pre later
  have place : j=d ∨ j=d+1 ∨ j=d+2 := by omega
  rcases place with rfl|rfl|rfl
  · cases Option.some.inj (get0.symm.trans hx)
    obtain ⟨_,rfl⟩ := hs
    cases k <;> cases l <;> simp at hit
    subst o; cases block
  · cases Option.some.inj (get1.symm.trans hx)
    rw [num1] at hs
    obtain ⟨seen,miss⟩ := adjust_wait ht wait denied hr hs ev hit block
    exact ⟨seen,.inl miss⟩
  cases Option.some.inj (get2.symm.trans hx)
  rw [num2] at hs
  exact ⟨firstSeen pre (by omega),.inr (enter_wait σ.frame ht zero wait denied hr hs ev hit block)⟩

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.Leading.status
