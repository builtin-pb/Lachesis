import Kernels.FA4Backward.Main.ForwardWatch

/-! # Ruling out an entire skipped fill or return phase

The expectation is local. A tensor return to either rank requires
the full word on the even CTA. That full word has a distinct vote
from the odd CTA, which requires the odd full word. These two steps
put the missing payment back on the warp of any suspended lane. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j c k : Nat} {b : Bool} {z : Load.Feed}

theorem feed_port (ok : z.Valid b (work D t) i) : z.offset (!b) ∈ Init.offsets := by
  cases b <;> cases z <;> first | decide | exact Bool.noConfusion (ok.2 rfl).1

private theorem present
    (full : (plan D σ.H pos).Full Word.mode (.mb c (z.offset b)) i)
    (port : z = .kt → b = true)
    (slot : k < (Word.mode (.mb c (z.offset b)) i).slots) :
    ∃ u, z.Ticket b D u c i k ∧ σ.H.Present u (pos u (z.postAt b D u c i k)) := by
  obtain ⟨a,arr⟩ := full _ slot
  obtain ⟨u,y,d,r,tick,eq,_,eff⟩ := plan.load (z.full_or_empty b port) arr
  obtain ⟨rfl,peq⟩ := Word.mb.inj eq
  obtain ⟨rfl,rfl⟩ := Load.Feed.index_eq peq
  obtain ⟨o,x,own,_⟩ := eff.root
  exact ⟨u,tick,o,_,x,own⟩

private theorem enough (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (w : Word) (i : Nat) : 0 < (Word.mode w i).slots :=
  Exec.Ring.Mode.valid_slots (prot.valid w i)

private theorem voted (z : Load.Feed) (loc : z.localWord = false) (even : c%2 = 0) :
    z.extra c 1 = true := by simp [Load.Feed.extra,loc,even]

private theorem vote_seat (z : Load.Feed) (loc : z.localWord = false) (even : c%2 = 0) :
    1 < (Word.mode (.mb c (z.offset true)) i).slots := by
  rw [z.slots _ _ _ (fun _ => rfl)]
  simp only [Load.Feed.count,↓reduceIte,z.nFull_eq,loc,Bool.false_eq_true,even]
  omega

variable (emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))

include emb in
private theorem earlier_payment
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X) (ne : z ≠ .kt)
    (full : (plan D σ.H pos).Full Word.mode (.mb c (z.offset b)) i)
    (slot : k < (Word.mode (.mb c (z.offset b)) i).slots)
    (lt : j < Load.Feed.phase (z.side b c k) i) :
    (plan D σ.H pos).Full Word.mode
      (.mb (z.fromBlock b c k) (z.offset (!z.side b c k))) j := by
  obtain ⟨a,arr⟩ := full _ slot
  have ha := plan.load (z.full_or_empty b (fun bad => (ne bad).elim)) arr
  obtain ⟨q,test,_⟩ := ha.prior (fun ⦃u⦄ h => emb u h) ne
  exact all_before prot (.inl test) lt

include emb in
private theorem local_full
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (ne : z ≠ .kt) (loc : z.localWord = false)
    (even : c%2 = 0)
    (full : (plan D σ.H pos).Full Word.mode (.mb c (z.offset true)) i) :
    (plan D σ.H pos).Full Word.mode (.mb (c+1) (z.offset true)) i := by
  have step := earlier_payment emb prot ne full (vote_seat z loc even) (j:=i) (by
    simp [Load.Feed.side,voted z loc even,Load.Feed.phase])
  simpa only [Load.Feed.side,voted z loc even,Load.Feed.fromBlock,
    Bool.not_true,Bool.not_false,↓reduceIte] using step

include emb in
private theorem empty_full
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X) (ne : z ≠ .kt)
    (paid : (plan D σ.H pos).Full Word.mode (.mb c (z.offset false)) i) :
    (plan D σ.H pos).Full Word.mode (.mb c (z.offset true)) i := by
  have step := earlier_payment emb prot ne paid (enough prot _ _)
    (j:=i) (Nat.lt_succ_self _)
  change (plan D σ.H pos).Full Word.mode
    (.mb (z.fromBlock false c 0) (z.offset true)) i at step
  cases loc : z.localWord
  · simp only [Load.Feed.fromBlock,loc,Bool.false_eq_true,↓reduceIte] at step
    by_cases e : c%2 = 0
    · simpa [e] using step
    have claim := local_full emb prot ne loc (by omega) step
    rwa [show c-c%2+1 = c by omega] at claim
  simpa [Load.Feed.fromBlock,loc] using step

include emb in
private theorem not_loaded (before : σ.Earlier 1)
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (h : Active D t) (hw : warp t = 13) (ne : z ≠ .kt)
    (lo : j ≤ ((Load.loadBook D t).turn (z.sectionNo (work D t) i)).length)
    (le : i < work D t → j ≤ z.slot true D t i + (if z = .qt ∨ 0 < i then 1 else 0))
    (test : PollAt D t (z.pageStart true D t i+j))
    (cur : Stopped σ D t (pos t) (z.pageStart true D t i+j)) :
    ¬(plan D σ.H pos).Full Word.mode (.mb (block t) (z.offset true)) i := by
  intro full
  obtain ⟨u,tick,seen⟩ := present full (fun _ => rfl) (enough prot _ _)
  have role := tick.role
  have own := tick.blockEq
  simp [Load.Feed.side,Load.Feed.fromBlock,Load.Feed.extra_zero] at role own
  have wu : warp u = 13 := role
  have sw : SameWarp t u := ⟨h.launch.trans tick.active.launch.symm,own.symm,hw.trans wu.symm⟩
  have lim : i < work D t := by rw [work_eq D sw.2.1]; exact tick.turn
  simp only [Load.Feed.postAt,Load.Feed.extra_zero,Bool.and_false,Bool.false_eq_true,
    ↓reduceIte] at seen
  exact (loader_later sw hw tick.turn ne lo (le lim)).not_ge
    (ceiling emb before h test cur sw seen)

include emb in
private theorem not_voted (before : σ.Earlier 1)
    (h : Active D t) (hw : warp t = 12) (odd : block t%2 ≠ 0)
    (loc : z.localWord = false) (ne : z ≠ .kt)
    (test : PollAt D t (z.pollAt false D t i))
    (cur : Stopped σ D t (pos t) (z.pollAt false D t i)) :
    ¬(plan D σ.H pos).Full Word.mode (.mb (block t-block t%2) (z.offset true)) i := by
  intro full
  have even : (block t-block t%2)%2 = 0 := by omega
  obtain ⟨u,tick,seen⟩ := present full (fun _ => rfl) (vote_seat z loc even)
  have role := tick.role
  have own := tick.blockEq
  simp [Load.Feed.side,Load.Feed.fromBlock,voted z loc even,Load.Feed.roleOf,loc] at role own
  have sw : SameWarp t u := ⟨h.launch.trans tick.active.launch.symm,by omega,hw.trans role.symm⟩
  simp only [Load.Feed.postAt,voted z loc even,Bool.and_true,↓reduceIte] at seen
  exact (voted_later h hw odd loc ne sw tick.turn).not_ge
    (ceiling emb before h test cur sw seen)

private def observing (z : Load.Feed) (t : S.Thread) :=
  if z.localWord then warp t-4 else 0

include emb in
private theorem not_returned (before : σ.Earlier 1)
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (h : Active D t) (role : z.roleOf false t) (ne : z ≠ .kt)
    (test : PollAt D t (z.pollAt false D t i))
    (cur : Stopped σ D t (pos t) (z.pollAt false D t i)) :
    ¬(plan D σ.H pos).Full Word.mode (.mb (block t) (z.offset false)) i := by
  intro full
  have need : z.localWord = true ∨ block t%2 = 0 := by
    by_contra bad
    have loc : z.localWord = false := Bool.eq_false_iff.mpr (fun e => bad (.inl e))
    have hw : warp t = 12 := by simpa [Load.Feed.roleOf,loc] using role
    have prev := earlier_payment emb prot ne full (enough prot _ _) (j:=i) (Nat.lt_succ_self _)
    apply not_voted emb before h hw (fun e => bad (.inr e)) loc ne test cur
    simpa [Load.Feed.fromBlock,Load.Feed.side,loc] using prev
  have seat : observing z t < (Word.mode (.mb (block t) (z.offset false)) i).slots := by
    rw [z.slots _ _ _ (fun bad => (ne bad).elim)]
    cases loc : z.localWord <;>
      simp [observing,Load.Feed.count,Load.Feed.roleOf,loc] at role ⊢ <;> omega
  obtain ⟨u,tick,seen⟩ := present full (fun bad => (ne bad).elim) seat
  have who := tick.chosen
  have oth := tick.role
  have own := tick.blockEq
  have sw : SameWarp t u := by
    refine ⟨h.launch.trans tick.active.launch.symm,?_⟩
    cases loc : z.localWord <;>
      simp [Load.Feed.fromBlock,Load.Feed.selected,Load.Feed.roleOf,Load.Feed.side,
        observing,loc] at own who oth role need <;> constructor <;> omega
  exact (consumer_later h role sw tick).not_ge (ceiling emb before h test cur sw seen)

include emb in
theorem feed_debt (before : σ.Earlier 1)
    (h : Active D t) (role : z.roleOf b t) (ok : z.Valid b (work D t) i)
    (cur : Stopped σ D t (pos t) (z.pollAt b D t i)) :
    ∃ n, n+1 = Load.Feed.phase b i ∧
      ¬(plan D σ.H pos).Full Word.mode (.mb (block t) (z.offset (!b))) n := by
  by_contra! complete
  have get := Load.Feed.poll_get h role ok
  have over := skipped (m:=Load.Feed.phase b i) (c:=block t)
    emb (feed_port ok) get cur complete
  have prot := plan.protocol emb (fun _ hu => Cluster.from_embeddings emb hu) σ.sound
  have test : PollAt D t (z.pollAt b D t i) := ⟨_,_,_,_,_,feed_port ok,get⟩
  cases b
  · change (plan D σ.H pos).Full Word.mode (.mb (block t) (z.offset true)) (i+1) at over
    have ne : z ≠ .kt := by
      intro eq
      obtain ⟨u,tick,_⟩ := present over (fun _ => rfl) (enough prot _ _)
      exact Nat.succ_ne_zero _ (tick.kt eq).2
    have step := earlier_payment emb prot ne over (enough prot _ _) (j:=i) (by
      simp [Load.Feed.side,Load.Feed.extra_zero,Load.Feed.phase])
    apply not_returned emb before prot h role ne test cur
    simpa [Load.Feed.fromBlock,Load.Feed.side,Load.Feed.extra_zero] using step
  have ne : z ≠ .kt := fun bad => Bool.noConfusion (ok.2 bad).1
  exact not_loaded emb before prot h role ne
    (List.getElem?_eq_some_iff.mp (Load.Feed.poll_index h ok)).1.le
    (fun _ => Nat.le_add_right _ _) test cur (empty_full emb prot ne over)

include emb in
theorem probe_debt (before : σ.Earlier 1)
    (h : Active D t) (hw : warp t = 13) (ok : z.Probe (work D t) i)
    (cur : Stopped σ D t (pos t) (z.probeAt D t i)) :
    ∃ n, n+1 = i ∧ ¬(plan D σ.H pos).Full Word.mode (.mb (block t) z.ready) n := by
  by_contra! complete
  have get := Load.Feed.probe_get h hw ok
  have port : z.ready ∈ Init.offsets := by cases z <;> decide
  have over := skipped (m:=i) (c:=block t) emb port get cur complete
  have prot := plan.protocol emb (fun _ hu => Cluster.from_embeddings emb hu) σ.sound
  have ne : z ≠ .kt := fun bad => Bool.noConfusion (ok.valid.2 bad).1
  refine not_loaded emb before prot h hw ne
    (List.getElem?_eq_some_iff.mp (Load.Feed.probe_index h ok)).1.le ?_
    ⟨_,_,_,_,_,port,get⟩ cur over
  intro hi
  have shift : z = .qt ∨ 0 < i := ok.imp And.left (fun e => e.2.1)
  simp [Load.Feed.probeSlot,hi.ne,shift]

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.feed_debt
#print axioms Lachesis.Backward.Main.Forward.probe_debt
