import Kernels.FA4Backward.Main.SitesAll
import Kernels.FA4Backward.Main.Cluster

/-! # What an instruction contributes to a meeting counter

Even a partial record suffices to classify accesses. A fully covered,
successful record contributes the lane's arrival. The allocator can
contribute one more, which is why we distinguish a wait for 33 from
the ordinary wait for the launched lanes. -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Script Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {m pc x : Nat}
  {v : Told} {a : Act} {ord test : Bool} {tail : List (List (Ev Place))}

def Expected (t : S.Thread) (m : Nat) (b : Lachesis.Access Place Empty .thread) : Prop :=
  (∃ s v, b = ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩) ∨
  ∃ s n v, b = ⟨[(S.prog.env t).meet full m],.read s (.wait (.reached n)) v⟩ ∧
    (n = (S.prog.env t).peers full ∨ n = 33)

def Allowed (t : S.Thread) (m : Nat) (stages : List (List (Ev Place))) : Prop :=
  ∀ st ∈ stages, ∀ b, Ev.acc b ∈ st → (S.prog.env t).meet full m ∈ b.fp → Expected t m b

structure RecordOK (t : S.Thread) (m : Nat) (r : Record) : Prop where
  any : Allowed t m r.own
  sent : r.fails = false → ∃ st ∈ r.own, ∃ s v,
    Ev.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩ ∈ st
  prior : ∀ (k j : Nat) (b : Lachesis.Access Place Empty .thread),
    (r.own[k]?).bind (·[j]?) = some (.acc b) → b.2.blocks = true →
    ∃ i < k, ∃ n : Nat, ∃ s v, (r.own[i]?).bind (·[n]?) =
      some (Ev.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩)

theorem start (ht : Allowed t m tail) :
    RecordOK t m ⟨syncEvs (S.prog.env t) {pc := pc,meets := m} full x ord v ++ tail,[]⟩ := by
  constructor
  · intro st hs b hb hit
    rcases List.mem_append.mp hs with hs|hs
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [meetEv] at hb <;> subst b
      · exact .inl ⟨_,_,rfl⟩
      exact .inr ⟨_,_,_,rfl,.inl rfl⟩
    exact ht st hs b hb hit
  · intro _
    exact ⟨_,.head _,_,_,.tail _ (.head _)⟩
  intro k j b atJ blocked
  cases k with
  | zero =>
    rcases j with _|_|j <;> simp [syncEvs,meetEv] at atJ
    subst b; cases blocked
  | succ k => exact ⟨0,Nat.succ_pos _,1,_,_,rfl⟩

theorem synced (ht : Allowed t m tail) :
    RecordOK t m (sync t m pc x ord v tail test) := by
  unfold sync
  dsimp only
  split
  · exact start ht
  exact ⟨by simp [Allowed,meetEv],(by intro h; cases h),by
    intro k j b h _
    rcases k with _|_|k <;> rcases j with _|j <;> simp [meetEv] at h⟩

private theorem failed (ok : RecordOK t m r) : RecordOK t m r.fail := by
  constructor
  · intro st hs b hb hit
    rcases List.mem_append.mp hs with hs|hs
    · exact ok.any st hs b hb hit
    obtain rfl := List.mem_singleton.mp hs
    simp at hb
  · intro clean
    have bad := StepOut.fails_iff.mpr
      (show ∃ st ∈ r.fail.own, Ev.fail ∈ st from
        ⟨[.fail], List.mem_append_right _ (.head _),.head _⟩)
    cases clean.symm.trans bad
  intro k j b atJ blocked
  rcases fail_at.mp atJ with ha|⟨_,_,eq⟩
  · obtain ⟨i,hi,n,s,w,hb⟩ := ok.prior _ _ _ ha blocked
    exact ⟨i,hi,n,s,w,fail_at.mpr (.inl hb)⟩
  cases eq

theorem shuffled {q : Fin 32} : RecordOK t m (shuffleRecord t m pc x q v) := by
  unfold shuffleRecord
  dsimp only
  split
  · split
    · exact start (tail:=[]) (by simp [Allowed])
    exact failed (start (tail:=[]) (by simp [Allowed]))
  exact ⟨by simp [Allowed,StepOut.fail,meetEv],(by intro h; cases h),by
    intro k j b h _
    rcases k with _|_|k <;> rcases j with _|j <;> simp [StepOut.fail,meetEv] at h⟩

theorem issued {a : Nat} {op : AsyncOp} {xs} :
    RecordOK t m (Reduce.issue t m pc a v op xs) := by
  have base : RecordOK t m
      (sync t m pc (Reduce.address t a) false v [] (ArgOk (Reduce.address t a) v.ins)) :=
    synced (by simp [Allowed])
  constructor
  · intro st hs b hb hit
    rcases List.mem_cons.mp hs with rfl|hs
    · simp at hb
    exact base.any st hs b hb hit
  · intro h
    obtain ⟨st,hs,w,z,hz⟩ := base.sent h
    exact ⟨st,.tail _ hs,w,z,hz⟩
  intro k j b atJ blocked
  cases k with
  | zero => cases j <;> simp [Reduce.issue] at atJ
  | succ k =>
    obtain ⟨i,hi,n,s,w,hb⟩ := base.prior k j b atJ blocked
    exact ⟨i+1,Nat.succ_lt_succ hi,n,s,w,hb⟩

theorem bar {bid : BarId} {n : Nat} {w : Bool} (sh : shape t (.barrier t pc bid n w) m r) :
    RecordOK t m r := by
  obtain ⟨⟨_,rfl⟩,_⟩ := sh
  apply synced
  cases w <;> simp [Allowed,counted,barEvs,shuffle_slot,bar_slot]

theorem take (sh : shape t (.alloc t) m r) : RecordOK t m r := by
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := sh
  apply synced
  unfold Alloc.grant
  dsimp only
  split_ifs <;>
    simp [Allowed,Expected,shuffle_slot,Alloc.word,Alloc.hand,Alloc.mem_cells,
      mem_sharedBytes,FA4Causal.sm_eq]

theorem stop (sh : shape t (.relinquish t) m r) : RecordOK t m r := by
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := sh
  apply synced
  unfold Alloc.giveUp
  dsimp only
  split_ifs <;> simp [Allowed,shuffle_slot,Alloc.word]

theorem give (sh : shape t (.dealloc t) m r) : RecordOK t m r := by
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := sh
  apply synced
  unfold Alloc.free
  dsimp only
  split_ifs <;> simp [Allowed,shuffle_slot,Alloc.word,Alloc.mem_cells]

end Lachesis.Backward.Main.Meeting
#print axioms Lachesis.Backward.Main.Meeting.take
#print axioms Lachesis.Backward.Main.Meeting.issued
