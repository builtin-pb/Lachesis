import Kernels.FA4Backward.Main.SitesAll

/-! # No empty footprint in a main-grid collective

Include the allocator's paired-cell updates, its shared handle write
and the asynchronous units of a tensor load or store. No property of
the chosen participant, allocator return or read value is required. -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {m pc i x c : Nat}
  {a : Act} {l : Place} {o : Offer} {ins : Offers} {H : History S}
  {v : Told} {ord test : Bool} {tail : List (List (Ev Place))}

structure NonemptyFP (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.fp ≠ []
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, b.fp ≠ []

namespace NonemptyFP

private theorem sync_ok (hs : ∀ st ∈ tail, ∀ b, Ev.acc b ∈ st → b.fp ≠ []) :
    NonemptyFP (sync t m pc x ord v tail test) := by
  unfold sync
  dsimp only
  split
  · refine ⟨?_,by simp⟩
    intro st hin
    rcases List.mem_append.mp hin with hin|hin
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hin
      rcases hin with rfl|rfl <;> simp [meetEv]
    exact hs _ hin
  exact ⟨by simp [meetEv],by simp⟩

private theorem shuffled {q} : NonemptyFP (shuffleRecord t m pc x q v) := by
  unfold shuffleRecord
  dsimp only
  split_ifs <;> constructor <;> simp [StepOut.fail,syncEvs,meetEv]

private theorem issue {op : AsyncOp} {xs : List (Lachesis.Access Place Nat .unit)}
    (h : ∀ z ∈ xs, z.fp ≠ []) : NonemptyFP (Reduce.issue t m pc x v op xs) := by
  constructor
  · intro st hs
    rcases List.mem_cons.mp hs with rfl|hs
    · simp
    have base : NonemptyFP (sync t m pc (Reduce.address t x) false v []
        (ArgOk (Reduce.address t x) v.ins)) := sync_ok (by simp)
    exact base.own st hs
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  exact h

private theorem bar {bid : BarId} {n : Nat} {w : Bool}
    (sh : shape t (.barrier t pc bid n w) m r) : NonemptyFP r := by
  obtain ⟨⟨_,rfl⟩,_⟩ := sh
  apply sync_ok
  cases w <;> simp [counted,barEvs]

private theorem cells (c : Nat) : Alloc.cells c ≠ [] := by
  have mem : (some 1,Loc.cell c 0 0) ∈ Alloc.cells c :=
    Alloc.mem_cells.mpr ⟨0,by decide,0,by decide,rfl⟩
  intro h; rw [h] at mem; cases mem

private theorem take (sh : shape t (.alloc t) m r) : NonemptyFP r := by
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := sh
  apply sync_ok
  have handle : sharedBytes (block t) 288 4 ≠ [] := by
    intro e
    have len : (sharedBytes (block t) 288 4).length = 4 := by simp [sharedBytes]
    rw [e] at len; cases len
  unfold Alloc.grant
  dsimp only
  split_ifs <;> simp [handle,cells]

private theorem stop (sh : shape t (.relinquish t) m r) : NonemptyFP r := by
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := sh
  apply sync_ok
  unfold Alloc.giveUp
  dsimp only
  split_ifs <;> simp

private theorem give (sh : shape t (.dealloc t) m r) : NonemptyFP r := by
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := sh
  apply sync_ok
  unfold Alloc.free
  dsimp only
  split_ifs <;> simp [cells]

private theorem basic (act : Basic D t a) (sh : shape t a m r)
    (met : MeetR r l o ins) : NonemptyFP r := by
  cases act with
  | start | exit | fence | seed | poll | signal | report | store4 | stats | peer | commit
  | wait | score | kv | dq | tile | bulk => exact (sh.2 _ _ _ met).elim
  | elect | warpBarrier | tcWait =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact sync_ok (by simp)
  | bar => exact bar sh
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    exact shuffled
  | send | recv =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    apply sync_ok
    simp [Main.send,Main.recv]
  | first =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact sync_ok (by simp [regJoin])
  | tcLoad =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    apply issue
    intro z hz
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hz
    simp
  | tcStore =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
    apply issue
    intro z hz
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hz
    simp

private theorem other (act : Reduction.Other D t a)
    (sh : shape t a m r) (met : MeetR r l o ins) : NonemptyFP r := by
  cases act with
  | basic h' => exact basic h' sh met
  | gate => exact bar sh
  | take => exact take sh
  | stop => exact stop sh
  | give => exact give sh
  | load =>
    obtain ⟨_,rfl⟩ := sh
    obtain ⟨st,hs,he⟩ := met.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he

theorem from_site (h : Active D t) (ok : H.Sound)
    (hr : (H.runs t)[i]? = some r) (pres : H.Present t i)
    (met : MeetR r l o ins) : NonemptyFP r := by
  obtain ⟨_,path⟩ := Reduction.classify h ok
  rcases path hr pres with quiet | ⟨a,m,act,sh⟩ | ⟨z,a,m,_,act,sh⟩
  · exact (quiet.noMeet met).elim
  · exact other act sh met
  cases act <;> exact (sh.2 _ _ _ met).elim

end NonemptyFP
end Lachesis.Backward.Main.Meeting
#print axioms Lachesis.Backward.Main.Meeting.NonemptyFP.from_site
