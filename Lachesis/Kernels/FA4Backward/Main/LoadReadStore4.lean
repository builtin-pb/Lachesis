import Kernels.FA4Backward.Main.LoadReadBurst

/-! # Identifying a final spill by its action

Two possible first words distinguish a store from a fixed record.
The addressed byte of the first word determines the offset.
-/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

variable {S : Launches} {t : S.Thread} {D : Setup S} {p q pc n j : Nat} {x : Grad}

private theorem accepts {f : Record → Prop}
    (h : Act.localStep f = .store4 t p) (w : Nat) : f (Reduce.spill t p [w,0,0,0]) :=
  Eq.mpr (congrFun (Act.localStep.inj h) _) ⟨⟨[w,0,0,0],rfl⟩,rfl⟩

theorem store4_inj (h : Act.store4 t q = .store4 t p) : q = p := by
  obtain ⟨⟨ws,len⟩,eq⟩ := accepts h 0
  cases ws with
  | nil => cases len
  | cons w ws =>
    have same := congrArg (fun r : Record => (r.own[0]?).bind (·[0]?)) eq
    change some (Ev.acc ⟨sharedBytes (block t) p 4,.write .weak 0⟩) =
      some (.acc ⟨sharedBytes (block t) q 4,.write .weak (w%2^32)⟩) at same
    have fp := (Lachesis.Access.mk.inj (Ev.acc.inj (Option.some.inj same))).1
    have first := congrArg (fun l : List Place => l[0]?) fp
    rw [sharedBytes_get (by decide : 0 < 4),sharedBytes_get (by decide : 0 < 4)] at first
    simpa [FA4Causal.sm_eq] using first.symm

theorem store4_fixed (r : Record) : fixed r ≠ .store4 t p := by
  intro h
  have a : Reduce.spill t p [0,0,0,0] = r := accepts h 0
  have b : Reduce.spill t p [1,0,0,0] = r := accepts h 1
  have same := congrArg (fun z : Record => (z.own[0]?).bind (·[0]?)) (a.trans b.symm)
  change some (Ev.acc ⟨sharedBytes (block t) p 4,.write .weak 0⟩) =
    some (.acc ⟨sharedBytes (block t) p 4,.write .weak 1⟩) at same
  cases same

private theorem store4_poll {l s b} : Act.poll l s b ≠ .store4 t p := by
  intro h
  obtain ⟨_,eq⟩ := accepts h 0
  exact (show 1 ≠ (2:Nat) by decide) (congrArg (fun z : Record => z.own.length) eq)

private theorem store4_signal {l s w k} : Act.signal l s w k ≠ .store4 t p := by
  intro h
  obtain ⟨_,eq⟩ := accepts h 0
  exact (show some 4 ≠ some (1:Nat) by decide)
    (congrArg (fun z : Record => z.own.head?.map List.length) eq)

private theorem store4_reduce {m k} :
    Act.cpReduce D t q m k ≠ .store4 t p := by
  intro h
  obtain ⟨_,eq⟩ := accepts h 0
  exact (show 0 ≠ (1:Nat) by decide) (congrArg (fun z : Record => z.unit.length) eq)

theorem store4_check {f} : Act.check pc q f ≠ .store4 t p := by
  intro e
  cases e

theorem absent_release : Act.store4 t p ∉ release D t := by
  unfold release picked gate
  split
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨Ne.symm store4_check,Ne.symm store4_signal⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact Ne.symm store4_check

theorem absent_ready : Act.store4 t p ∉ ready t q := by
  unfold ready gate
  split <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
  · exact ⟨⟨Ne.symm store4_poll,Ne.symm (store4_fixed _)⟩,Ne.symm store4_poll,Ne.symm (store4_fixed _)⟩
  exact ⟨Ne.symm store4_poll,Ne.symm (store4_fixed _)⟩

theorem absent_finish : Act.store4 t p ∉ finishStrip t pc := by
  simp only [finishStrip,List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨Ne.symm store4_check,Ne.symm store4_check⟩

theorem absent_sync : Act.store4 t p ∉ syncActs t pc := by
  simp only [syncActs,List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨Ne.symm (store4_fixed _),Ne.symm store4_check⟩

theorem absent_issue : Act.store4 t p ∉ issue D t pc x n := by
  have pick : Act.store4 t p ∉ picked D t pc [reduce D t x n] := by
    unfold picked gate
    split
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨Ne.symm store4_check,Ne.symm store4_reduce⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact Ne.symm store4_check
  dsimp only [issue,gate]
  split
  · split
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨pick,Ne.symm (store4_fixed _),Ne.symm (store4_fixed _)⟩
    exact pick
  simp

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.store4_inj
