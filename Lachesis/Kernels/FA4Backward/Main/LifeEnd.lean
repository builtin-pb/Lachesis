import Kernels.FA4Backward.Main.LifeOpen
import Kernels.FA4Backward.Main.LifeFinal

/-! # The last multicast follows every committed instruction

Use the drain's final commit for the lifetime of remote reads and
tensor writes. Each product also has its own earlier publication
for dataflow. -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}


open Issuer Forward
variable {op : AsyncOp} {rec : Record} {b : Act}

theorem tail {j : Nat} (ha : b ∈ Issuer.close t ++ [fixed exitRecord]) (hs : shape t b m rec)
    (hit : (rec.own[0]?).bind (·[j]?) = some (.issue op)) : False := by
  simp only [Issuer.close,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl
  · obtain ⟨⟨_,_,_,rfl⟩,_⟩ := hs
    unfold sync at hit; dsimp only at hit; split at hit <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
  · obtain ⟨⟨_,rfl⟩,_⟩ := hs
    unfold sync at hit; dsimp only at hit; split at hit <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
  · obtain ⟨rfl,_⟩ := hs
    cases j <;> simp [Issuer.after] at hit
  · obtain ⟨rfl,_⟩ := hs
    cases j <;> simp at hit
  · obtain ⟨_,rfl⟩ := hs
    unfold shuffleRecord at hit
    dsimp only at hit
    split_ifs at hit <;> rcases j with _|_|j <;> simp [StepOut.fail,syncEvs,meetEv] at hit
  · obtain ⟨⟨_,rfl⟩,_⟩ := hs
    cases j <;> simp [signalRecord] at hit
  · obtain ⟨⟨_,rfl⟩,_⟩ := hs
    cases j <;> simp [pollRecord] at hit
  · obtain ⟨rfl,_⟩ := hs
    cases j <;> simp [Issuer.after] at hit
  · obtain ⟨⟨_,_,_,rfl⟩,_⟩ := hs
    unfold sync at hit; dsimp only at hit; split at hit <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
  obtain ⟨rfl,_⟩ := hs
  cases j <;> simp [exitRecord] at hit

theorem ahead (h : Elected D H t (pos t))
    (issue : H.X.ev o = .own t (t,pos t i) 0 (.issue op))
    (tracked : op.committed = true) :
    i < Pulse.sendAt D t 336 (work D t-1) 0 := by
  obtain ⟨_,path⟩ := h.index
  obtain ⟨n,j,eq,raw⟩ := H.own issue
  obtain rfl : n = pos t i := (Prod.mk.inj eq).2.symm
  obtain ⟨rec,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  rcases path.action_of hr with quiet | ⟨a,b,m,hb,eq,sh⟩
  · rcases quiet with rfl | ⟨_,st,hs,formed⟩
    · simp at hit
    rw [hs] at hit
    have mem : Ev.issue op ∈ st := List.mem_of_getElem? hit
    obtain ⟨_,_,_,_,_,bad⟩ := formed _ mem
    cases bad
  obtain rfl := path.mono.injective eq
  have last := final_position h.active ⟨h.role,h.even⟩
  by_contra late
  by_cases endAt : atStop D t ≤ a
  · have line := close_at D h.role (a-atStop D t)
    rw [Nat.add_sub_of_le endAt] at line
    exact tail (List.mem_of_getElem? (line.symm.trans hb)) sh.1 hit
  obtain ⟨d,lim,eq⟩ : ∃ d, d < 3 ∧ a = Pulse.sendAt D t 336 (work D t-1) 0 + d :=
    ⟨a - Pulse.sendAt D t 336 (work D t-1) 0,by omega,by omega⟩
  rw [eq,last_three h d lim] at hb
  interval_cases d <;> cases hb
  · obtain ⟨⟨_,rfl⟩,_⟩ := sh.1
    rcases j with _|_|j <;> simp [reported] at hit <;> subst op <;> cases tracked
  · obtain ⟨⟨_,rfl⟩,_⟩ := sh.1
    cases j <;> simp [pollRecord] at hit
  obtain ⟨rfl,_⟩ := sh.1
  cases j <;> simp [Issuer.after] at hit

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.ahead
