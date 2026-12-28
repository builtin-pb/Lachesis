import Kernels.FA4Backward.Main.TrafficCell
import Kernels.FA4Backward.Main.LoadReadTraffic

/-! # The shared-memory operands of a section of script

The cut into sections retains the ordinal of a possible access.
Only the instructions named by the section may reach payload bytes. -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

inductive Section (t : S.Thread) (allow : Act → Prop) : Act → Prop where
  | access {a : Act} (ok : allow a) : Section t allow a
  | exit : Section t allow (fixed exitRecord)
  | elect {pc : Nat} : Section t allow (Main.elect t pc)
  | broadcast {pc x : Nat} : Section t allow (.broadcast pc x)
  | fence {f} : Section t allow (fixed ⟨[[.fence f]],[]⟩)
  | bar {pc k : Nat} {bid w} : Section t allow (.barrier t pc bid k w)
  | poll {c p : Nat} {sc odd rd} (sep : p ∈ Init.offsets) :
      Section t allow (.poll (sharedBytes c p 8) sc odd rd)
  | signal {c p : Nat} {sc wr tx} (sep : p ∈ Init.offsets) :
      Section t allow (.signal (sharedBytes c p 8) sc wr tx)
  | report {p : Nat} (sep : p ∈ Init.offsets) : Section t allow (.commitBoth t p)
  | tcWait {pc : Nat} {w} : Section t allow (.tcWait t pc w)
  | warpBarrier {pc : Nat} : Section t allow (.warpBarrier t pc)
  | tcLoad {pc b : Nat} : Section t allow (.tcLoad t pc b)
  | tcStore {pc b : Nat} : Section t allow (.tcStore t pc b)
  | commit : Section t allow (fixed Reduce.commit)
  | wait {k : Nat} : Section t allow (fixed (Reduce.wait k))
  | alloc : Section t allow (.alloc t)
  | handle : Section t allow .handle
  | relinquish : Section t allow (.relinquish t)
  | dealloc : Section t allow (.dealloc t)

namespace Section

variable {A : Act → Prop} {f g : List Act}

theorem append (hl : ∀ a ∈ f, Section t A a) (hr : ∀ a ∈ g, Section t A a) :
    ∀ a ∈ f++g, Section t A a :=
  fun a ha => (List.mem_append.mp ha).elim (hl a) (hr a)

theorem cons (ha : Section t A a) (hr : ∀ a ∈ g, Section t A a) :
    ∀ b ∈ a::g, Section t A b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact ha
  exact hr _ hb

theorem one (h : Section t A a) : ∀ b ∈ [a], Section t A b := by
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact h

theorem optional {q : Prop} [Decidable q] (h : ∀ a ∈ g, Section t A a) :
    ∀ a ∈ gate q g, Section t A a := by
  unfold gate
  split
  · exact h
  simp

theorem chosen (h : ∀ a ∈ g, Section t A a) :
    ∀ a ∈ picked D t pc g, Section t A a :=
  cons Section.elect (optional h)

end Section

def skip (l : Place) : Prop :=
  match l.2 with
  | .byte _ (some (_,none)) o => o < 1024
  | _ => True

theorem skipped (h : Fits aux r) : Fits skip r := by
  apply h.lift
  intro l al
  unfold skip
  split
  · simp [aux,‹l.2 = _›] at al
    exact al
  trivial

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.skipped
