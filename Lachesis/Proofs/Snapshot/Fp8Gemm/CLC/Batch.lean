import Proofs.Snapshot.Fp8Gemm.Cluster
import Proofs.Snapshot.Shared.Protocol.Batch

/-! # Physical channels for the cluster scheduler -/

namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a c : Nat}
  {u : Fin ℓ.nctas} {r : Fin 4} {l : Fin 32}
  {x : Actor} {n i : Nat}

open Protocol (Batch Counter)

inductive Channel
  | full (rank : Fin 4)
  | returns
  deriving DecidableEq

abbrev Key := Channel × Fin 2

def turn (s : Fin 2) (n : Nat) := n*2 + s.val

def cell (i : Nat) : Fin 2 := ⟨i%2,by omega⟩

@[simp] theorem slot_turn (s : Fin 2) (n : Nat) : slot (turn s n) = s := by
  unfold turn slot; omega

@[simp] theorem turn_index (i : Nat) : turn (cell i) (i/2) = i := by
  simp only [turn,cell]; omega

theorem turn_inj (s : Fin 2) : Function.Injective (turn s) := by
  intro n m eq; unfold turn at eq; omega

theorem advance (s : Fin 2) (n : Nat) : turn s (n+1) = turn s n + 2 := by
  unfold turn; omega

def atRank : Channel → Fin 4
  | .full r => r
  | .returns => 0

def offset : Channel → Nat
  | .full _ => 208
  | .returns => 224

def location (ℓ : KLaunch) (u : Fin ℓ.nctas) (w : Key) : List Loc :=
  bytes (ℓ.clusters.cta u (atRank w.1)) (offset w.1+8*w.2.val) 8

inductive Member
  | arm
  | completion
  | reader (x : Actor)
  deriving DecidableEq

def seats := readers.map ⟨Member.reader,fun _ _ => Member.reader.inj⟩

theorem attendance : seats.card = 800 :=
  (Finset.card_map _).trans Gemm.count

def size : Channel → MbCount
  | .full _ => ⟨1,by decide,by decide⟩
  | .returns => ⟨800,by decide,by decide⟩

def dues : Channel → Batch Member
  | .full _ => .transfer {Member.completion} .arm 16
  | .returns => .uniform seats 1

theorem recipient (x : Actor) : Member.reader x ∈ (dues .returns).due ↔ x ∈ readers := by
  change _ ∈ seats ↔ _
  unfold seats
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a,ha,e⟩
    exact Member.reader.inj e ▸ ha
  exact fun hx => ⟨x,hx,rfl⟩

private theorem credit (s : Finset Member) (c : s.card = 800) (n : Nat) :
    (Protocol.Batch.uniform s 1).Balanced (.mbar (size .returns)) n :=
  Protocol.Batch.uniform_balanced s 1 Nat.one_pos (by omega) _ _ (by simpa [size] using c)

theorem balanced (w : Channel) (n : Nat) :
    (dues w).Balanced (.mbar (size w)) n := by
  cases w with
  | full r =>
    exact Protocol.Batch.transfer_balanced {Member.completion} .arm (by simp) 16 (by decide)
      (by simp) n
  | returns => exact credit seats attendance n

theorem manager_reads (l : Fin 32) : manager l ∈ readers :=
  reader_iff.mpr (by change Job.schedule ≠ Job.idle; decide)

theorem loader_reads (r : Fin 4) (l : Fin 32) : loader r l ∈ readers :=
  reader_iff.mpr (by change Job.work .loader ≠ Job.idle; decide)

end Lachesis.Gemm.CLC
