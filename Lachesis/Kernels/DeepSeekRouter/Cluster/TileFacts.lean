import Kernels.DeepSeekRouter.Cluster.Global
import Kernels.DeepSeekRouter.Cluster.Quotient

/-! # What the loop writes

The relative tile number is local to this expert. The PTX stores the
expert and the end of the nonpadding part of every owned tile. In the
last tile, padding writes one or four consecutive words. The labels
retain both the instruction step and its vector width. -/

namespace Lachesis.Router.Cluster
open Front

variable {S : Launches}

def pad (t : S.Thread) (k : KLaunch) (p n : Nat) : Record :=
  writeVec ((List.range n).map fun j => arrayBytes (S := S) k t .tokenAt (4*(p+j)) 4)
    .weak 4 (List.replicate n 0xffffffff)

def tileHi (k : KLaunch) (start j : Nat) := (start+j+1)*tile k
def tileStop (k : KLaunch) (start count j : Nat) :=
  min (tileHi k start j) (start*tile k+count)

inductive TileWrite
  | batch (j : Nat)
  | limit (j : Nat)
  | padding (j p n : Nat)
  deriving DecidableEq

def TileWrite.record (t : S.Thread) (k : KLaunch) (start count : Nat) : TileWrite → Record
  | .batch j => writeAt t k .batch (start+j) (tid t)
  | .limit j => writeAt t k .limit (start+j) (tileStop k start count j)
  | .padding _ p n => pad t k p n

def TileWrite.Valid (k : KLaunch) (start count : Nat) (owns : Nat → Prop) : TileWrite → Prop
  | .batch j | .limit j => owns j
  | .padding j p n => owns j ∧ (n = 1 ∨ n = 4) ∧ tileStop k start count j ≤ p ∧
      p+n ≤ tileHi k start j

abbrev Stores := List (Nat × TileWrite)

def emit (t : S.Thread) (k : KLaunch) (start count : Nat) (zs : Stores) : Events :=
  zs.map fun z => (z.1,z.2.record t k start count)

structure Covers (k : KLaunch) (start count : Nat) (owns : Nat → Prop) (zs : Stores) : Prop where
  valid : ∀ x ∈ zs, x.2.Valid k start count owns
  batch : ∀ j, owns j → ∃! i, (i,.batch j) ∈ zs
  limit : ∀ j, owns j → ∃! i, (i,.limit j) ∈ zs
  padding : ∀ j, owns j → ∀ q, tileStop k start count j ≤ q → q < tileHi k start j →
    ∃! z : Nat × Nat × Nat, (z.1,.padding j z.2.1 z.2.2) ∈ zs ∧ z.2.1 ≤ q ∧ q < z.2.1 + z.2.2

def TileFacts (t : S.Thread) (k : KLaunch) (start count : Nat) (ys : Events) : Prop :=
  ∃ zs, ys = emit t k start count zs ∧ Covers k start count
    (fun j => j%8 = rank t ∧ j < rounded k count) zs

theorem mem_emit {t : S.Thread} {k : KLaunch} {start count i : Nat} {zs : Stores} {r : Record} :
    (i,r) ∈ emit t k start count zs ↔ ∃ op, (i,op) ∈ zs ∧ r = op.record t k start count := by
  simp only [emit,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j,x⟩,h,rfl,rfl⟩
    exact ⟨x,h,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨⟨i,x⟩,h,rfl,rfl⟩

end Lachesis.Router.Cluster
