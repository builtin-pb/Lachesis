import Kernels.AllReduce.Push.Broadcast
import Kernels.AllReduce.Push.Poll
import Kernels.AllReduce.Clear.Part
import Kernels.AllReduce.Observed

/-! # One whole push thread

The row and the lane within the row determine all operations other than the loop lengths, polling addresses and choices at the two bounds guards. Keep the indices of the two sends to identify them in prefixes. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
  {j r n x y u i : Nat} {w : Turn}

theorem Turn.sum_eq (H : History S C)
    (turn : w.first.get 0 = (C.turn+j)%3) (size : w.first.get 2 = C.size)
    (hx : x < 2048) (hu : u < 896) :
    w.sum x u = C.sumSlot j x u := by
  have bound := H.contract.room.2.2
  have fit : C.sumSlot j x u + 16 ≤ 3*C.size :=
    (H.contract.slot_in (p := 1) (by decide) hx hu).1
  unfold sum half twice
  rw [turn,size,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : (C.turn+j)%3*2 < 2^32),
    Nat.mod_eq_of_lt (by omega : (C.turn+j)%3*2+1 < 2^32), Nat.mul_comm (C.size/2)]
  exact Nat.mod_eq_of_lt (show C.sumSlot j x u < 2^64 by omega)

structure Summing (P : H.Prefix t) (r x lane : Nat) (w : Turn) (i : Nat) (rs : Actions) : Prop where
  skip : x%8 ≠ r → rs = []
  owner : x%8 = r → ∃ k tests V, ∃ R : Nat → Nat,
    rs = tests ++ publishSum t.1.val C (w.sum x lane) k (R 595) ∧
    P.toTrack.Path i k tests ∧ Poll.Result (S.prog.env t) 8 (w.ptr C r x lane) tests V 8 32 ∧
    PushData R ∧ PushNarrow R ∧ PushPack R ∧
    ∀ q < 8, ∀ d < 4, R (150+4*q+d) = V q d

variable (P : H.Prefix t)

theorem reduce (hp : t.1.val % 16 < 8) (hr : t.1.val % 8 = r)
    (hx : x < 2048) (hy : y < 7) (hu : u < 128)
    (p : P.toTrack.Walk i i 147 0 (fields C r n x y u w) []) :
    ∃ a rs, P.toTrack.Walk i a 642 0 (fields C r n x y u w) rs ∧
      Summing P r x (128*y+u) w i rs ∧ a ≤ i+495 := by
  by_cases owner : x%8 = r
  · obtain ⟨k,rs,V,R,q,res,data,narrow,pack,link,bound⟩ := poll hp (by omega) hx hy hu owner p
    have b := reduction H (H.push_text t hp) hr hx hy hu pack q.resume
    refine ⟨_,_,q.join b,⟨fun no => (no owner).elim,fun _ =>
      ⟨k,rs,V,R,rfl,q.path,res,data,narrow,pack,link⟩⟩,?_⟩
    unfold afterSum
    split <;> omega
  · exact ⟨_,_,poll_skip hp (by omega) hy hu owner p,⟨fun _ => rfl,fun h => (owner h).elim⟩,by omega⟩

def turnAt (κ x y : Nat) : Nat := afterFence (entry κ+12) x y
def triggerAt (C : Calls) (r x lane : Nat) (w : Turn) (z : Nat) : Nat :=
  afterSend C (w.shard x r lane) z

def before {S : Launches} (κ : Fin S.launches.length) (C : Calls) (j r x y u : Nat)
    (w : Turn) (v : VectorRead) (z : Nat) (f : Bool) : Actions :=
  let k := κ.val
  let i := turnAt k x y
  let l := 128*y+u
  admission k ++ grid (S := S) κ (entry k) ++ release (entry k+12) x y ++
    turnReads (S := S) κ C r i w ++ shardReads (S := S) κ C j r x l (i+15) v ++
    send k C r x (w.shard x r l) z v ++ trigger (triggerAt C r x l w z) f

structure Plan (P : H.Prefix t) (j r n x y u : Nat) where
  w : Turn
  v : VectorRead
  z : Nat
  first : Bool
  mid : Nat
  last : Nat
  clr : Actions
  sums : Actions
  clr' : Actions
  early : turnAt t.1.val x y + 28 ≤ z
  through : triggerAt C r x (128*y+u) w z + 7 ≤ mid
  cleared : (Clear.Lane.mk C r n x y u w).Swept t.1.val false clr
  sum : Summing P r x (128*y+u) w mid sums
  cleared' : (Clear.Lane.mk C r n x y u w).Swept t.1.val true clr'
  order : mid ≤ last
  limit : last+1 ≤ 2^34
  walk : P.toTrack.Walk 0 (last+1) (S.prog.env t).code.length 0 []
    (before (S := S) t.1 C j r x y u w v z first ++ clr ++ sums ++ clr' ++ [(last,⟨[[.exit]],[]⟩)])

end Lachesis.AllReduce.Push
