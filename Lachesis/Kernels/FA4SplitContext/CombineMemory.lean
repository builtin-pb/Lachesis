import Kernels.FA4SplitContext.CombineReduction
import Kernels.FA4SplitContext.CombineOutput

/-! # Resolving the vector consumer's operands

The consumer decomposes a sixteen-byte ring fill into two eight-byte
loads, and an eight-byte output into two four-byte stores. In each case
the alignment check made by the model is for the full vector.
-/

namespace Lachesis.FA4SplitContext
open Front Flow

namespace Combine

private theorem array_pair {L : Type} {e : Env Reg L} {sp : Win}
    {a k : Nat} {whole left right : List L}
    (all : e.bytes sp (k*2) (k*2) a = some whole)
    (lo : e.bytes sp k k a = some left) (hi : e.bytes sp k k (a+k) = some right) :
    e.elems sp k 2 a = some [left,right] := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at all lo hi
  obtain ⟨_,guarded,_⟩ := all
  obtain ⟨_,_,a'⟩ := lo
  obtain ⟨_,_,b'⟩ := hi
  have ready := (Option.guard_eq_some' _).mp guarded
  simp only [Env.elems,ready,guard,↓reduceIte,show List.range 2 = [0,1] by rfl,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,List.mapM_cons,List.mapM_nil,
    Nat.zero_mul,Nat.one_mul,Nat.add_zero,a',b']

/-- Candidate replies to the observed log, shuffle and ring reads. These
are checked by the plan. Inputs can be arbitrary, including undefined
payloads before the graph has been shown to justify a reply. -/
structure Replies where
  log : Nat → Nat
  max : Nat → Nat → Nat
  sums : Nat → Nat → Nat
  weight : Nat → Nat
  lo : Nat → Nat
  hi : Nat → Nat

def Replies.padded (R : Replies) (d i : Nat) :=
  if i < d then R.log i%2^32 else FA4Causal.negInf

theorem Replies.pad (R : Replies) (d : Nat) :
    ∀ i < 32, d ≤ i → R.padded d i = FA4Causal.negInf :=
  fun _ _ h => if_neg (not_lt.mpr h)

theorem Replies.fit (R : Replies) (d : Nat) :
    ∀ i < 32, R.padded d i < 2^32 := by
  intro i _
  rw [padded]
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

def Replies.trips (R : Replies) (d : Nat) :=
  (AluOp.add 32).apply [lastSplit (R.padded d) 0,1]

theorem Replies.trips_le (R : Replies) {d : Nat} (hd : d ≤ 9) :
    R.trips d ≤ d ∧ ∀ i < 32, votes (R.padded d) i = i → i < R.trips d := by
  have H := iteration_count hd (choices (R.pad d)) (greatest_vote (R.pad d))
    ((gives_apply rfl).2 rfl) ((gives_apply rfl).2 rfl)
  exact ⟨H.1,H.2.2.2⟩

def Replies.loop {S : Launches} (R : Replies) (c : Call) (k : KLaunch) (t : S.Thread) (r h : Nat) :
    Inputs (Option Nat × Loc) where
  weight i := R.weight i%2^32
  lo i := R.lo i%2^64
  hi i := R.hi i%2^64
  weightBytes i := localBytes t (4*slot (8*i+t.2.2.val/32)) 4
  loBytes i := localBytes t (ring i t.2.2.val) 8
  hiBytes i := localBytes t (ring i t.2.2.val+8) 8
  src := vector_source c k r h t.2.2.val
  dst := stage t

def outputBytes (c : Call) (k : KLaunch) (t r h j : Nat) :=
  source c k .out (2*c.vector r h (4*(t%32)) 0+j) 4

end Combine

namespace History
open Combine
variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {d r h : Nat} (ht : t.1.val = 2)
include H ht

theorem combine_ready (hr : r < c.queries) (hh : h < 16) (hd : 1 ≤ d) (cap : d ≤ c.splits)
    (R : Replies) :
    Ready (S.prog.env t) c t.2.2.val 1024 d r h (R.trips d) (R.loop c p.ℓ t r h) := by
  have V := H.combine_vectors ht hr hh hd cap
  have lim := (R.trips_le V.small).1
  obtain ⟨lane,dyn⟩ := H.combine_thread ht
  refine ⟨V,hh,lane,by decide,lim,?_,?_,?_⟩
  · intro k hk
    have hw := hk.trans_le (lim.trans V.small)
    have lt := slot_lt (t:=8*k+t.2.2.val/32) (by omega)
    exact H.shared_bytes t (by decide) (by omega) (by decide) (by rw [dyn]; omega)
  · intro k _
    have a := ring_bounds lane k
    have lo := H.shared_bytes t (off:=ring k t.2.2.val) (al:=8) (n:=8)
      (by decide) (by omega) (by decide) (by rw [dyn]; omega)
    have hi := H.shared_bytes t (off:=ring k t.2.2.val+8) (al:=8) (n:=8)
      (by decide) (by omega) (by decide) (by rw [dyn]; omega)
    rw [← Nat.add_assoc] at hi
    exact Combine.array_pair (k:=8) (V.write k) lo hi
  · intro k _
    exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

theorem combine_output (u : Nat) (hr : r < c.queries) (hh : h < 16) :
    destination c u r h < 2^64 ∧
    (S.prog.env t).elems (.sp .global) 4 2 (destination c u r h) = some
      [outputBytes c p.ℓ u r h 0,outputBytes c p.ℓ u r h 4] := by
  let off := 2*c.vector r h (4*(u%32)) 0
  have bound : off+8 ≤ c.bytes .out := by
    change _ ≤ 4096*c.queries
    unfold off Call.vector
    rw [Nat.zero_mul,Nat.zero_add]
    omega
  have base : 8 ∣ c.base .out := (H.contract.arrays .out).1
  have hal : (c.base .out + off) % 8 = 0 := by
    unfold off Call.vector
    omega
  have all := H.array_bytes .out t (sp:=.sp .global) (.inr rfl) (by decide) hal bound
  have lo := (H.array_bytes .out t (sp:=.sp .global) (.inr rfl) (off:=off) (n:=4)
    (by decide) (by omega) (by omega)).1
  have hi := (H.array_bytes .out t (sp:=.sp .global) (.inr rfl) (off:=off+4) (n:=4)
    (by decide) (by omega) (by omega)).1
  rw [← Nat.add_assoc] at hi
  rw [ht] at lo hi
  exact ⟨all.2,Combine.array_pair (k:=4) all.1 lo hi⟩

end History
end Lachesis.FA4SplitContext
