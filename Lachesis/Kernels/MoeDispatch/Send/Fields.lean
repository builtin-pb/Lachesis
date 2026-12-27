import Kernels.MoeDispatch.Send.Layout
import Kernels.MoeDispatch.Pack

/-! # Dispatch's by-value pointer table

Only the first eight rows of the peer tables and the first four payload
columns are populated. Prove extraction for an arbitrary runtime choice of
row and column once, including the 32-bit strides. -/

namespace Lachesis.Dispatch.Send
open Front

def widthAt (o : Nat) :=
  if o = 17568 then 32 else if 8224 ≤ o ∧ o < 8240 then 4 else 8

def offsets : List Nat :=
  [10288,12344,14400,14408,14416,17568,17600,0,8224,8,
   8228,16,8232,24,8236,8240,10296,12352,32,40,
   48,56,8248,10304,12360,64,72,80,88,8256,
   10312,12368,96,104,112,120,8264,10320,12376,128,
   136,144,152,8272,10328,12384,160,168,176,184,
   8280,10336,12392,192,200,208,216,8288,10344,12400,
   224,232,240,248,8296,10352,12408,256,264,272,
   280]

theorem offsets_distinct : offsets.Nodup := by decide +kernel

theorem offsets_separated : ∀ i ∈ offsets, ∀ j ∈ offsets, i < j → i + widthAt i ≤ j := by
  have shape : ∀ k ∈ offsets, (k % 8 = 0 ∨ (8224 ≤ k ∧ k < 8240 ∧ k % 4 = 0)) ∧
      (k ≤ 17568 ∨ 17600 ≤ k) := by decide +kernel
  intro i hi j hj lt
  have := shape i hi
  have := shape j hj
  unfold widthAt
  split_ifs <;> omega

structure Table (C : Calls) (j r x : Nat) : Prop where
  localBase : x.field 10288 8 = C.buffer r r
  sent : x.field 12344 8 = C.buffer r r + At.sent 0
  done : x.field 14400 8 = C.buffer r r + At.done
  ranks : x.field 14408 8 = C.buffer r r + At.ranks
  indices : x.field 14416 8 = C.buffer r r + At.indices C.capacity
  tensor : ∀ p < 4, x.field (8*p) 8 = C.tensor j r p
  stride : ∀ p < 4, x.field (8224+4*p) 4 = width p
  flag : ∀ q < 8, x.field (8240+8*q) 8 = C.buffer r q + At.dispatch 0
  bank : ∀ q < 8, x.field (12352+8*q) 8 = C.buffer r q + At.received 0 0
  base : ∀ q < 8, ∀ p < 4, x.field (32+32*q+8*p) 8 =
    C.buffer r q + At.array C.capacity (C.slots j) p

structure Fields (C : Calls) (j r : Nat) (f : List (Nat × Nat)) : Prop where
  nd : (f.map Prod.fst).Nodup
  lim : ∀ p ∈ f, p.2 < 256 ^ widthAt p.1
  sep : ∀ i ∈ f.map Prod.fst, ∀ j ∈ f.map Prod.fst, i < j → i + widthAt i ≤ j
  hw : (10288, C.buffer r r) ∈ f ∧ (12344,C.buffer r r + At.sent 0) ∈ f ∧
      (14400,C.buffer r r + At.done) ∈ f ∧ (14408, C.buffer r r + At.ranks) ∈ f ∧
      (14416, C.buffer r r + At.indices C.capacity) ∈ f
  payload : ∀ p < 4, (8*p,C.tensor j r p) ∈ f ∧ (8224+4*p,width p) ∈ f
  peer : ∀ q < 8, (8240+8*q,C.buffer r q + At.dispatch 0) ∈ f ∧
      (12352+8*q,C.buffer r q + At.received 0 0) ∈ f ∧
      ∀ p < 4, (32+32*q+8*p,C.buffer r q + At.array C.capacity (C.slots j) p) ∈ f

theorem extracted {f : List (Nat × Nat)} {C : Calls} {j r : Nat} (h : Fields C j r f) :
    Table C j r (Calls.pack f) := by
  obtain ⟨nd,lim,sep,hw,payload,peer⟩ := h
  obtain ⟨base,sent,done,ranks,indices⟩ := hw
  refine ⟨Calls.pack_field nd lim sep rfl base,Calls.pack_field nd lim sep rfl sent,
    Calls.pack_field nd lim sep rfl done,Calls.pack_field nd lim sep rfl ranks,
    Calls.pack_field nd lim sep rfl indices,
    fun p hp => Calls.pack_field nd lim sep ?_ (payload p hp).1,
    fun p hp => Calls.pack_field nd lim sep ?_ (payload p hp).2,
    fun q hq => Calls.pack_field nd lim sep ?_ (peer q hq).1,
    fun q hq => Calls.pack_field nd lim sep ?_ (peer q hq).2.1,
    fun q hq p hp => Calls.pack_field nd lim sep ?_ ((peer q hq).2.2 p hp)⟩ <;>
    unfold widthAt <;> split_ifs <;> omega

variable {S : Launches} {C : Calls} (H : History S C) (κ : Fin S.launches.length)
include H

theorem input {p : Nat} (hk : κ.val/8%6 = 1) (hp : p < 4) :
    AllReduce.Region S.launches[κ] (8+p) (localMem (κ.val/48) (κ.val%8) p)
      (C.tensor (κ.val/48) (κ.val%8) p) (C.rows (κ.val/48) (κ.val%8) * width p) := by
  have hv := H.tensor_at κ (p := p) (i := p) (by rw [hk]; interval_cases p <;> rfl)
  rwa [Calls.tensorSize,ite_eq_left hp] at hv

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.extracted
