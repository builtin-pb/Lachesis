import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Pack

/-! # The combine parameter's two tables of pointers

The caller has applied the sending rank's offset to each return pointer.
The counter table is indexed by destination only. -/
namespace Lachesis.Dispatch.Combine
open Front

private def widthAt (o : Nat) := if o = 4152 then 32 else 8

private def offsets : List Nat :=
  [0,4104,4112,4120,4152,4184] ++ (List.range 8).flatMap fun q => [8+8*q,2056+8*q]

private theorem distinct : offsets.Nodup := by decide +kernel

private theorem separated : ∀ i ∈ offsets, ∀ j ∈ offsets, i < j → i + widthAt i ≤ j := by
  have shape : ∀ k ∈ offsets, k % 8 = 0 ∧ (k ≤ 4152 ∨ 4184 ≤ k) := by decide +kernel
  intro i hi j hj lt
  have := shape i hi
  have := shape j hj
  unfold widthAt
  split <;> omega

structure Table (C : Calls) (j r x : Nat) : Prop where
  output : x.field 0 8 = C.tensor j r 6
  phase : x.field 4104 8 = C.buffer r r
  ranks : x.field 4112 8 = C.buffer r r + At.ranks
  index : x.field 4120 8 = C.buffer r r + At.indices C.capacity
  data : ∀ q < 8, x.field (8+8*q) 8 =
    C.buffer r q + At.contributions C.capacity + r * C.slots j * rowBytes
  flag : ∀ q < 8, x.field (2056+8*q) 8 = C.buffer r q + At.combine C.capacity 0

private structure Fields (C : Calls) (j r : Nat) (f : List (Nat × Nat)) : Prop where
  nd : (f.map Prod.fst).Nodup
  lim : ∀ p ∈ f, p.2 < 256 ^ widthAt p.1
  sep : ∀ i ∈ f.map Prod.fst, ∀ j ∈ f.map Prod.fst, i < j → i + widthAt i ≤ j
  mem : (0, C.tensor j r 6) ∈ f ∧ (4104, C.buffer r r) ∈ f ∧
      (4112, C.buffer r r + At.ranks) ∈ f ∧
      (4120, C.buffer r r + At.indices C.capacity) ∈ f ∧
      ∀ q < 8, (8+8*q,C.buffer r q + At.contributions C.capacity + r*C.slots j*rowBytes) ∈ f ∧
        (2056+8*q,C.buffer r q + At.combine C.capacity 0) ∈ f

private theorem extracted {f : List (Nat × Nat)} {C : Calls} {j r : Nat}
    (h : Fields C j r f) :
    Table C j r (Calls.pack f) := by
  obtain ⟨nd,lim,sep,mem⟩ := h
  obtain ⟨out,phase,ranks,index,peer⟩ := mem
  refine ⟨Calls.pack_field nd lim sep rfl out,Calls.pack_field nd lim sep rfl phase,
    Calls.pack_field nd lim sep rfl ranks,Calls.pack_field nd lim sep rfl index,
    fun q hq => Calls.pack_field nd lim sep ?_ (peer q hq).1,
    fun q hq => Calls.pack_field nd lim sep ?_ (peer q hq).2⟩ <;>
    unfold widthAt <;> split <;> omega

private theorem head (x : Nat) (xs : List Nat) : (x::xs).getD 0 0 = x := rfl

private theorem param_zero {S : Launches} {C : Calls} (H : History S C) (κ : Fin S.launches.length)
    (hc : κ.val / 8 % 6 = 5) :
    S.launches[κ].ℓ.arg 0 = C.combineArgs (κ.val/48) (κ.val%8) := by
  let j := κ.val/48
  let r := κ.val%8
  have eq : S.launches[κ].ℓ.args =
      [C.combineArgs j r,C.slots j,7168,C.rows j r,r,8,rowBytes] := by
    rw [H.contract.call,hc]
    rfl
  rw [KLaunch.arg,eq,head]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
private theorem bounds (C : Calls) (j r : Nat) (hr : r < 8)
    (hw : ∀ q < 8, C.buffer r q + At.contributions C.capacity + 8*C.capacity*rowBytes < 2^64)
    (ho : C.tensor j r 6 < 2^64)
    (hs : r*C.slots j*rowBytes ≤ 8*C.capacity*rowBytes) :
    ∃ f, C.combineArgs j r = Calls.pack f ∧ Fields C j r f := by
  have h₁ : At.combine C.capacity 0 ≤ At.contributions C.capacity := by
    unfold At.contributions At.align At.combine
    omega
  have h₂ : At.ranks ≤ At.indices C.capacity := by unfold At.indices At.align At.ranks; omega
  have h₃ : At.indices C.capacity ≤ At.combine C.capacity 0 := by
    unfold At.combine At.array At.payload At.align
    omega
  rw [Calls.combineArgs]
  refine ⟨_,rfl,?_,?_,?_,?_⟩
  · exact distinct
  · have hl := hw r hr
    intro p hp
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,
      List.mem_range] at hp
    rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl)|⟨q,hq,h⟩
    · exact ho
    · change C.buffer r r < 2^64; omega
    · change C.buffer r r + At.ranks < 2^64; omega
    · change C.buffer r r + At.indices C.capacity < 2^64; omega
    · decide
    · decide
    have := hw q hq
    rcases h with rfl|rfl
    · dsimp only [widthAt]
      rw [ite_eq_right (by omega)]
      change C.buffer r q + At.contributions C.capacity + r*C.slots j*rowBytes < 2^64
      omega
    · dsimp only [widthAt]
      rw [ite_eq_right (by omega)]
      change C.buffer r q + At.combine C.capacity 0 < 2^64
      omega
  · exact separated
  · refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try apply List.mem_append_left; simp
    intro q hq
    constructor <;> apply List.mem_append_right <;>
      exact List.mem_flatMap.mpr ⟨q,List.mem_range.mpr hq,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem table {S : Launches} {C : Calls} (H : History S C) (κ : Fin S.launches.length)
    (hc : κ.val / 8 % 6 = 5) :
    Table C (κ.val/48) (κ.val%8) (S.launches[κ].ℓ.arg 0) := by
  let j := κ.val/48
  let r := κ.val%8
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have hw (q : Nat) (hq : q < 8) :
      C.buffer r q + At.contributions C.capacity + 8*C.capacity*rowBytes < 2^64 := by
    rw [Nat.add_assoc]
    exact (H.buffers_at κ hq).bound
  have ho : C.tensor j r 6 < 2^64 := by
    apply lt_of_le_of_lt (Nat.le_add_right _ _)
    exact (H.tensor_at κ (i:=0) (p:=6) (by rw [hc]; rfl)).bound
  have hs : r*C.slots j*rowBytes ≤ 8*C.capacity*rowBytes :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hr.le (H.contract.valid.step j (H.contract.bound κ)).2.1)
  obtain ⟨f,hf,fields⟩ := bounds C j r hr hw ho hs
  rw [param_zero H κ hc,hf]
  exact extracted fields

end Lachesis.Dispatch.Combine
