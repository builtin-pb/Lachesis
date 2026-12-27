import Kernels.GatedDelta.TruthState

/-! # The address of every state store -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

theorem known_div (hn : n ≤ (H.runs t).length) (past : H.Past t n) :
    H.Known t n [(86, (k.arg 25).field 4 4), (87, 32), (2311, (k.arg 25).field 8 1), (2312, (k.arg 25).field 9 1)] := by
  have h := (((((Known.nil (H := H) (t := t) (n := n)).par hn past 59 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 59 1 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 60 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 61 0 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2149 rfl (by decide +kernel) rfl (by decide +kernel) |>.alu hn 2150 rfl (by decide +kernel) rfl (by decide +kernel)
  exact h.pick 86 rfl rfl (h.pick 87 rfl H.setup.host.dividers.2.1 (h.pick 2311 rfl (cvt_field (o := 8) rfl) (h.pick 2312 rfl (cvt_field (o := 9) rfl) .nil)))

/-- The lines between two steps of the counter. -/
def turnS : List (Nat × Nat) := [(2157, 3854), (3856, 3871)]
def turnX : List (Nat × Nat) := [(2156, 2157), (3855, 3856)]
theorem turn_closed : closed turnS turnX = true := by decide +kernel
theorem turn_still : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS turnS q) = true := by decide +kernel

theorem turn_div (s : Setup k d) {v a b c e f : Nat} (hv : v < B k * 32) (h1 : a = AluOp.apply (.mulHi 32 false) [v, (k.arg 25).field 4 4] ∨ a = AluOp.apply (.mulHi 32 false) [(k.arg 25).field 4 4, v])
    (h2 : b = AluOp.apply (.sub 32) [v, a]) (h3 : c = AluOp.apply (.shr 32 false) [b, (k.arg 25).field 8 1]) (h4 : e = AluOp.apply (.add 32) [c, a]) (h5 : f = AluOp.apply (.shr 32 false) [e, (k.arg 25).field 9 1]) : f = v / 32 :=
  s.host.dividers.2.quot hv (by have := (tasks_total s).2; omega) rfl rfl h1 h2 h3 h4 h5

theorem turn_mod (s : Setup k d) {v : Nat} (hv : v < B k * 32) : AluOp.apply (.sub 32) [v, AluOp.apply (.mulLo 32) [v / 32, 32]] = v % 32 := by
  have := (tasks_total s).2
  rw [a_mul, Nat.mod_eq_of_lt (by omega), a_sub_nat (by omega) (by omega)]; omega

scoped macro "dep103" : term => `(fun v v' h => ⟨fun a => by have := h 103 (by simp); omega, by simp only [h 103 (by simp)]⟩)

theorem turn_head (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n turnS (fun v => v 103 < B k * 32) fun v => [(2375, v 103 % 32), (103, v 103)] := by
  have G := H.known_div hn past
  have s := H.setup
  have L0 := (Local.nil (H := H) (t := t) (n := n) (I := turnS) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have A1 := L0.alu hn G turn_closed _ turn_still 2158 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have A2 := A1.alu hn G turn_closed _ turn_still 2159 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have A3 := A2.alu hn G turn_closed _ turn_still 2160 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have A4 := A3.alu hn G turn_closed _ turn_still 2161 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have A5 := A4.alu hn G turn_closed _ turn_still 2162 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have A6 := (A5.pick 2323 (fun _ => rfl) (fun v hv => turn_div s hv (.inr rfl) rfl rfl rfl rfl) L0).alu hn G turn_closed _ turn_still 2213 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have B1 := L0.alu hn G turn_closed _ turn_still 3856 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have B2 := B1.alu hn G turn_closed _ turn_still 3857 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have B3 := B2.alu hn G turn_closed _ turn_still 3858 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have B4 := B3.alu hn G turn_closed _ turn_still 3859 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have B5 := B4.alu hn G turn_closed _ turn_still 3860 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  have B6 := (B5.pick 4891 (fun _ => rfl) (fun v hv => turn_div s hv (.inl rfl) rfl rfl rfl rfl) L0).alu hn G turn_closed _ turn_still 3861 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)
  refine L0.add hn turn_closed _ turn_still 2375 (fun v => v 103 % 32) dep103 (by decide +kernel) fun {i r} hi hr hd hI hC => ?_
  rw [show defsOf 2375 = [2214, 3862] by decide +kernel] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hp | hp
  · exact (A6.line G hi hr hI hC hp rfl rfl (by decide +kernel)).trans (congrArg some (turn_mod s hC))
  · exact (B6.line G hi hr hI hC hp rfl rfl (by decide +kernel)).trans (congrArg some (turn_mod s hC))

/-- The row of a lane of the state warps. -/
def rowOf (t : Thread k) : Nat := t.2.val % 128

theorem known_state (hn : n ≤ (H.runs t).length) (past : H.Past t n) :
    H.Known t n [(77, Arr.pool.addr k), (71, slots k), (73, stride k), (74, 32768), (75, 16384), (2356, 128 * rowOf t)] := by
  have h := ((((((((((((H.known_tid t hn).par hn past 53 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 47 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 49 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 50 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 51 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 52 0 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 153 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2168 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2169 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2170 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2195 rfl (by decide +kernel) rfl (by decide +kernel))
  obtain ⟨-, p1, p2, p3, p4⟩ := H.setup.host.pool 17 (by simp)
  obtain ⟨q1, -⟩ := H.setup.host.pool 16 (by simp)
  have q1 := (H.setup.host.pool 17 (by simp)).1
  refine h.pick 77 rfl q1 (h.pick 71 rfl rfl (h.pick 73 rfl p4 (h.pick 74 rfl p3 (h.pick 75 rfl p2 (h.pick 2356 rfl ?_ .nil)))))
  have key : ∀ x : Fin 384, AluOp.apply (.mulLo 64) [128, AluOp.apply (.cvt 64 32 false) [AluOp.apply (.or 32) [AluOp.apply (.and 32) [x.val, 96], AluOp.apply (.and 32) [x.val, 31]]]] = 128 * (x.val % 128) := by decide +kernel
  exact (congrArg (fun z => AluOp.apply (.mulLo 64) [z, _]) p1).trans (key ⟨t.2.val, H.setup.tid t⟩)

/-- The stores of the state vectors and what comes just before. -/
def slotS : List (Nat × Nat) := [(3748, 3854)]
def slotX : List (Nat × Nat) := [(3747, 3748)]
theorem slot_closed : closed slotS slotX = true := by decide +kernel
theorem slot_still : ([103, 4680].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS slotS q) = true := by decide +kernel

/-- The slot that a store of a state vector is guarded by. -/
def SlotOk (k : KLaunch) (r : Nat) : Prop := AluOp.apply (.and 1) [AluOp.apply (.setp .gt 32 true) [r, 4294967295], AluOp.apply (.setp .lt 32 false) [r, slots k]] ≠ 0

theorem SlotOk.lt {r : Nat} (h : SlotOk k r) : r % 2 ^ 32 < slots k := by
  have e : ∀ x y, AluOp.apply (.setp .gt 32 true) [r, x] = AluOp.apply (.setp .gt 32 true) [r % 2 ^ 32, x] ∧ AluOp.apply (.setp .lt 32 false) [r, y] = AluOp.apply (.setp .lt 32 false) [r % 2 ^ 32, y] := fun x y => by
    constructor
    · rw [a_gts, a_gts]; unfold toInt; rw [Nat.mod_mod]
    · rw [a_ltu, a_ltu, Nat.mod_mod]
  unfold SlotOk at h
  rw [(e _ (slots k)).1, (e 0 _).2] at h
  exact ((slot_guard (Nat.mod_lt _ (by decide)) rfl rfl rfl).1 h).2

theorem head_parts (x : Fin 32) :
    let a := AluOp.apply (.add 32) [x.val, AluOp.apply (.shr 32 false) [x.val, 31]]
    AluOp.apply (.cvt 64 32 true) [AluOp.apply (.sub 32) [x.val, AluOp.apply (.and 32) [a, 4294967294]]] = x.val % 2 ∧ AluOp.apply (.cvt 64 32 true) [AluOp.apply (.shr 32 true) [a, 1]] = x.val / 2 := by
  revert x; decide +kernel

theorem state_address (s : Setup k d) {h r e : Nat} (hh : h < 32) (he : e < 128) (hr : r < slots k) :
    AluOp.apply (.add 64) [Arr.pool.addr k, AluOp.apply (.shl 64) [AluOp.apply (.add 64) [AluOp.apply (.madLo 64) [stride k, r, AluOp.apply (.madLo 64) [16384, h % 2, AluOp.apply (.mulLo 64) [32768, h / 2]]], 128 * e], 2]] = stateAt k r h e 0 := by
  have h1 := Setup.state_bounds hr
  have h2 := s.below .pool
  unfold state at h1
  unfold stateAt state
  rw [a_mul, a_mad, a_mad, a_add, a_add, a_shl (P := 4) (by decide)]
  rw [Nat.mul_assoc] at h1 ⊢
  generalize stride k * r = z at *
  omega

scoped macro "dep2" : term => `(fun v v' h => ⟨fun a => by have := h 103 (by simp); have := h 4680 (by simp); simp only [*] at *; exact a, by simp only [h 103 (by simp), h 4680 (by simp)]⟩)

theorem state_at (hn : n ≤ (H.runs t).length) (past : H.Past t n) :
    H.Local t n slotS (fun v => v 103 < B k * 32 ∧ SlotOk k (v 4680)) fun v => [(4739, stateAt k (v 4680 % 2 ^ 32) (v 103 % 32) (rowOf t) 0)] := by
  have G := H.known_state hn past
  have s := H.setup
  have hd : H.Local t n turnS (fun v => v 103 < B k * 32) fun v => [(2407, v 103 % 32 % 2), (2408, v 103 % 32 / 2)] := by
    have L := ((((((((turn_head hn past).alu hn G turn_closed _ turn_still 2244 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)).alu hn G turn_closed _ turn_still 2245 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)).alu hn G turn_closed _ turn_still 2246 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)).alu hn G turn_closed _ turn_still 2247 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)).alu hn G turn_closed _ turn_still 2248 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)).alu hn G turn_closed _ turn_still 2249 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel)).alu hn G turn_closed _ turn_still 2250 rfl (by decide +kernel) (fun _ => rfl) dep103 (by decide +kernel) (by decide +kernel))
    exact L.pick 2407 (fun _ => rfl) (fun v _ => (head_parts ⟨v 103 % 32, Nat.mod_lt _ (by decide)⟩).1) (L.pick 2408 (fun _ => rfl) (fun v _ => (head_parts ⟨v 103 % 32, Nat.mod_lt _ (by decide)⟩).2) .nil)
  have L0 := (hd.weaken (I' := slotS) (C' := fun v => v 103 < B k * 32 ∧ SlotOk k (v 4680)) (fun p hp => by simp [inS, slotS, turnS] at hp ⊢; omega) fun v h => h.1).self hn 4680 rfl
  have L1 := L0.alu hn G slot_closed _ slot_still 3753 rfl (by decide +kernel) (fun _ => rfl) dep2 (by decide +kernel) (by decide +kernel)
  have L2 := L1.alu hn G slot_closed _ slot_still 3754 rfl (by decide +kernel) (fun _ => rfl) dep2 (by decide +kernel) (by decide +kernel)
  have L3 := L2.alu hn G slot_closed _ slot_still 3755 rfl (by decide +kernel) (fun _ => rfl) dep2 (by decide +kernel) (by decide +kernel)
  have L4 := L3.alu hn G slot_closed _ slot_still 3756 rfl (by decide +kernel) (fun _ => rfl) dep2 (by decide +kernel) (by decide +kernel)
  have L5 := L4.alu hn G slot_closed _ slot_still 3757 rfl (by decide +kernel) (fun _ => rfl) dep2 (by decide +kernel) (by decide +kernel)
  have L6 := L5.alu hn G slot_closed _ slot_still 3775 rfl (by decide +kernel) (fun _ => rfl) dep2 (by decide +kernel) (by decide +kernel)
  have L7 := L6.alu hn G slot_closed _ slot_still 3776 rfl (by decide +kernel) (fun _ => rfl) dep2 (by decide +kernel) (by decide +kernel)
  refine L7.pick 4739 (fun _ => rfl) (fun v hv => ?_) .nil
  have e : AluOp.apply (.cvt 64 32 false) [v 4680] = v 4680 % 2 ^ 32 := by rw [a_cvt]; omega
  rw [e]
  exact state_address s (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hv.2.lt

end History
end Lachesis.GatedDelta
