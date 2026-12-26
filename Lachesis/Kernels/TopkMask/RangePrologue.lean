import Kernels.TopkMask.RangeRows
import Kernels.TopkMask.RangeAlu

/-! # From the eight parameters to the first row

The shared-memory layout, addresses and loop invariants are computed
once per thread. The group count is nonzero. Adding it to the last
row index cannot carry, so PC23 never branches around the row loop. -/

namespace Lachesis.TopkMask
open Front Flow

variable {S : Launches} {Q T : Type}

private def groupRegs (t : S.Thread) (state : Nat) : Regs :=
  let l := S.launches[t.1].ℓ
  let a := t.2.1.val / 3
  let base := state + 3104 * a
  [(23, rows l - 1 + groups l), (21, groups l), (19, base), (18, base), (16, t.2.2.val),
   (15, a), (14, t.2.1.val), (12, l.arg 0), (11, l.arg 1), (10, 3), (9, chunk l),
   (7, rows l), (6, vocab l), (5, l.arg 2)]

private def columnRegs (t : S.Thread) (state : Nat) : Regs :=
  let l := S.launches[t.1].ℓ
  let c := t.2.1.val % 3
  let u := t.2.2.val
  let L := span l c
  let base := state + 3104 * (t.2.1.val / 3)
  [(43, 1040 + 4 * u), (42, 1040), (41, c ||| u), (40, base + u * 4),
   (38, ind (c = 0 ∧ u < 256)), (35, base + 3080), (34, L + u), (33, c * chunk l),
   (32, 4 * u), (31, L), (30, L), (29, c * chunk l + L), (27, c * chunk l)] ++
    groupRegs t state

private def tripRegs (t : S.Thread) (state : Nat) : Regs :=
  let l := S.launches[t.1].ℓ
  let u := t.2.2.val
  let L := span l (t.2.1.val % 3)
  [(58, L + u + 3072), (57, L + u + 2048), (56, 0), (55, 1023), (51, 4 * u + 4096),
   (50, (L - 1 - 4 * u) &&& 4096), (49, L - 1 - u), (46, L + u + 1024),
   (45, L - 1 - 4 * u)] ++ columnRegs t state

private theorem clear_low {L : Nat} (hl : L ≤ 57588) (ha : L % 4 = 0) :
    AluOp.apply (.and 32) [L, 4294967292] = L := by
  rw [a_and (lt_of_le_of_lt Nat.and_le_right (by decide)), span_mask ha hl]

private theorem set_high {x : Nat} (hx : x < 4096) :
    AluOp.apply (.or 32) [x, 4096] = x + 4096 := by
  change (x ||| 2^12) % 2^32 = _
  rw [Nat.or_two_pow_eq_add_of_lt hx, Nat.mod_eq_of_lt (by omega)]

private theorem max_left {x y : Nat} (hx : x < 2 ^ 32) (hy : y ≤ x) :
    AluOp.apply (.max 32 false) [x, y] = x := by
  change (if decide (((x % 2 ^ 32 : Nat) : Int) < ((y % 2 ^ 32 : Nat) : Int)) = true
          then y % 2 ^ 32 else x % 2 ^ 32) = x
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega)]
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  split <;> omega

namespace History
variable (H : History S) {P : Plan (Option Nat × Loc) Q T} {t : S.Thread}
  {n m state : Nat} {q : Q}
include H

set_option maxHeartbeats 1000000 in
private theorem prologue_groups (hc : Call state t.1.val S.launches[t.1])
    (cont : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      n 24 m (groupRegs t state) q) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      (n + 16) 8 m (paramRegs S.launches[t.1].ℓ ++ entryRegs t) q := by
  let a := t.2.1.val / 3
  let N := rows S.launches[t.1].ℓ
  let G := groups S.launches[t.1].ℓ
  have h := H.ofText t
  have ht := H.cta t
  have hg := hc.groups_bounds
  have hb := global_below H.accepts hc.slots.1
  have hn := hc.batch
  have last : AluOp.apply (.add 32) [N, 4294967295] = N - 1 := by rw [a_add]; omega
  have cmp : AluOp.apply (.setp .lt 32 false) [N - 1 + G, N - 1] = 0 := by
    rw [a_ltu]
    exact ind_zero (by omega)
  unfold paramRegs
  rw [hc.param_values.2.1, hc.param_values.2.2.1, hc.param_values.2.2.2]
  refine Go.alu (pc := 8) (ns := [S.launches[t.1].ℓ.arg 1]) (w := S.launches[t.1].ℓ.arg 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [S.launches[t.1].ℓ.arg 0]) (w := S.launches[t.1].ℓ.arg 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [state]) (w := state) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.1.val]) (w := t.2.1.val) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.1.val, 3]) (w := a) h rfl rfl rfl rfl rfl
    (a_div_nat (by omega) (by decide)) ?_
  refine Go.alu (pc := 13) (ns := [t.2.2.val]) (w := t.2.2.val) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 14) (ns := [a, 3104]) (w := 3104 * a) h rfl rfl rfl rfl rfl
    ((a_wide (by omega) (by decide)).trans (Nat.mul_comm ..)) ?_
  refine Go.alu (pc := 15) (ns := [state, 3104 * a]) (w := state + 3104 * a) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 16) (ns := [state, 3104 * a]) (w := state + 3104 * a) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 17) (ns := [3 * G]) (w := 3 * G) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [3 * G, 3]) (w := G) h rfl rfl rfl rfl rfl
    ((a_div_nat (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 19) (ns := [N, 4294967295]) (w := N - 1) h rfl rfl rfl rfl rfl last ?_
  refine Go.alu (pc := 20) (ns := [N - 1, G]) (w := N - 1 + G) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 21) (ns := [N - 1 + G, N - 1]) (w := 0) h rfl rfl rfl rfl rfl cmp ?_
  refine Go.alu (pc := 22) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 23) (w := 0) h rfl rfl rfl rfl ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

set_option maxHeartbeats 1000000 in
private theorem prologue_columns (hc : Call state t.1.val S.launches[t.1])
    (cont : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      n 42 m (columnRegs t state) q) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      (n + 18) 24 m (groupRegs t state) q := by
  let c := t.2.1.val % 3
  let u := t.2.2.val
  let C := chunk S.launches[t.1].ℓ
  let L := span S.launches[t.1].ℓ c
  let base := state + 3104 * (t.2.1.val / 3)
  have h := H.ofText t
  have ht := H.cta t
  have hg := hc.groups_bounds
  have hu := H.tid t
  have hb := global_below H.accepts hc.slots.1
  have hc' : c < 3 := Nat.mod_lt _ (by decide)
  have hw := hc.width
  have hm := Nat.mul_le_mul_right C (show c ≤ 2 by omega)
  have hC := hc.chunk_bounds
  have hL := hc.span_bounds hc'
  have rem : AluOp.apply (.rem 32 false) [t.2.1.val, 3] = c := by
    change t.2.1.val % 2 ^ 32 % (3 % 2 ^ 32) = c
    rw [Nat.mod_eq_of_lt (show t.2.1.val < 2 ^ 32 by omega)]
    rfl
  have e : AluOp.apply (.min 32 false) [c * C + C, vocab S.launches[t.1].ℓ] = c * C + L := by
    rw [a_min (by omega) (by omega), Nat.min_comm]
    exact (hc.span_end hc').symm
  have heq : AluOp.apply (.setp .eq 32 true) [c, 0] = ind (c = 0) := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with eq | eq | eq <;> rw [eq] <;> rfl
  have hlt : AluOp.apply (.setp .lt 32 false) [u, 256] = ind (u < 256) := by
    rw [a_ltu, Nat.mod_eq_of_lt (show u < 2 ^ 32 by omega)]; rfl
  refine Go.alu (pc := 24) (ns := [t.2.1.val, 3]) (w := c) h rfl rfl rfl rfl rfl rem ?_
  refine Go.alu (pc := 25) (ns := [c, C]) (w := c * C) h rfl rfl rfl rfl rfl
    ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 26) (ns := [c * C, C]) (w := c * C + C) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 27) (ns := [c * C + C, vocab S.launches[t.1].ℓ]) (w := c * C + L) h rfl rfl rfl rfl rfl e ?_
  refine Go.alu (pc := 28) (ns := [c * C + L, c * C]) (w := L) h rfl rfl rfl rfl rfl
    ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 29) (ns := [L, 4294967292]) (w := L) h rfl rfl rfl rfl rfl
    (clear_low (by omega) hL.2.2) ?_
  refine Go.alu (pc := 30) (ns := [u, 2]) (w := 4 * u) h rfl rfl rfl rfl rfl
    ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 31) (ns := [c * C]) (w := c * C) h rfl rfl rfl rfl rfl
    ((a_cvt _).trans (by omega)) ?_
  refine Go.alu (pc := 32) (ns := [L, u]) (w := L + u) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 33) (ns := [base, 3080]) (w := base + 3080) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 34) (ns := [c, 0]) h rfl rfl rfl rfl rfl heq ?_
  refine Go.alu (pc := 35) (ns := [u, 256]) h rfl rfl rfl rfl rfl hlt ?_
  refine Go.alu (pc := 36) (ns := [ind (c = 0), ind (u < 256)]) h rfl rfl rfl rfl rfl ind_and ?_
  refine Go.alu (pc := 37) (ns := [u, 4]) (w := u * 4) h rfl rfl rfl rfl rfl
    (a_wide (by omega) (by decide)) ?_
  refine Go.alu (pc := 38) (ns := [base, u * 4]) (w := base + u * 4) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 39) (ns := [c, u]) (w := c ||| u) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by omega) (by omega))) ?_
  refine Go.alu (pc := 40) (ns := [1040]) (w := 1040) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 41) (ns := [1040, 4 * u]) (w := 1040 + 4 * u) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

set_option maxHeartbeats 1000000 in
private theorem prologue_trips (hc : Call state t.1.val S.launches[t.1])
    (cont : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      n 57 m (tripRegs t state) q) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      (n + 15) 42 m (columnRegs t state) q := by
  let c := t.2.1.val % 3
  let u := t.2.2.val
  let A := c * chunk S.launches[t.1].ℓ
  let L := span S.launches[t.1].ℓ c
  let neg := fun x => AluOp.apply (.not 32) [x]
  have h := H.ofText t
  have hu := H.tid t
  have hc' : c < 3 := Nat.mod_lt _ (by decide)
  have hm := Nat.mul_le_mul_right (chunk S.launches[t.1].ℓ) (show c ≤ 2 by omega)
  have hC := hc.chunk_bounds
  have hL := hc.span_bounds hc'
  refine Go.alu (pc := 42) (ns := [4 * u]) (w := neg (4 * u)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [L, neg (4 * u)]) (w := L - 1 - 4 * u) h rfl rfl rfl rfl rfl
    (add_not (by omega) (by omega)) ?_
  refine Go.alu (pc := 44) (ns := [L + u, 1024]) (w := L + u + 1024) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 45) (ns := [A]) (w := neg A) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [A + L, neg A]) (w := L - 1) h rfl rfl rfl rfl rfl
    ((add_not (x := A + L) (y := A) (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 47) (ns := [L - 1, u]) (w := L - 1 - u) h rfl rfl rfl rfl rfl
    (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 48) (ns := [L - 1 - 4 * u, 4096]) (w := (L - 1 - 4 * u) &&& 4096)
    h rfl rfl rfl rfl rfl (a_and (lt_of_le_of_lt Nat.and_le_right (by decide))) ?_
  refine Go.alu (pc := 49) (ns := [4 * u, 4096]) (w := 4 * u + 4096)
    h rfl rfl rfl rfl rfl (set_high (by omega)) ?_
  refine Go.alu (pc := 50) (ns := [L + u + 1024, L]) (w := L + u + 1024)
    h rfl rfl rfl rfl rfl (max_left (by omega) (by omega)) ?_
  refine Go.alu (pc := 51) (ns := [u]) (w := neg u) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 52) (ns := [L + u + 1024, neg u]) (w := L + 1023) h rfl rfl rfl rfl rfl
    ((add_not (x := L + u + 1024) (y := u) (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 53) (ns := [L + 1023, L]) (w := 1023) h rfl rfl rfl rfl rfl
    ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 54) (ns := [1023, 3072]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 55) (ns := [L + u, 2048]) (w := L + u + 2048) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 56) (ns := [L + u, 3072]) (w := L + u + 3072) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

set_option maxHeartbeats 1000000 in
theorem prologue (hc : Call state t.1.val S.launches[t.1])
    (body : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      n 69 m (rowRegs t state 0 0) q) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      (n + 61) 8 m (paramRegs S.launches[t.1].ℓ ++ entryRegs t) q := by
  refine H.prologue_groups (n := n + 45) hc ?_
  refine H.prologue_columns (n := n + 27) hc ?_
  refine H.prologue_trips (n := n + 12) hc ?_
  let c := t.2.1.val % 3
  let u := t.2.2.val
  let A := c * chunk S.launches[t.1].ℓ
  let L := span S.launches[t.1].ℓ c
  let G := groups S.launches[t.1].ℓ
  let last := rows S.launches[t.1].ℓ - 1 + G
  have h := H.ofText t
  have hu := H.tid t
  have hc' : c < 3 := Nat.mod_lt _ (by decide)
  have hm := Nat.mul_le_mul_right (chunk S.launches[t.1].ℓ) (show c ≤ 2 by omega)
  have hC := hc.chunk_bounds
  have hL := hc.span_bounds hc'
  have hg := hc.groups_bounds
  have hr := hc.rounds_bounds
  have hnot : AluOp.apply (.not 1) [ind (c = 0 ∧ u < 256)] = if c = 0 ∧ u < 256 then 0 else 1 := by
    by_cases b : c = 0 ∧ u < 256 <;> simp [ind, b] <;> rfl
  refine Go.alu (pc := 57) (ns := [4 * u]) (w := 4 * u) h rfl rfl rfl rfl rfl
    ((a_cvt _).trans (by omega)) ?_
  refine Go.alu (pc := 58) (ns := [4 * u, A]) (w := 4 * u + A) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 59) (ns := [1040, 2080]) (w := 3120) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 60) (ns := [u, 4]) (w := 16 * u) h rfl rfl rfl rfl rfl
    ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 61) (ns := [3120, 16 * u]) (w := 3120 + 16 * u) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 62) (ns := [L + u, A]) (w := L + u + A) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 63) (ns := [L + u, 2]) (w := 4 * (L + u)) h rfl rfl rfl rfl rfl
    ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 64) (ns := [3120, 4 * (L + u)]) (w := 3120 + 4 * (L + u))
    h rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 65) (ns := [last, G]) (w := rounds S.launches[t.1].ℓ) h rfl rfl rfl rfl
    (div_ok (by omega)) (a_div_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 66) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 67) (ns := [ind (c = 0 ∧ u < 256)]) h rfl rfl rfl rfl rfl hnot ?_
  refine Go.alu (pc := 68) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) body

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.prologue
