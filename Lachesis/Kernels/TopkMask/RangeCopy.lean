import Kernels.TopkMask.RangeTransfer

/-! # Copying a row when k reaches the vocabulary width

One or two vectors move by the same addresses on the input and
output sides. Each output vector contains all four load results,
even if the plan is followed before read values are established.
The scalar tail, PC112–171, is unreachable. -/

namespace Lachesis.TopkMask.Copy
open Front Flow VectorPass

variable {S : Launches} {bad : StepOut (Option Nat × Loc) → Prop}
  {t : S.Thread} {state i phase m n j r : Nat} {tail : Script (Option Nat × Loc) Nat}

def writes (t : S.Thread) (r j : Nat) (u : Told) (p : Pick) :=
  [(tag 93 104 106 (count t) j, Action.writes .weak (words t r j 1) (loaded u p))]

def script (t : S.Thread) (r : Nat) (tail : Script (Option Nat × Loc) Nat) :=
  suffix t r (tag 91 102 105 (count t)) (writes t r) tail 0

theorem records (t : S.Thread) (r : Nat) (tail : Script (Option Nat × Loc) Nat) (m : Nat)
    (o : Replies) :
    script t r tail m o =
      (List.range (count t)).flatMap (fun j =>
        [(tag 91 102 105 (count t) j, Action.reads (words t r j 0) (o j).1),
         (tag 93 104 106 (count t) j, Action.writes .weak (words t r j 1)
           (loaded (o j).1 (o j).2))]) ++ tail m (fun j => o (j + count t)) :=
  VectorPass.records t r _ (writes t r) tail m o

private def frame (t : S.Thread) (r state i phase j : Nat) : Regs :=
  (93, r * vocab S.launches[t.1].ℓ + t.2.1.val % 3 * chunk S.launches[t.1].ℓ) ::
  (83, cursor 4 t.2.2.val j) :: rowRegs t state i phase

private def loop (t : S.Thread) (r state i phase m : Nat) (bad : StepOut (Option Nat × Loc) → Prop)
    (tail : Script (Option Nat × Loc) Nat) (j n : Nat) :=
  Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
    (fun _ => True) n (if j < count t then 98 else 110) m (frame t r state i phase j)
      (suffix t r (tag 91 102 105 (count t)) (writes t r) tail j)

variable (H : History S)
include H

set_option maxHeartbeats 1000000 in
private theorem pair (hr : r < rows S.launches[t.1].ℓ)
    (hj : j + 1 < count t) (even : j % 2 = count t % 2)
    (cont : loop t r state i phase m bad tail (j+2) n) :
    loop t r state i phase m bad tail j (n+12) := by
  have h := H.ofText t
  have hj' : j < count t := by omega
  have hx := cursor_bound H hj'
  have hoff := byte_bound H hr hj'
  have low := (elems H hr hj' (by decide : 0 < 2)).1
  have high := (elems H hr hj' (by decide : 1 < 2)).1
  let A := r * vocab S.launches[t.1].ℓ + t.2.1.val % 3 * chunk S.launches[t.1].ℓ
  let x := cursor 4 t.2.2.val j
  let y := cursor 4 t.2.2.val (j+2)
  let q := S.launches[t.1].ℓ.arg 0
  let p := S.launches[t.1].ℓ.arg 1
  let off := atByte t r j
  have idx : 4 * (A + x) = off := rfl
  have base : A + x < 2^64 := by omega
  unfold loop at *
  rw [ite_eq_left hj']
  refine Go.alu (pc := 98) (ns := [x]) (w := x) h rfl rfl rfl rfl rfl
    ((a_cvt _).trans (by omega)) ?_
  refine Go.alu (pc := 99) (ns := [A, x]) (w := A + x) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt base)) ?_
  refine Go.alu (pc := 100) (ns := [A + x, 2]) (w := off) h rfl rfl rfl rfl rfl
    ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 101) (ns := [q, off]) (w := q + off) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine VectorPass.load (pc := 102) H hr hj' rfl (tag_first even) rfl
    (at_addr (u := 97) rfl (by omega)) ?_
  intro u p'
  refine Go.alu (pc := 103) (ns := [p, off]) (w := p + off) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  rw [writes, tag_first even, List.foldr_cons, List.foldr_nil]
  refine VectorPass.store (pc := 104) H hr hj' rfl rfl rfl (at_addr (u := 102) rfl (by omega)) rfl ?_
  refine VectorPass.load (pc := 105) H hr hj rfl (tag_second even) rfl
    (at_next (u := 97) (j := j) (i := 0) rfl (elems H hr hj (by decide)).1) ?_
  intro v p''
  rw [writes, tag_second even, List.foldr_cons, List.foldr_nil]
  refine VectorPass.store (pc := 106) H hr hj rfl rfl rfl
    (at_next (u := 102) (j := j) (i := 1) rfl (elems H hr hj (by decide)).1) rfl ?_
  refine Go.alu (pc := 107) (ns := [x, 8192]) (w := y) h rfl rfl rfl rfl rfl ?_ ?_
  · unfold y
    rw [a_add, cursor_pair, Nat.mod_eq_of_lt (by omega)]
  refine Go.alu (pc := 108) (ns := [y, span S.launches[t.1].ℓ (t.2.1.val % 3)]) h
    rfl rfl rfl rfl rfl (back H hj') ?_
  refine Go.bra (pc := 109) (w := ind (j + 2 < count t)) h rfl rfl rfl ?_ ?_
  · intro b
    rw [ite_eq_left (ind_ne.mp b)] at cont
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont
  · intro b
    rw [ite_eq_right (ind_eq.mp b)] at cont
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

private theorem finish
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 172 m (rowRegs t state i phase) tail) :
    loop t r state i phase m bad tail (count t) (n+2) := by
  have h := H.ofText t
  obtain ⟨_, hc⟩ := H.call t.1
  have hl := hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have hu := H.tid t
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  have cmp : AluOp.apply (.setp .ge 32 false) [L + t.2.2.val, L] = 1 := by
    rw [a_geu]
    exact ind_one (by omega)
  unfold loop
  rw [ite_eq_right (Nat.lt_irrefl _), VectorPass.done]
  refine Go.alu (pc := 110) (ns := [L + t.2.2.val, L]) h rfl rfl rfl rfl rfl cmp ?_
  refine Go.taken (pc := 111) (w := 1) h rfl rfl rfl (by decide) ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

private def firstRegs (t : S.Thread) (r state i phase j : Nat) : Regs :=
  (83, cursor 4 t.2.2.val j) :: (82, r * vocab S.launches[t.1].ℓ) :: rowRegs t state i phase

set_option maxHeartbeats 1000000 in
private theorem pass (hr : r < rows S.launches[t.1].ℓ)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 172 m (rowRegs t state i phase) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+90) 95 m (firstRegs t r state i phase (count t % 2))
      (suffix t r (tag 91 102 105 (count t)) (writes t r) tail (count t % 2)) := by
  have h := H.ofText t
  have hv := bounds H t
  have hu := H.tid t
  obtain ⟨_, hc⟩ := H.call t.1
  have hl := hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  let A := t.2.1.val % 3 * chunk S.launches[t.1].ℓ
  let R := r * vocab S.launches[t.1].ℓ
  have cmp : AluOp.apply (.setp .lt 32 false) [L - 1 - 4 * t.2.2.val, 4096] = 0 := by
    rw [a_ltu]
    exact ind_zero (by omega)
  have small : R + A < 2 ^ 64 := by
    have hb := byte_bound H hr (j := 0) (by omega)
    unfold atByte at hb
    omega
  have go := VectorPass.pairs (P := loop t r state i phase m bad tail) (cost := 12)
    (finish H cont) (fun _ _ hj he => pair H hr hj he)
  unfold loop at go
  rw [ite_eq_left (show count t % 2 < count t by omega)] at go
  refine Go.alu (pc := 95) (ns := [L - 1 - 4 * t.2.2.val, 4096]) h rfl rfl rfl rfl rfl cmp ?_
  refine Go.past (pc := 96) (w := 0) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 97) (ns := [R, A]) (w := R + A) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt small)) ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (go.mono (by omega))

set_option maxHeartbeats 1000000 in
private theorem single (hr : r < rows S.launches[t.1].ℓ) (ho : count t % 2 = 1)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 95 m (firstRegs t r state i phase 1)
      (suffix t r (tag 91 102 105 (count t)) (writes t r) tail 1)) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+7) 88 m ((82,r * vocab S.launches[t.1].ℓ)::rowRegs t state i phase)
      (script t r tail) := by
  have h := H.ofText t
  have hj : 0 < count t := by have := bounds H t; omega
  have hoff := byte_bound H hr hj
  have low := (elems H hr hj (by decide : 0 < 2)).1
  have high := (elems H hr hj (by decide : 1 < 2)).1
  let A := 4 * t.2.2.val + t.2.1.val % 3 * chunk S.launches[t.1].ℓ
  let R := r * vocab S.launches[t.1].ℓ
  let q := S.launches[t.1].ℓ.arg 0
  let p := S.launches[t.1].ℓ.arg 1
  let off := atByte t r 0
  have idx : 4 * (A + R) = off := by unfold A R off atByte cursor; omega
  have base : A + R < 2^64 := by omega
  unfold script
  refine Go.alu (pc := 88) (ns := [A, R]) (w := A + R) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt base)) ?_
  refine Go.alu (pc := 89) (ns := [A + R, 2]) (w := off) h rfl rfl rfl rfl rfl
    ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 90) (ns := [q, off]) (w := q + off) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine VectorPass.load (pc := 91) H hr hj rfl (tag_single ho) rfl
    (at_addr (u := 86) rfl (by omega)) ?_
  intro u p'
  refine Go.alu (pc := 92) (ns := [p, off]) (w := p + off) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  rw [writes, tag_single ho, List.foldr_cons, List.foldr_nil]
  refine VectorPass.store (pc := 93) H hr hj rfl rfl rfl (at_addr (u := 91) rfl (by omega)) rfl ?_
  refine Go.alu (pc := 94) (ns := [4 * t.2.2.val + 4096]) (w := 4 * t.2.2.val + 4096)
    h rfl rfl rfl rfl rfl rfl ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

set_option maxHeartbeats 1000000 in
theorem go (hr : r < rows S.launches[t.1].ℓ)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 172 m (rowRegs t state i phase) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+128) 81 m ((71, r)::rowRegs t state i phase) (script t r tail) := by
  have h := H.ofText t
  obtain ⟨_, hc⟩ := H.call t.1
  have hu := H.tid t
  have hl := hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have hb := (hc.word_bounds hr (x := 0) (by have := hc.width; omega)).2.1
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  let x := 4 * t.2.2.val
  let R := r * vocab S.launches[t.1].ℓ
  have cmp : AluOp.apply (.setp .ge 32 false) [x, L] = 0 := by
    rw [a_geu]
    exact ind_zero (by omega)
  refine Go.alu (pc := 81) (ns := [x, L]) h rfl rfl rfl rfl rfl cmp ?_
  refine Go.past (pc := 82) (w := 0) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 83) (ns := [(L - 1 - x) &&& 4096, 0]) (w := test t)
    h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 84) (ns := [r, vocab S.launches[t.1].ℓ]) (w := R) h rfl rfl rfl rfl rfl
    ((a_mul ..).trans (Nat.mod_eq_of_lt hb)) ?_
  refine Go.alu (pc := 85) (ns := [R]) (w := R) h rfl rfl rfl rfl rfl
    ((a_cvt _).trans (by omega)) ?_
  refine Go.alu (pc := 86) (ns := [x]) (w := x) h rfl rfl rfl rfl rfl rfl ?_
  have go := pass H hr cont
  refine Go.bra (pc := 87) (w := test t) h rfl rfl rfl ?_ ?_
  · intro b
    have ne := mt (odd t).mpr b
    rw [show count t % 2 = 0 by omega] at go
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (go.mono (by omega))
  · intro b
    have ho := (odd t).mp b
    rw [ho] at go
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)
      ((single H hr ho go).mono (by omega))

end Lachesis.TopkMask.Copy
#print axioms Lachesis.TopkMask.Copy.records
#print axioms Lachesis.TopkMask.Copy.go
