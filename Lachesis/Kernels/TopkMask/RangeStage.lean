import Kernels.TopkMask.RangeStageWord

/-! # Walking the vector staging loop

The 44-instruction body handles two vectors per iteration. The loop
frame consists of the current cursor, k and the fixed row registers.
No instruction in this pass needs the scalar tail. -/

namespace Lachesis.TopkMask.Stage
open Front Flow VectorPass

variable {S : Launches} {t : S.Thread} {k r state i phase j : Nat}
  {m n : Nat} {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private def base (t : S.Thread) (r k state i phase : Nat) : Regs :=
  (73,k) :: Lane.work t state i phase r

private def frame (t : S.Thread) (r k state i phase j : Nat) : Regs :=
  (174,cursor 4 t.2.2.val j) :: base t r k state i phase

private theorem live :
    Keeps (base t r k state i phase) (base t r k state i phase) := by
  repeat' first | exact trivial | refine ⟨rfl, ?_⟩

private def loop (t : S.Thread) (r k state i phase m : Nat) (bad : Record → Prop)
    (tail : Route) (j n : Nat) :=
  Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
    (fun _ => True) n (if j < count t then 224 else 268) m (frame t r k state i phase j)
      (suffix t r (tag 207 228 248 (count t)) (writes t) tail j)

variable (H : History S)
include H

set_option maxHeartbeats 1800000 in
private theorem pair (hr : r < rows S.launches[t.1].ℓ)
    (hj : j + 1 < count t) (hp : j % 2 = count t % 2)
    (cont : loop t r k state i phase m bad tail (j+2) n) :
    loop t r k state i phase m bad tail j (n+44) := by
  have h := H.ofText t
  have hj' : j < count t := by omega
  have hx := cursor_bound H hj'
  have hoff := byte_bound H hr hj'
  have low := (elems H hr hj' (by decide : 0 < 2)).1
  let A := t.2.1.val % 3 * chunk S.launches[t.1].ℓ
  let R := r * vocab S.launches[t.1].ℓ
  let q := S.launches[t.1].ℓ.arg 0
  let x := cursor 4 t.2.2.val j
  let off := atByte t r j
  have idx : 4 * R + 4 * (x + A) = off := by unfold R A x off atByte; omega
  unfold loop at cont ⊢
  rw [ite_eq_left hj']
  refine Go.alu (pc := 224) (ns := [x]) (w := x) h rfl rfl rfl rfl rfl
    ((a_cvt _).trans (by omega)) ?_
  refine Go.alu (pc := 225) (ns := [x,A]) (w := x+A) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 226) (ns := [x+A,2]) (w := 4*(x+A)) h rfl rfl rfl rfl rfl
    ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 227) (ns := [q+4*R,4*(x+A)]) (w := q+off) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (by omega)) ?_
  refine VectorPass.load (pc := 228) H hr hj' rfl (tag_first hp) rfl
    (at_addr (u := 197) rfl (by omega)) ?_
  intro u p
  rw [writes_first hp]
  let f := fun e => (u.own e).loaded 4 (p.num e)
  refine convert (pc := 229) (a := 198) (d := 202) (x := f 0) H
    (by decide) rfl (by decide) rfl rfl rfl ?_
  refine Go.alu (pc := 232) (ns := [x,2]) (w := 4*x) h rfl rfl rfl rfl rfl
    ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 233) (ns := [1040]) (w := 1040) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 234) (ns := [1040,4*x]) (w := 1040+4*x) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine scalar (pc := 235) (e := 0) (δ := 2080) (a := 204) (v := make (f 0))
    H hj' (by decide) x (by omega) rfl rfl rfl rfl ?_
  refine one (pc := 236) (e := 1) (δ := 2084) (a := 199) (d := 208) (x := f 1)
    H hj' (by decide) x (by omega) (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine one (pc := 240) (e := 2) (δ := 2088) (a := 200) (d := 211) (x := f 2)
    H hj' (by decide) x (by omega) (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine one (pc := 244) (e := 3) (δ := 2092) (a := 201) (d := 214) (x := f 3)
    H hj' (by decide) x (by omega) (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine VectorPass.load (pc := 248) H hr hj rfl (tag_second hp) rfl
    (at_next (u := 197) (j := j) (i := 0) rfl (elems H hr hj (by decide)).1) ?_
  intro v p'
  rw [writes_second hp]
  let g := fun e => (v.own e).loaded 4 (p'.num e)
  refine one (pc := 249) (e := 0) (δ := 18464) (a := 217) (d := 221) (x := g 0)
    H hj (by decide) x (by rw [cursor_next]; omega) (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine one (pc := 253) (e := 1) (δ := 18468) (a := 218) (d := 224) (x := g 1)
    H hj (by decide) x (by rw [cursor_next]; omega) (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine one (pc := 257) (e := 2) (δ := 18472) (a := 219) (d := 227) (x := g 2)
    H hj (by decide) x (by rw [cursor_next]; omega) (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine one (pc := 261) (e := 3) (δ := 18476) (a := 220) (d := 230) (x := g 3)
    H hj (by decide) x (by rw [cursor_next]; omega) (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  let y := cursor 4 t.2.2.val (j+2)
  refine Go.alu (pc := 265) (ns := [x,8192]) (w := y) h rfl rfl rfl rfl rfl ?_ ?_
  · unfold y
    rw [a_add, cursor_pair, Nat.mod_eq_of_lt (by omega)]
  refine Go.alu (pc := 266) (ns := [y, span S.launches[t.1].ℓ (t.2.1.val % 3)])
    h rfl rfl rfl rfl rfl (back H hj') ?_
  refine Go.bra (pc := 267) (w := ind (j+2 < count t)) h rfl rfl rfl ?_ ?_
  · intro b
    rw [ite_eq_left (ind_ne.mp b)] at cont
    refine Go.sel ?_ cont
    exact ⟨rfl, Lane.Count.restore (bound := 173) 42 rfl rfl live⟩
  · intro b
    rw [ite_eq_right (ind_eq.mp b)] at cont
    refine Go.sel ?_ cont
    exact ⟨rfl, Lane.Count.restore (bound := 173) 42 rfl rfl live⟩

private theorem finish (cont : Walk n 344 m (base t r k state i phase) tail) :
    loop t r k state i phase m bad tail (count t) (n+2) := by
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
  refine Go.alu (pc := 268) (ns := [L+t.2.2.val,L]) h rfl rfl rfl rfl rfl cmp ?_
  refine Go.taken (pc := 269) (w := 1) h rfl rfl rfl (by decide) ?_
  exact Go.sel (Lane.Count.restore (bound := 173) 2 rfl rfl live) cont

private theorem pass (hr : r < rows S.launches[t.1].ℓ)
    (cont : Walk n 344 m (base t r k state i phase) tail) :
    Walk (n+312) 222 m (frame t r k state i phase (count t % 2))
      (suffix t r (tag 207 228 248 (count t)) (writes t) tail (count t % 2)) := by
  have h := H.ofText t
  have hv := bounds H t
  have hu := H.tid t
  obtain ⟨_, hc⟩ := H.call t.1
  have hl := hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  have cmp : AluOp.apply (.setp .lt 32 false) [L - 1 - 4 * t.2.2.val, 4096] = 0 := by
    rw [a_ltu]
    exact ind_zero (by omega)
  have go := VectorPass.pairs (P := loop t r k state i phase m bad tail) (cost := 44)
    (finish H cont) (fun _ _ hj he => pair H hr hj he)
  unfold loop at go
  rw [ite_eq_left (show count t % 2 < count t by omega)] at go
  refine Go.alu (pc := 222) (ns := [L - 1 - 4 * t.2.2.val, 4096]) h rfl rfl rfl rfl rfl cmp ?_
  refine Go.past (pc := 223) (w := 0) h rfl rfl rfl rfl ?_
  refine Go.sel ?_ (go.mono (by omega))
  exact ⟨rfl, Lane.Count.restore (bound := 173) 2 rfl rfl live⟩

set_option maxHeartbeats 1000000 in
private theorem single (hr : r < rows S.launches[t.1].ℓ) (ho : count t % 2 = 1)
    (cont : Walk n 222 m (frame t r k state i phase 1)
      (suffix t r (tag 207 228 248 (count t)) (writes t) tail 1)) :
    Walk (n+17) 205 m (base t r k state i phase) (script t r tail) := by
  have h := H.ofText t
  have hj : 0 < count t := by have := bounds H t; omega
  have hoff := byte_bound H hr hj
  have low := (elems H hr hj (by decide : 0 < 2)).1
  let A := 4 * t.2.2.val + t.2.1.val % 3 * chunk S.launches[t.1].ℓ
  let R := r * vocab S.launches[t.1].ℓ
  let q := S.launches[t.1].ℓ.arg 0
  let off := atByte t r 0
  have idx : 4 * R + 4 * A = off := by unfold R A off atByte cursor; omega
  have hu := H.tid t
  unfold script
  refine Go.alu (pc := 205) (ns := [A,2]) (w := 4*A) h rfl rfl rfl rfl rfl
    ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 206) (ns := [q+4*R,4*A]) (w := q+off) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (by omega)) ?_
  refine VectorPass.load (pc := 207) H hr hj rfl (tag_single ho) rfl
    (at_addr (u := 176) rfl (by omega)) ?_
  intro u p
  let f := fun e => (u.own e).loaded 4 (p.num e)
  refine convert (pc := 208) (a := 177) (d := 181) (x := f 0) H
    (by decide) rfl (by decide) rfl rfl rfl ?_
  refine convert (pc := 211) (a := 178) (d := 184) (x := f 1) H
    (by decide) rfl (by decide) rfl rfl rfl ?_
  refine convert (pc := 214) (a := 179) (d := 187) (x := f 2) H
    (by decide) rfl (by decide) rfl rfl rfl ?_
  refine convert (pc := 217) (a := 180) (d := 190) (x := f 3) H
    (by decide) rfl (by decide) rfl rfl rfl ?_
  rw [writes, ite_eq_left (by omega), List.foldr_cons, List.foldr_nil]
  have dest : ofInt 32 (((3120 + 16 * t.2.2.val : Nat) : Int) + 0) =
      1040 + (2080 + 4 * cursor 4 t.2.2.val 0) := by
    unfold cursor
    refine ofInt_add ?_ ?_ <;> omega
  refine Action.store (pc := 220) (tag := some 220) (vs := (loaded u p).map make)
    h rfl rfl (congrArg some dest) rfl (vector_elems H hj) Script.puts ?_
  refine Go.alu (pc := 221) (ns := [4*t.2.2.val+4096]) (w := 4*t.2.2.val+4096)
    h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  exact ⟨rfl, Lane.Count.restore (bound := 173) 19 rfl rfl live⟩

set_option maxHeartbeats 1000000 in
theorem go (hr : r < rows S.launches[t.1].ℓ)
    (cont : Walk n 344 m ((73,k)::Lane.work t state i phase r) tail) :
    Walk (n+512) 196 m ((73,k)::(71,r)::rowRegs t state i phase) (script t r tail) := by
  have h := H.ofText t
  obtain ⟨_, hc⟩ := H.call t.1
  have hu := H.tid t
  have hl := hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have hj : 0 < count t := by have := bounds H t; omega
  have hoff := byte_bound H hr hj
  have low := (elems H hr hj (by decide : 0 < 2)).1
  unfold atByte at low hoff
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  let x := 4 * t.2.2.val
  let R := r * vocab S.launches[t.1].ℓ
  let q := S.launches[t.1].ℓ.arg 0
  have hb : R < 2^32 := by omega
  have cmp : AluOp.apply (.setp .ge 32 false) [x,L] = 0 := by
    rw [a_geu]
    exact ind_zero (by omega)
  refine Go.alu (pc := 196) (ns := [x,L]) h rfl rfl rfl rfl rfl cmp ?_
  refine Go.alu (pc := 197) (ns := [r,vocab S.launches[t.1].ℓ]) (w := R)
    h rfl rfl rfl rfl rfl ((a_mul ..).trans (Nat.mod_eq_of_lt hb)) ?_
  refine Go.alu (pc := 198) (ns := [R]) (w := R) h rfl rfl rfl rfl rfl
    ((a_cvt _).trans (by omega)) ?_
  refine Go.alu (pc := 199) (ns := [R,4]) (w := 4*R) h rfl rfl rfl rfl rfl
    ((a_wide hb (by decide)).trans (Nat.mul_comm ..)) ?_
  refine Go.alu (pc := 200) (ns := [q,4*R]) (w := q+4*R) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.past (pc := 201) (w := 0) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 202) (ns := [(L-1-x) &&& 4096,0]) (w := test t)
    h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 203) (ns := [x]) (w := x) h rfl rfl rfl rfl rfl rfl ?_
  have go := pass H hr cont
  refine Go.bra (pc := 204) (w := test t) h rfl rfl rfl ?_ ?_
  · intro b
    have ne := mt (odd t).mpr b
    rw [show count t % 2 = 0 by omega] at go
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (go.mono (by omega))
  · intro b
    have ho := (odd t).mp b
    rw [ho] at go
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)
      ((single H hr ho go).mono (by omega))

end Lachesis.TopkMask.Stage
#print axioms Lachesis.TopkMask.Stage.go
