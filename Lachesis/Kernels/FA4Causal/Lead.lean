import Kernels.FA4Causal.Tile

/-! # What the elected lane alone does, and the three stages

`Go.lead` is an election and the jump of the lanes that lost; `Go.tell`, `Go.bring1`, `Go.commit1` the three things that a lane does alone in warps 12 and 14. Their lines are given by `rfl`; the registers that they fill are fresh (`hb`, by `rfl`) and forgotten.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m : Nat} {b : Regs} {F G : List Entry}

/-! ## Forgetting a register -/

theorem lookup_drop {b : Regs} {y u x v : Nat} (hy : b.lookup y = none) (h : b.lookup x = some v) : ((y, u) :: b).lookup x = some v := by
  rw [List.lookup_cons]
  split
  · rename_i e; rw [beq_iff_eq.1 e, hy] at h; cases h
  · exact h
theorem opd_drop {b : Regs} {y u v : Nat} {a : Src Nat} (hy : b.lookup y = none) (h : opd 0 b a = some v) : opd 0 ((y, u) :: b) a = some v := by
  cases a with
  | reg r => exact lookup_drop hy h
  | imm => exact h
  | shared => exact h
  | disp r w j =>
    cases hr : b.lookup r with
    | none => simp [opd, hr] at h
    | some x => simpa [opd, hr, lookup_drop hy hr] using h
theorem Go.drop {y u : Nat} (hy : b.lookup y = none) (h : Go k d q t n pc m b F) : Go k d q t n pc m ((y, u) :: b) F := fun s hs =>
  h s ⟨hs.pc, hs.mt, fun _ _ hx => hs.kn (lookup_drop hy hx), hs.rest⟩
/-- None of `xs` is known. -/
def fresh (b : Regs) (xs : List Nat) : Bool := xs.all fun y => (b.lookup y).isNone
theorem fresh_at {b : Regs} {xs : List Nat} (h : fresh b xs = true) {y : Nat} (hy : y ∈ xs) : b.lookup y = none := by simpa using List.all_eq_true.1 h y hy
theorem lookup_new {b : Regs} {y u x : Nat} (hx : x ≠ y) (h : b.lookup x = none) : ((y, u) :: b).lookup x = none := by
  rw [List.lookup_cons, show (x == y) = false by simpa using hx]; exact h

/-! ## The election -/

theorem Go.lead (h : Setup k d q) {tt j sn r p l x jt : Nat} (hp : Nat.blt (pc + 2) 5840 = true) (c0 : line pc = (none, .elect r p (.imm 4294967295))) (c1 : line (pc + 1) = (none, .alu (.not 1) l [.reg p]))
    (c2 : line (pc + 2) = (some (l, true), .bra jt)) (hd : [r, p, l].Nodup) (hb : fresh b [r, p, l] = true) (hx : x = k.leader t.1 (wp t) full % 32)
    (yes : ln t = x → Go k d q t n (pc + 3) (m + 1) b (G ++ F)) (no : Go k d q t n jt (m + 1) b F) :
    Go k d q t (n + 3) pc m b (⟨tt, j, sn, .elect pc⟩ :: (only (ln t = x) G ++ F)) := by
  have hp' : ∀ i ≤ 2, Nat.blt (pc + i) 5840 = true := fun i hi => by rw [Nat.blt_eq] at hp ⊢; omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hd
  have T := h.text t
  have fr := fresh_at hb (y := r) (by simp)
  have fp := lookup_new (u := x) (Ne.symm hd.1.1) (fresh_at hb (y := p) (by simp))
  have fl := lookup_new (u := ind (ln t = x)) (Ne.symm hd.2) (lookup_new (u := x) (Ne.symm hd.1.2) (fresh_at hb (y := l) (by simp)))
  have key : Go k d q t (n + 2) (pc + 1) (m + 1) ((p, ind (ln t = x)) :: (r, x) :: b) (only (ln t = x) G ++ F) := by
    refine Flow.Go.alu T (hp' 1 (by decide)) c1 (ns := [ind (ln t = x)]) (by simp [vals, opd]) rfl rfl ind_not ?_
    by_cases e : ln t = x
    · rw [show only (ln t = x) G = G from ite_eq_left e]
      exact Go.no h (hp' 2 (by decide)) c2 (by simp [e]) (.drop fl (.drop fp (.drop fr (yes e))))
    · rw [show only (ln t = x) G = [] from ite_eq_right e]
      exact Flow.Go.taken T (hp' 2 (by decide)) c2 (w := 1) (by simp [e, ind]) (by decide) (Go.drop fl (Go.drop fp (Go.drop fr no)))
  exact Go.elect h (hp' 0 (by decide)) c0 hd.1.1 hx key

/-- The leader tells a barrier how many bytes will come. -/
theorem Go.tell (h : Setup k d q) {tt j sn sn' r p l c y x o o' tx : Nat} {a : Src Reg} (hp : Nat.blt (pc + 4) 5840 = true) (c0 : line pc = (none, .elect r p (.imm 4294967295)))
    (c1 : line (pc + 1) = (none, .alu (.not 1) l [.reg p])) (c2 : line (pc + 2) = (some (l, true), .bra (pc + 5))) (c3 : line (pc + 3) = (none, .alu .mov c [.imm tx]))
    (c4 : line (pc + 4) = (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) y a (.imm 1) (.reg c))) (hd : [r, p, l].Nodup) (hb : fresh b [r, p, l] = true) (hb' : fresh b [c, y] = true) (hcy : y ≠ c)
    (hx : x = k.leader t.1 (wp t) full % 32) (ha : opd 0 b a = some (adr o)) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o) (ht : tx < 2 ^ 32)
    (cont : Go k d q t n (pc + 5) (m + 1) b F) :
    Go k d q t (n + 5) pc m b (⟨tt, j, sn, .elect pc⟩ :: (only (ln t = x) [⟨tt, j, sn', .arrive o' tx⟩] ++ F)) := by
  have hp' : ∀ i ≤ 4, Nat.blt (pc + i) 5840 = true := fun i hi => by rw [Nat.blt_eq] at hp ⊢; omega
  have fc := fresh_at hb' (y := c) (by simp)
  refine Go.lead h (n := n + 2) (hp' 2 (by decide)) c0 c1 c2 hd hb hx (fun _ => ?_) (cont.mono (by omega))
  refine Flow.Go.alu (h.text t) (hp' 3 (by decide)) c3 rfl rfl rfl (w := tx) rfl ?_
  refine Go.arrive h (hp' 4 (by decide)) c4 (.inl rfl) (opd_drop fc ha) rfl (by simp [opd]) ho e rfl ht fun _ => ?_
  exact Go.drop (lookup_new hcy (fresh_at hb' (y := y) (by simp))) (Go.drop fc cont)

/-- The leader commits: a barrier is told once all products before are done. -/
theorem Go.commit1 (h : Setup k d q) {tt j sn sn' r p l x o o' : Nat} {a : Src Reg} (hp : Nat.blt (pc + 3) 5840 = true) (c0 : line pc = (none, .elect r p (.imm 4294967295)))
    (c1 : line (pc + 1) = (none, .alu (.not 1) l [.reg p])) (c2 : line (pc + 2) = (some (l, true), .bra (pc + 4))) (c3 : line (pc + 3) = (none, .commit a none)) (hd : [r, p, l].Nodup) (hb : fresh b [r, p, l] = true)
    (hx : x = k.leader t.1 (wp t) full % 32) (ha : opd 0 b a = some (adr o)) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o)
    (cont : Go k d q t n (pc + 4) (m + 1) b F) :
    Go k d q t (n + 4) pc m b (⟨tt, j, sn, .elect pc⟩ :: (only (ln t = x) [⟨tt, j, sn', .commit o'⟩] ++ F)) := by
  have hp' : ∀ i ≤ 3, Nat.blt (pc + i) 5840 = true := fun i hi => by rw [Nat.blt_eq] at hp ⊢; omega
  refine Go.lead h (n := n + 1) (hp' 2 (by decide)) c0 c1 c2 hd hb hx (fun _ => ?_) (cont.mono (by omega))
  exact Go.commit h (hp' 3 (by decide)) c3 ha ho e cont

/-- The leader has a tile of an input copied (as at lines 430-440). -/
theorem Go.bring1 (h : Setup k d q) {tt j sn sn' r p l x z1 z2 z3 z4 z5 z6 mr rr hr br o o' o1 o1' col v1 hh bb : Nat} {row : Int} {y : Input} {a mb : Src Reg} (hp : Nat.blt (pc + 10) 5840 = true)
    (c0 : line pc = (none, .elect r p (.imm 4294967295))) (c1 : line (pc + 1) = (none, .alu (.not 1) l [.reg p])) (c2 : line (pc + 2) = (some (l, true), .bra (pc + 11)))
    (c3 : line (pc + 3) = (none, .alu (.sub 64) z1 [.reg mr, .imm 0])) (c4 : line (pc + 4) = (none, .alu (.setp .lt 64 false) z2 [.reg z1, .imm 16777216])) (c5 : line (pc + 5) = (none, .alu (.add 64) z3 [.reg z1, .imm 4398046511104]))
    (c6 : line (pc + 6) = (none, .alu .selp z4 [.reg z3, .imm 18446744073709551615, .reg z2])) (c7 : line (pc + 7) = (none, .alu .mov z5 [.imm 0])) (c8 : line (pc + 8) = (none, .alu .mov z6 [.imm col])) (c9 : line (pc + 9) = (none, .policy (.reg z5)))
    (c10 : line (pc + 10) = (none, .cpBulk (.sp .shared) (.sp .global) a (.reg z4) (.tile [[.reg z6, .reg rr, .reg hr, .reg br]]) (some mb) none false))
    (hd : [r, p, l].Nodup) (hb : fresh b [r, p, l] = true) (hd' : [z1, z2, z3, z4, z5, z6].Nodup) (hb' : fresh b [z1, z2, z3, z4, z5, z6] = true) (hx : x = k.leader t.1 (wp t) full % 32)
    (hM : b.lookup mr = some (2 ^ 18 * (y.no + 6))) (ha : opd 0 b a = some (adr o)) (hm : opd 0 b mb = some (adr o')) (hrr : b.lookup rr = some v1) (hhr : b.lookup hr = some hh) (hbr : b.lookup br = some bb) (hrow : toInt 32 v1 = row)
    (hcol : col = 0 ∨ col = 64) (hhb : hh < q.heads ∧ bb < q.batches) (ho : o + 16384 ≤ smBytes ∧ o % 1024 = 0) (ho' : o' + 8 ≤ smBytes ∧ o' % 8 = 0) (e : o1 = o) (e' : o1' = o')
    (cont : Go k d q t n (pc + 11) (m + 1) b F) :
    Go k d q t (n + 11) pc m b (⟨tt, j, sn, .elect pc⟩ :: (only (ln t = x) [⟨tt, j, sn', .load o1 o1' y col row hh bb⟩] ++ F)) := by
  have hp' : ∀ i ≤ 10, Nat.blt (pc + i) 5840 = true := fun i hi => by rw [Nat.blt_eq] at hp ⊢; omega
  have T := h.text t
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hd'
  have nb : ∀ {a b : Nat}, (¬a = b) ↔ (a == b) = false := fun {a b} => by simp
  have f1 := fresh_at hb' (y := z1) (by simp)
  have f2 := lookup_new (u := 2 ^ 18 * (y.no + 6)) (Ne.symm hd'.1.1) (fresh_at hb' (y := z2) (by simp))
  have f3 := lookup_new (u := 1) (Ne.symm hd'.2.1.1) (lookup_new (u := 2 ^ 18 * (y.no + 6)) (Ne.symm hd'.1.2.1) (fresh_at hb' (y := z3) (by simp)))
  have f4 := lookup_new (u := mapAt y.no) (Ne.symm hd'.2.2.1.1) (lookup_new (u := 1) (Ne.symm hd'.2.1.2.1) (lookup_new (u := 2 ^ 18 * (y.no + 6)) (Ne.symm hd'.1.2.2.1) (fresh_at hb' (y := z4) (by simp))))
  have f5 := lookup_new (u := mapAt y.no) (Ne.symm hd'.2.2.2.1.1) (lookup_new (u := mapAt y.no) (Ne.symm hd'.2.2.1.2.1) (lookup_new (u := 1) (Ne.symm hd'.2.1.2.2.1) (lookup_new (u := 2 ^ 18 * (y.no + 6)) (Ne.symm hd'.1.2.2.2.1) (fresh_at hb' (y := z5) (by simp)))))
  have f6 := lookup_new (u := 0) (Ne.symm hd'.2.2.2.2) (lookup_new (u := mapAt y.no) (Ne.symm hd'.2.2.2.1.2) (lookup_new (u := mapAt y.no) (Ne.symm hd'.2.2.1.2.2) (lookup_new (u := 1) (Ne.symm hd'.2.1.2.2.2) (lookup_new (u := 2 ^ 18 * (y.no + 6)) (Ne.symm hd'.1.2.2.2.2) (fresh_at hb' (y := z6) (by simp))))))
  simp only [nb] at hd'
  refine Go.lead h (n := n + 8) (hp' 2 (by decide)) c0 c1 c2 hd hb hx (fun _ => ?_) (cont.mono (by omega))
  refine Flow.Go.alu T (hp' 3 (by decide)) c3 (ns := [2 ^ 18 * (y.no + 6), 0]) (by simp only [vals, opd, hM]) rfl rfl (w := 2 ^ 18 * (y.no + 6)) (by cases y <;> rfl) ?_
  refine Flow.Go.alu T (hp' 4 (by decide)) c4 (ns := [2 ^ 18 * (y.no + 6), 16777216]) (by simp only [vals, opd, List.lookup_cons, hd', beq_self_eq_true]) rfl rfl (w := 1) (by cases y <;> rfl) ?_
  refine Flow.Go.alu T (hp' 5 (by decide)) c5 (ns := [2 ^ 18 * (y.no + 6), 4398046511104]) (by simp only [vals, opd, List.lookup_cons, hd', beq_self_eq_true]) rfl rfl (w := mapAt y.no) (by cases y <;> rfl) ?_
  refine Flow.Go.alu T (hp' 6 (by decide)) c6 (ns := [mapAt y.no, 18446744073709551615, 1]) (by simp only [vals, opd, List.lookup_cons, hd', beq_self_eq_true]) rfl rfl (w := mapAt y.no) (by cases y <;> rfl) ?_
  refine Flow.Go.alu T (hp' 7 (by decide)) c7 rfl rfl rfl (w := 0) rfl ?_
  refine Flow.Go.alu T (hp' 8 (by decide)) c8 rfl rfl rfl (w := col) rfl ?_
  refine Go.policy h (hp' 9 (by decide)) c9 (by simp only [opd, List.lookup_cons, hd', beq_self_eq_true]) ?_
  refine Go.load h (hp' 10 (by decide)) c10 (opd_drop f6 (opd_drop f5 (opd_drop f4 (opd_drop f3 (opd_drop f2 (opd_drop f1 ha)))))) (by simp only [opd, List.lookup_cons, hd', beq_self_eq_true])
    (opd_drop f6 (opd_drop f5 (opd_drop f4 (opd_drop f3 (opd_drop f2 (opd_drop f1 hm)))))) (by simp only [opd, List.lookup_cons, beq_self_eq_true])
    (opd_drop (a := .reg rr) f6 (opd_drop f5 (opd_drop f4 (opd_drop f3 (opd_drop f2 (opd_drop f1 hrr))))))
    (opd_drop (a := .reg hr) f6 (opd_drop f5 (opd_drop f4 (opd_drop f3 (opd_drop f2 (opd_drop f1 hhr))))))
    (opd_drop (a := .reg br) f6 (opd_drop f5 (opd_drop f4 (opd_drop f3 (opd_drop f2 (opd_drop f1 hbr)))))) hrow hcol hhb ho ho' e e' rfl rfl rfl ?_
  exact Go.drop f6 (Go.drop f5 (Go.drop f4 (Go.drop f3 (Go.drop f2 (Go.drop f1 cont)))))

/-- A phase's parity turned over. -/
theorem turn (i : Nat) : AluOp.apply (.xor 32) [i % 2, 1] = (i + 1) % 2 := by rw [a_flip (Nat.mod_lt _ (by decide)) (by decide)]; omega

/-! ## The stages

The `i`-th copy of keys or values goes into stage `i % 3`, for the `i / 3`-th time; a register holds the stage, another the parity `(i / 3 + 1) % 2` of `odd (i / 3)`.
-/

section
variable (i : Nat)
theorem st_shl : AluOp.apply (.shl 32) [i % 3, 3] = 8 * (i % 3) := by rw [a_shl (P := 8) (by decide)]; omega
theorem st_adr : AluOp.apply (.add 32) [adr 0, 8 * (i % 3)] = adr (8 * (i % 3)) := by rw [adr_add32 (by omega), Nat.zero_add]
theorem st_full : AluOp.apply (.add 32) [adr (8 * (i % 3)), 32] = adr (kFull (i % 3)) := by rw [adr_add32 (by omega), kFull, Nat.add_comm]
theorem st_used : AluOp.apply (.add 32) [adr (8 * (i % 3)), 56] = adr (kUsed (i % 3)) := by rw [adr_add32 (by omega), kUsed, Nat.add_comm]
theorem st_shl15 : AluOp.apply (.shl 32) [i % 3, 15] = 32768 * (i % 3) := by rw [a_shl (P := 32768) (by decide)]; omega
theorem st_adr15 : AluOp.apply (.add 32) [adr 0, 32768 * (i % 3)] = adr (32768 * (i % 3)) := by rw [adr_add32 (by omega), Nat.zero_add]
theorem st_kAt {b : Regs} {r : Nat} (hr : b.lookup r = some (adr (32768 * (i % 3)))) : opd 0 b (.disp r 32 134144) = some (adr (kAt (i % 3))) := opd_adr (n := 134144) hr (by rw [kAt, Nat.add_comm]) (by omega)
theorem st_kAt' {b : Regs} {r : Nat} (hr : b.lookup r = some (adr (32768 * (i % 3)))) : opd 0 b (.disp r 32 150528) = some (adr (kAt (i % 3) + 16384)) := opd_adr (n := 150528) hr (by rw [kAt]; omega) (by omega)
theorem st_ok : (kFull (i % 3) + 8 ≤ smBytes ∧ kFull (i % 3) % 8 = 0) ∧ (kUsed (i % 3) + 8 ≤ smBytes ∧ kUsed (i % 3) % 8 = 0) ∧ (kAt (i % 3) + 16384 ≤ smBytes ∧ kAt (i % 3) % 1024 = 0) ∧ (kAt (i % 3) + 16384 + 16384 ≤ smBytes ∧ (kAt (i % 3) + 16384) % 1024 = 0) := by
  have : smBytes = 232448 := rfl
  unfold kFull kUsed kAt; omega
/-- The next stage: five lines (as at 481-485). -/
theorem st_next1 : AluOp.apply (.add 32) [i % 3, 1] = i % 3 + 1 := by rw [a_add]; omega
theorem st_next2 : AluOp.apply (.setp .eq 32 false) [i % 3 + 1, 3] = ind (i % 3 = 2) := by rw [a_eq]; congr 1; exact propext (by omega)
theorem st_next3 : AluOp.apply .selp [0, i % 3 + 1, ind (i % 3 = 2)] = (i + 1) % 3 := by rw [a_sel_ind]; split <;> omega
theorem st_next4 : AluOp.apply .selp [1, 0, ind (i % 3 = 2)] = ind (i % 3 = 2) := by rw [a_sel_ind]; rfl
theorem st_next5 : AluOp.apply (.xor 32) [(i / 3 + 1) % 2, ind (i % 3 = 2)] = ((i + 1) / 3 + 1) % 2 := by
  by_cases e : i % 3 = 2
  · rw [ind_one e, a_flip (Nat.mod_lt _ (by decide)) (by decide)]; omega
  · rw [ind_zero e, a_xor_zero (by omega)]; omega
theorem st_odd : Phase.odd .parity ((i / 3 + 1) % 2) = odd (i / 3) := par_odd rfl
end
end Lachesis.FA4Causal
