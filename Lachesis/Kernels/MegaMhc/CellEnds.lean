import Kernels.MegaMhc.CellSafe

/-! # The allocation is before every use of a cell, and the free after

Barrier 0 of the block orders both: all come to it once before their loops, where warp 3 has allocated, and once after, before warp 3 frees. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- A place whose access holds numbers in Tensor Memory. -/
def Place.data : Place → Bool | .tcSt _ | .tcLd .. | .mma .. => true | _ => false
/-- The leg is of a role's loop. -/
def Tag.loops : Tag → Bool | .res .. | .fn .. | .mulP .. | .mulK .. | .mulE .. | .coef .. | .postP .. | .postK .. | .postE .. | .drain .. | .tok .. | .tokE .. | .pass .. => true | _ => false

set_option maxRecDepth 100000 in
private theorem lit_all : (Tag.all.all fun t => t.log.items.all fun it => !(it.place.any Place.data) || t.loops && t.log.items.any fun i => Nat.blt i.o it.o && i.is .after) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem meets_all : (Tag.all.all fun t => t.log.items.all fun it => !meetsAll it.pc || !t.opens && !t.loops && (!t.goes || Nat.beq it.o 0)) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem ends_all : (Tag.all.all fun t => match t with
    | .out3 => t.log.items.all fun it => !(it.place matches some .dealloc) || t.log.items.any fun i => Nat.blt i.o it.o && meetsAll i.pc
    | .postK .. => Nat.ble 735 t.log.len
    | .drain .. => Nat.ble 65 t.log.len
    | _ => true) = true := by decide +kernel

theorem Who.loops_at (u : Who) {j : Nat} {x : Tag × Spot} (h : u.sched j = some x) (hl : x.1.loops = true) : 7 ≤ j ∧ j < 7 + u.turns := by
  unfold Who.sched at h
  split at h
  · rename_i hj
    exfalso
    cases h
    have hg : u.goes.loops = false := by
      have := u.goes_go
      cases hc : u.goes <;> rw [hc] at this <;> first | rfl | cases this
    interval_cases j <;> first | (cases hl; done) | (rw [show (u.early 6, u.start).1 = u.goes from rfl, hg] at hl; cases hl)
  · split at h
    · omega
    · exfalso
      unfold Who.tail Who.gate Who.round at h
      (repeat' split at h) <;> first | (cases h; done) | (cases h; simp only at hl; (repeat' split at hl) <;> cases hl)
theorem Who.turn_loops (u : Who) (i : Nat) : (u.turn i).1.loops = true := by
  unfold Who.turn; dsimp only; repeat' split
  all_goals rfl

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X}

/-- The second time that a thread comes to the barrier is after its loop. -/
theorem gate_two {v : Threads S} {g k : Nat} {e : X.E} {z : Ev Loc} (h : X.H.ev e = .own v (v, g) k z) (hm : meetsAll (W.st v g).pc = true) (h1 : 0 < crossed (W.st v) g)
    {j : Nat} {x : Tag × Spot} (hx : W.tag v j = some x) (hj : j + (W.who v).skip < 7 + (W.who v).turns) : W.base v j + x.1.log.len ≤ g := by
  obtain ⟨g0, h2, h3, h4⟩ := crossed_at h1
  have hl := Guide.lt_of h
  obtain ⟨w, y, h5, -⟩ := W.came h3 (by omega)
  obtain ⟨e0, h6⟩ := X.back h (.inl h2) h5
  obtain rfl := W.gate_one h6 h3 h4
  obtain ⟨j', x', hx', it, hit, hg, K⟩ := W.of_event v h
  have h7 := List.all_eq_true.1 (List.all_eq_true.1 meets_all _ (Tag.mem_all _ (W.tag_ok v hx'))) it hit
  rw [← K.pc, hm] at h7
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq] at h7
  obtain ⟨⟨h7, h8⟩, h9⟩ := h7
  have hs' : (W.who v).sched (j' + (W.who v).skip) = some x' := hx'
  have key : j < j' := by
    by_contra hlt
    unfold Who.sched at hs'
    split at hs'
    · next h10 =>
      cases hs'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h10) with h11 | h11
      · rw [(W.who v).early_opens h11] at h7; cases h7
      · rw [h11] at h9
        have : it.o = 0 := h9.resolve_left (by rw [show ((W.who v).early 6) = (W.who v).goes from rfl, show (W.who v).goes.goes = true from (W.who v).goes_go]; decide)
        have e1 : j' = 6 - (W.who v).skip := by omega
        have : g = W.gate v := by rw [hg, this, e1]; rfl
        omega
    · rw [ite_eq_left (by omega)] at hs'
      cases hs'
      rw [Who.turn_loops] at h8; cases h8
  have := W.base_lt v hx key
  omega

/-- A thread in its loop has been through the barrier once. -/
theorem gate_first {v : Threads S} {j : Nat} (h7 : 7 ≤ j + (W.who v).skip) : W.gate v < W.base v j := by
  have h1 : W.tag v (6 - (W.who v).skip) = some ((W.who v).goes, (W.who v).start) := by have := W.skip_le v; unfold Guide.tag; rw [show 6 - (W.who v).skip + (W.who v).skip = 6 by omega]; rfl
  have hs := W.skip_le v
  have h2 := W.base_lt v h1 (j' := j) (by omega)
  have : 0 < (W.who v).goes.log.len := by
    have := (W.who v).goes_go
    have h3 : (Tag.all.all fun t => !t.goes || Nat.blt 0 t.log.len) = true := by decide +kernel
    have h4 := List.all_eq_true.1 h3 _ (Tag.mem_all _ (W.tag_ok v h1))
    rw [show (W.who v).goes.goes = true from this] at h4
    simpa using h4
  unfold gate; dsimp only at h2; omega

section
variable {e a : X.E} {u v : Threads S} {j ja : Nat} {x xa : Tag × Spot} {it ita : Item} {p pa : Place} {wr wa : Bool} {κ : Fin S.launches.length} {c r0 n : Nat}

/-- **The allocation or the free of a cell** is one event of a step of lane 0. -/
theorem Use.held (U : W.Use e u j x it p wr) (hu : u.1 = κ) (hp : p = .alloc ∨ p = .dealloc) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ c r0 n)) :
    u.2.2.val % 32 = 0 ∧ ∃ k b, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc b) ∧ (∃ w use y, b.op = .rmw .weak w use y ∧ ((∃ x y, p = .alloc ∧ w = .alloc x y) ∨ ∃ x y z, p = .dealloc ∧ w = .dealloc x y z)) ∧ (∀ l ∈ b.fp, ∃ q j, l = cl ⟨S, u.1⟩ u.2.1 q j) ∧
      ∀ {e' b'}, X.H.ev e' = .own u (u, W.base u j + it.o) k (.acc b') → (∃ c' r' n', X.H.In e' (cl ⟨S, κ⟩ c' r' n')) → e = e' := by
  obtain ⟨r, hr, R⟩ := U.record
  obtain ⟨al, ha, R⟩ : ∃ al : Bool, (if al then p = .alloc else p = .dealloc) ∧ Serves ⟨S, u.1⟩ u.2 al r := by rcases hp with rfl | rfl <;> [exact ⟨true, rfl, R⟩; exact ⟨false, rfl, R⟩]
  have cell : ∀ {e' : X.E} {k n' : Nat} {b' : Access Loc Empty .thread} {st : List (Ev Loc)} {c' r' j' : Nat}, X.H.ev e' = .own u (u, W.base u j + it.o) k (.acc b') → X.H.In e' (cl ⟨S, κ⟩ c' r' j') → st ∈ r.own → st[n']? = some (.acc b') → Cellular ⟨S, u.1⟩ st n' b' := by
    intro e' k n' b' st c' r' j' h hl hst hn
    refine ⟨hn, c', r', j', ?_⟩
    unfold Exec.In at hl
    rw [Exec.fp_own h] at hl
    have hl := (Launches.lone nofun : (sid S).Lone (cl ⟨S, κ⟩ c' r' j')).mem.1 hl
    subst hu; exact hl
  rcases U.step with ⟨k, z, h⟩ | ⟨i, b, z, h, h'⟩
  · obtain ⟨b, rfl⟩ : ∃ b, z = .acc b := by
      cases z with
      | acc b => exact ⟨b, rfl⟩
      | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
    obtain ⟨name, hinj, h2⟩ := X.named
    obtain ⟨i1, n1, h3, h5, h4⟩ := Prog.own_name h2 h
    cases h3
    obtain ⟨r1, hr1, h6⟩ := Option.bind_eq_some_iff.1 h4
    obtain rfl := Option.some.inj (hr.symm.trans hr1)
    obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 h6
    obtain ⟨g1, ⟨w, use, y, g2, g4⟩, g5, g3⟩ := R.2 st (List.mem_of_getElem? h7) _ _ (cell h hl (List.mem_of_getElem? h7) h8)
    refine ⟨g1, k, b, h, ⟨w, use, y, g2, by cases al <;> [exact .inr (g4.imp fun _ h => h.imp fun _ h => h.imp fun _ h => ⟨ha, h⟩); exact .inl (g4.imp fun _ h => h.imp fun _ h => ⟨ha, h⟩)]⟩, g5, fun {e' b'} h' ⟨_, _, _, hl'⟩ => ?_⟩
    obtain ⟨i2, n2, h3', h5', h4'⟩ := Prog.own_name h2 h'
    cases h3'
    obtain ⟨r1, hr1, h6'⟩ := Option.bind_eq_some_iff.1 h4'
    obtain rfl := Option.some.inj (hr.symm.trans hr1)
    obtain ⟨st', h7', h8'⟩ := Option.bind_eq_some_iff.1 h6'
    obtain rfl := Option.some.inj (h7.symm.trans h7')
    obtain rfl := g3 _ _ (cell h' hl' (List.mem_of_getElem? h7) h8')
    exact hinj (h5.trans h5'.symm)
  · obtain ⟨u', i', m, j', r', b0, z', name, h1, h2, h3, -⟩ := Run.unit_pos h
    rw [h'] at h3
    injection h3 with h3 h6
    subst h3; cases h6
    obtain rfl := Option.some.inj (hr.symm.trans h1)
    rw [R.1] at h2; simp at h2

/-- A use that holds numbers: its issue, and the fence before that. -/
theorem Use.held_data (U : W.Use e u j x it p wr) (hu : u.1 = κ) (hp : p.data = true) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ c r0 n)) :
    7 ≤ j + (W.who u).skip ∧ j + (W.who u).skip < 7 + (W.who u).turns ∧ ∀ {P : X.E → Prop}, X.Lasts P → ∀ {m : Nat}, m ≤ W.base u j → X.Flow P u m → P e := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 lit_all _ (Tag.mem_all _ (W.tag_ok u U.tag))) it U.item
  rw [U.place, Option.any_some, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  obtain ⟨h1, h2⟩ := h1
  obtain ⟨i, h3, h4⟩ := List.any_eq_true.1 h2
  rw [Bool.and_eq_true, Nat.blt_eq] at h4
  have h5 := (W.who u).loops_at U.tag h1
  refine ⟨h5.1, h5.2, fun {P} L {m} hm0 F => ?_⟩
  obtain ⟨o, ho, ht⟩ : ∃ o, p.issue (W.who u).base = some o ∧ o.tcgen05 = true := by cases p <;> first | (cases hp; done) | exact ⟨_, rfl, rfl⟩
  obtain ⟨i0, b, e1, e2, D⟩ := U.unit ho hm hl (np_cl X hu)
  have hb : b.op.obj = false := by
    cases p <;> first | (cases hp; done) | skip
    · rcases D with ⟨-, _, h⟩ | ⟨-, _, h⟩ | ⟨-, -, _, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl
    · obtain ⟨_, h⟩ := D; rw [h]; rfl
    · obtain ⟨_, h⟩ := D; rw [h]; rfl
  exact L (issued L U.tag (o := i.o) (List.any_eq_true.2 ⟨i, h3, by rw [h4.2, Bool.and_true]; exact Nat.beq_refl _⟩) F (by omega) e2 (by omega) (by simp [tcgen05, e2, ht])) (IssueEdge.base ⟨(obj_unit e1).trans hb, by simp [issueOf, e1]⟩)

theorem held_alloc {b : Access Loc Empty .thread} {k i : Nat} (h : X.H.ev a = .own v (v, i) k (.acc b)) (ho : ∃ w use y, b.op = .rmw .weak w use y ∧ ((∃ x y, p = .alloc ∧ w = .alloc x y) ∨ ∃ x y z, p = .dealloc ∧ w = .dealloc x y z)) : X.H.allocator a = true := by
  obtain ⟨fp, op⟩ := b
  obtain ⟨w, use, y, rfl, ⟨_, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩⟩ := ho <;> simp [Exec.allocator, Exec.tcgen05, Exec.acc?, h]

/-- **The allocation is before every use.** -/
theorem granted_before (Ua : W.Use a v ja xa ita .alloc wa) (hta : xa.1.isFirst = true) (ma : X.H.IsMemOp a) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) (U : W.Use e u j x it p wr) (hp : p.data = true) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ c r0 n))
    (hv0 : v.1 = κ) (h1 : v.1 = u.1) (h2 : v.2.1.val = u.2.1.val) : X.H.BaseCause a e := by
  obtain ⟨h7, -, G⟩ := U.held_data (h1.symm.trans hv0) hp hm hl
  obtain ⟨-, k, b, ha, ho, -⟩ := Ua.held hv0 (.inl rfl) ma la
  have hA := held_alloc ha ho
  have hg := W.gate_first h7
  obtain ⟨k0, z0, i0, he⟩ : ∃ k0 z0 i0, X.H.ev i0 = .own u (u, W.base u j + it.o) k0 z0 := by
    rcases U.step with ⟨k, z, h⟩ | ⟨i, _, z, -, h⟩
    exacts [⟨_, _, _, h⟩, ⟨_, _, _, h⟩]
  obtain ⟨r, -, hr, -⟩ := Run.own_pos he
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨g, -, g2, g3, q, y, hq, hv⟩ := W.toGuide.opened he (n := 0) (Nat.zero_lt_of_lt (crossed_lt (W.gate_meets (by omega) ((Run.here he).mono (by omega))) (show W.gate u < W.base u j + it.o by omega)))
  obtain ⟨g', a', w, h3, h4, h5, hs, -⟩ := hv v h1 h2
  obtain rfl := W.gate_one hq g2 g3
  obtain rfl := W.gate_one h5 h3 h4
  have hj := (W.who v).first_one Ua.tag hta
  have hlt : W.base v ja + ita.o < W.gate v := by
    have := W.skip_le v
    have h8 := W.base_lt v Ua.tag (j' := 6 - (W.who v).skip) (by omega)
    have := Tag.item_lt (W.tag_ok v Ua.tag) Ua.item
    unfold gate; omega
  refine G (P := fun s => X.H.BaseCause a s) (fun _ _ h p => h.path p) (m := W.gate u + 1) (by omega) (Run.Flow.of (fun _ _ h p => h.path p) ?_ hq (.inl (by simp [Exec.tcgen05, hq, Guide.stays])) (Nat.lt_succ_self _))
  exact (BaseCause.of_allocator (Guide.po_of ha h5 (.inl hlt)) hA).path (hs.base (not_restrictedFence_acc h5) (not_restrictedFence_acc hq))

theorem splits_eq {u v : Threads S} (h1 : u.1 = v.1) (h2 : u.2.1.val = v.2.1.val) : (W.who u).splits = (W.who v).splits := by
  unfold Who.splits Who.tiles Who.rows
  rw [W.isPrm, W.isPrm, W.isB, W.isB, h2, h1]

/-- **A use that holds numbers is done with in a loop** of a thread of the block. -/
theorem Use.done (B : W.Begun) (U : W.Use e u j x it p wr) (hu : u.1 = κ) (hp : p.data = true) (D : CellUse (W.who u) x.1 p wr r0 n) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ u.2.1 r0 n)) :
    ∃ (v : Threads S) (j' : Nat) (x' : Tag × Spot) (m : Nat), v.1 = u.1 ∧ v.2.1.val = u.2.1.val ∧ W.tag v j' = some x' ∧ j' + (W.who v).skip < 7 + (W.who v).turns ∧ m ≤ W.base v j' + x'.1.log.len ∧ X.Flow (X.Since (X.H.CompletedBy e)) v m := by
  obtain ⟨-, h8, -⟩ := U.held_data hu hp hm hl
  have hE := List.all_eq_true.1 ends_all _ (Tag.mem_all _ (W.tag_ok u U.tag))
  subst hu
  have mul : ∀ {q k n0 o xo : Nat} {acc : Bool}, x.1 = .mulK true q k → p = .mma q n0 o xo acc → ∃ (v : Threads S) (j' : Nat) (x' : Tag × Spot) (m : Nat), v.1 = u.1 ∧ v.2.1.val = u.2.1.val ∧ W.tag v j' = some x' ∧ j' + (W.who v).skip < 7 + (W.who v).turns ∧ m ≤ W.base v j' + x'.1.log.len ∧ X.Flow (X.Since (X.H.CompletedBy e)) v m := by
    intro q k n0 o xo acc ht hp'
    subst hp'
    obtain ⟨i0, b, e1, e2, D'⟩ := U.unit rfl hm hl (np_cl X rfl)
    have hb : b.op.obj = false := by rcases D' with ⟨-, _, h⟩ | ⟨-, _, h⟩ | ⟨-, -, _, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl
    obtain ⟨-, -, s, r, hj, hs, -, -, -, rfl, -, R⟩ := U.mul_ranks B ht rfl e1 e2 hb
    let v : Threads S := ⟨u.1, u.2.1, ⟨384, by rw [(X.setup u.1).nthreads]; decide⟩⟩
    have hw : (W.who v).w = 12 := (W.isW v).trans (by decide : 384 / 32 = 12)
    have ht' : (W.who v).turns = (W.who u).splits := by unfold Who.turns; rw [hw, splits_eq (u := v) (v := u) rfl rfl]; rfl
    have hsk := W.skip_le v
    have hj' : 7 + s - (W.who v).skip + (W.who v).skip = 7 + s := by omega
    have hx' : W.tag v (7 + s - (W.who v).skip) = some ((W.who v).turn s) := by change (W.who v).sched _ = _; rw [hj', Who.sched_turn (by omega)]
    obtain ⟨-, g2, -, g4⟩ := W.epoch hx' hj' (by omega) (by omega) (ep_drain (by omega)).1
    refine ⟨v, _, _, _, rfl, rfl, hx', by omega, Nat.add_le_add_left g2 _, ?_⟩
    have G := R.gives
    unfold Stage at G
    simp only [dC, List.length_cons, List.length_nil, Nat.zero_add] at G
    rw [show (2 * (s / 2) + 1) % 2 = 1 by omega] at G
    refine G v rfl rfl _ ?_
    simp only [Bool.cond_true] at g4
    rw [show s % 24 % 2 = s % 2 by omega] at g4
    refine lt_of_lt_of_eq ?_ g4.symm
    omega
  cases D with
  | alloc _ h => subst h; cases hp
  | free _ h => subst h; cases hp
  | store ht hc hp' =>
    obtain ⟨-, -, -, -, -, s, r, -, hr4, -, -, F, -⟩ := U.store_rank B hm ht hp' hl
    refine ⟨u, j, x, _, rfl, rfl, U.tag, h8, ?_, F⟩
    rw [ht] at hE ⊢
    have hE : 735 ≤ _ := Nat.le_of_ble_eq_true hE
    refine Nat.add_le_add_left (le_trans ?_ hE) _
    unfold aOut; split <;> interval_cases r <;> decide
  | mulA ht hk hp' => exact mul ht hp'
  | mulD ht hp' => exact mul ht hp'
  | load ht hp' =>
    obtain ⟨-, -, -, -, -, s, -, -, ⟨v, x', M, g1, g2, g3, F⟩, -⟩ := U.load_rank B hm ht hp' hl
    refine ⟨v, j, x', _, M.launch.symm, M.cta.symm, g1, by omega, Nat.add_le_add_left ?_ _, F⟩
    have hE' := List.all_eq_true.1 ends_all _ (Tag.mem_all _ (W.tag_ok v g1))
    have hx : ∃ a b c d e, x'.1 = .drain a b c d e := by
      have hw := U.who; unfold Who.At at hw; rw [ht] at hw
      have w1 := hw.1; have w2 := hw.2.1
      have w3 := (W.who_mate M).w
      have g1 : (W.who v).sched (j + (W.who v).skip) = some x' := g1
      rw [g2, Who.sched_turn g3] at g1
      cases g1
      unfold Who.turn
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨_, _, _, _, _, rfl⟩
    obtain ⟨_, _, _, _, _, hx⟩ := hx
    rw [hx] at hE' ⊢
    exact Nat.le_of_ble_eq_true hE'

/-- **The free is after every use.** -/
theorem freed_after (B : W.Begun) (Ua : W.Use a v ja xa ita .dealloc wa) (hta : xa.1 = .out3) (ma : X.H.IsMemOp a) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) (U : W.Use e u j x it p wr) (D : CellUse (W.who u) x.1 p wr r0 n) (hp : p.data = true) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ u.2.1 r0 n))
    (hv0 : v.1 = κ) (h1 : u.1 = v.1) (h2 : u.2.1.val = v.2.1.val) : X.H.BaseCause e a := by
  obtain ⟨v', j', x', m, k1, k2, hx', hj', hm', F⟩ := U.done B (h1.trans hv0) hp D hm hl
  obtain ⟨-, k, b, ha, ho, -⟩ := Ua.held hv0 (.inr rfl) ma la
  have hA := held_alloc ha ho
  obtain ⟨r, -, hr, -⟩ := Run.own_pos ha
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  have h7 : 7 ≤ ja + (W.who v).skip := by
    by_contra h
    have h3 : (W.who v).sched (ja + (W.who v).skip) = some xa := Ua.tag
    unfold Who.sched at h3
    rw [ite_eq_left (by omega)] at h3
    cases h3
    rcases Nat.lt_or_eq_of_le (show ja + (W.who v).skip ≤ 6 by omega) with h4 | h4
    · have := (W.who v).early_opens h4; dsimp only at hta; rw [hta] at this; cases this
    · rw [h4] at hta
      have := (W.who v).goes_go
      rw [show (W.who v).goes = .out3 from hta] at this; cases this
  have hE := List.all_eq_true.1 ends_all _ (Tag.mem_all _ (W.tag_ok v Ua.tag))
  rw [hta] at hE
  have hit := Ua.item; rw [hta] at hit
  have hE := List.all_eq_true.1 hE ita hit
  rw [Ua.place] at hE
  obtain ⟨i, hi, h3⟩ := List.any_eq_true.1 (by simpa using hE : (Tag.out3.log.items.any fun i => Nat.blt i.o ita.o && meetsAll i.pc) = true)
  rw [Bool.and_eq_true, Nat.blt_eq] at h3
  have K := (W.leg v Ua.tag (m := ita.o) (by omega) (W.paid v _ hlen.le (Run.here ha))).item i (by rw [hta]; exact hi) (by omega) (by omega)
  have hM : meetsAll (W.st v (W.base v ja + i.o)).pc = true := (congrArg meetsAll K.pc).trans h3.2
  have hg := W.gate_first h7
  have c1 := crossed_lt (W.gate_meets (by omega) ((Run.here ha).mono (by omega))) (show W.gate v < W.base v ja + i.o by omega)
  have c2 := crossed_lt hM (show W.base v ja + i.o < W.base v ja + ita.o by omega)
  obtain ⟨g, h4, -, -, q, y, hq, hv⟩ := W.toGuide.opened ha (n := 1) (by omega)
  obtain ⟨g', a', w, h5, h6, h7, hs, -⟩ := hv v' (k1.trans h1) (k2.trans h2)
  have h8 := W.gate_two h7 h5 (by omega) hx' hj'
  have ent : X.H.tcgen05 a' = false := by simp [Exec.tcgen05, h7, Guide.comes]
  obtain ⟨f, hf, hP⟩ := Run.since_lasts _ (F h7 (by omega) (.inl ent)) (hs.base (not_restrictedFence_acc h7) (not_restrictedFence_acc hq))
  have hb : X.H.BaseCause e q := hP.elim (fun h => h ▸ hf.reach) hf.reach.path
  exact hb.to_allocator (Guide.po_of hq ha (.inl h4)) (by simp [Exec.allocator, Exec.tcgen05, hq, Guide.stays]) hA

/-- What a use of a cell is for. -/
theorem _root_.Lachesis.MegaMhc.CellUse.kinds {w : Who} (D : CellUse w x.1 p wr r0 n) : (p = .alloc ∧ x.1.isFirst = true ∧ ∃ el, x.1 = .first 3 el) ∨ (p = .dealloc ∧ x.1 = .out3) ∨ p.data = true := by
  cases D with
  | alloc ht hp => exact .inl ⟨hp, by rw [ht]; rfl, _, ht⟩
  | free ht hp => exact .inr (.inl ⟨hp, ht⟩)
  | store _ _ hp | mulA _ _ hp | mulD _ hp | load _ hp => subst hp; exact .inr (.inr rfl)

/-- What base causality needs of an access to give causality at a cell. -/
def Bare (X : Run S) (e : X.E) : Prop := (∀ q, X.H.operand? e ≠ some (.map q)) ∧ X.H.proxy e ≠ .texture ∧ X.H.address e = some 0
theorem Bare.cause {a b : X.E} (ha : Bare X a) (hb : Bare X b) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) (lb : X.H.In b (cl ⟨S, κ⟩ c r0 n)) (hne : a ≠ b) (h : X.H.BaseCause a b) : X.H.Cause a b :=
  haveI : (sid S).Lone (cl ⟨S, κ⟩ c r0 n) := Launches.lone nofun
  BaseCause.on_cell h la lb (cell_space X κ c r0 n) hne ha.1 hb.1 ha.2.1 hb.2.1 (ha.2.2.trans hb.2.2.symm)

/-- Every use of a cell is so. -/
theorem Use.bared (B : W.Begun) {e : X.E} {t : Thread ⟨S, κ⟩} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ c r0 n)) (hc : t.1.val = c) (U : W.Use e ⟨κ, t⟩ j x it p wr) (D : CellUse (W.who ⟨κ, t⟩) x.1 p wr r0 n)
    (hits : ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ p.Hits ⟨S, κ⟩ (W.val ⟨κ, t⟩ j) t.1.val (t.2.val / 32) (t.2.val % 32) x.2.d (W.who ⟨κ, t⟩).base wr l') : Bare X e := by
  have plain : ∀ {l' : Loc}, Plain ⟨S, κ⟩ l' → ∀ i o, l'.2 ≠ .heap i o := by intro _ h; obtain ⟨l0, rfl, h, -⟩ := h.apart; exact h
  subst hc
  have own : p = .alloc ∨ p = .dealloc → Bare X e := fun hp => by
    obtain ⟨-, k, ⟨fp, op⟩, h, ⟨w, use, y, ho, -⟩, -⟩ := U.held rfl hp hm hl
    dsimp only at ho; subst ho
    refine ⟨fun q => by simp [operand?, acc?, h, Op.operand?], by simp only [Exec.proxy, h]; (repeat' split) <;> simp, address_zero hi ⟨_, hl⟩ fun l hl => ?_⟩
    obtain ⟨l', rfl, H⟩ := hits l hl
    refine ⟨_, rfl, ?_⟩
    rcases hp with rfl | rfl
    · rcases H with h | ⟨-, ⟨_, -, rfl⟩ | ⟨_, -, _, _, -, -, rfl⟩⟩
      exacts [plain h, nofun, nofun]
    · rcases H with h | ⟨-, -, _, -, _, -, rfl⟩
      exacts [plain h, nofun]
  by_cases ha : p = .alloc
  · exact own (.inl ha)
  by_cases hd : p = .dealloc
  · exact own (.inr hd)
  obtain ⟨-, _, _, _, _, _, _, C⟩ := celled B hm hi U D hl hits ha hd
  exact ⟨C.plain.1, C.plain.2.1, C.addr⟩

/-- **Nothing races at a cell of Tensor Memory.** -/
theorem cells_safe (B : W.Begun) (κ : Fin S.launches.length) (c r0 n : Nat) : ¬X.H.RaceAt (cl ⟨S, κ⟩ c r0 n) := by
  rintro ⟨a, b, wa, mb, ia, ib, la, lb, su, at_, h1, h2, -⟩
  have hne := Exec.ne_of_conflict wa ia su at_
  obtain ⟨t, j, x, it, p, wr, hc, U, D, hits⟩ := W.cells_all ia (.inr wa) la
  obtain ⟨t', j', x', it', p', wr', hc', U', D', hits'⟩ := W.cells_all ib mb lb
  have ba := U.bared B ia (.inr wa) la hc D hits
  have bb := U'.bared B ib mb lb hc' D' hits'
  have ab := ba.cause bb la lb hne
  have ba' := bb.cause ba lb la hne.symm
  have one : (p = .alloc ∨ p = .dealloc) → (p' = .alloc ∨ p' = .dealloc) → False := fun hp hp' => by
    obtain ⟨l1, k, b0, e1, o1, -, u1⟩ := U.held rfl hp (.inr wa) la
    obtain ⟨l2, k', b0', e2, o2, -⟩ := U'.held rfl hp' mb lb
    have w3 : ∀ {t : Thread ⟨S, κ⟩} {e : X.E} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool}, W.Use e ⟨κ, t⟩ j x it p wr → CellUse (W.who ⟨κ, t⟩) x.1 p wr r0 n → (p = .alloc ∨ p = .dealloc) → t.2.val / 32 = 3 := fun {t e j x it p wr} U D hp => by
      rw [← W.isW ⟨κ, t⟩]
      have hw := U.who; unfold Who.At at hw
      rcases D.kinds with ⟨-, -, _, h⟩ | ⟨-, h⟩ | h
      · rw [h] at hw; have := hw.2.1; omega
      · rw [h] at hw; exact hw.1
      · rcases hp with rfl | rfl <;> cases h
    have g1 := w3 U D hp; have g2 := w3 U' D' hp'
    obtain rfl : t = t' := Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext (by dsimp only at l1 l2; omega))
    have A := held_alloc e1 o1; have A' := held_alloc e2 o2
    rcases Nat.lt_trichotomy (W.base ⟨κ, t⟩ j + it.o) (W.base ⟨κ, t⟩ j' + it'.o) with h | h | h
    · exact h1 (ab (BaseCause.of_allocator (Guide.po_of e1 e2 (.inl h)) A))
    · rcases Nat.lt_trichotomy k k' with g | rfl | g
      · exact h1 (ab (BaseCause.of_allocator (Guide.po_of e1 e2 (.inr ⟨h, g⟩)) A))
      · exact hne (u1 (h ▸ e2) ⟨_, _, _, lb⟩)
      · exact h2 (ba' (BaseCause.of_allocator (Guide.po_of e2 e1 (.inr ⟨h.symm, g⟩)) A'))
    · exact h2 (ba' (BaseCause.of_allocator (Guide.po_of e2 e1 (.inl h)) A'))
  have cc := hc.trans hc'.symm
  rcases D.kinds with ⟨hp, hf, -⟩ | ⟨hp, hf⟩ | hp <;> rcases D'.kinds with ⟨hp', hf', -⟩ | ⟨hp', hf'⟩ | hp'
  · exact one (.inl hp) (.inl hp')
  · exact one (.inl hp) (.inr hp')
  · subst hp; exact h1 (ab (granted_before U hf (.inr wa) la U' hp' mb lb rfl rfl cc))
  · exact one (.inr hp) (.inl hp')
  · exact one (.inr hp) (.inr hp')
  · subst hp; exact h2 (ba' (freed_after B U hf (.inr wa) la U' D' hp' mb (by rw [hc']; exact lb) rfl rfl cc.symm))
  · subst hp'; exact h2 (ba' (granted_before U' hf' mb lb U hp (.inr wa) la rfl rfl cc.symm))
  · subst hp'; exact h1 (ab (freed_after B U' hf' mb lb U D hp (.inr wa) (by rw [hc]; exact la) rfl rfl cc))
  · obtain ⟨-, r, i0, b0, pos, o, c0, A⟩ := celled B (.inr wa) ia U D (hc ▸ la) hits (by rintro rfl; cases hp) (by rintro rfl; cases hp)
    obtain ⟨-, r', i0', b0', pos', o', c0', A'⟩ := celled B mb ib U' D' (hc' ▸ lb) hits' (by rintro rfl; cases hp') (by rintro rfl; cases hp')
    rw [← W.bases κ t t' (Fin.ext cc)] at A'
    exact (A.apart A' la lb rfl cc hne wa su).elim h1 h2
end
end Ways
end Lachesis.MegaMhc
