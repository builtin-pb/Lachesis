import Kernels.MegaMhc.Words
import Proofs.Kit.Cut

/-! # The words of a block as rings

`ringP W` is the plan of every mbarrier word of every block of every launch: a thread's arrival at a word is for the phase of its number there. -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

/-! ## Seats -/
set_option maxRecDepth 100000 in
private theorem seats_all : (words.all fun x => Nat.blt 0 (count x) && Nat.blt (parts x).sum (2 ^ 20) && (parts x).all (Nat.blt 0) && (List.range 24).all fun w => [true, false].all fun el => !holds x w el ||
    (Nat.blt w 16 && (bif Nat.ble 227456 x && Nat.blt x 227488 then Nat.beq (count x) 128 else el && Nat.blt (seat x w 0) (count x)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem seats_inj : (words.all fun x => (Nat.ble 227456 x && Nat.blt x 227488) || (List.range 16).all fun w => (List.range 16).all fun w' => !(holds x w true && holds x w' true && Nat.beq (seat x w 0) (seat x w' 0)) || Nat.beq w w') = true := by decide +kernel
theorem seat_a {x w l : Nat} (h : (Nat.ble 227456 x && Nat.blt x 227488) = true) : seat x w l = 32 * (w % 4) + l := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  unfold seat; simp only [Bool.cond_eq_ite, Nat.blt_eq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
theorem seat_b {x w l : Nat} (h : (Nat.ble 227456 x && Nat.blt x 227488) = false) : seat x w l = seat x w 0 := by
  have h : ¬(227456 ≤ x ∧ x < 227488) := fun g => by
    have : (Nat.ble 227456 x && Nat.blt x 227488) = true := by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact g
    rw [h] at this; cases this
  unfold seat; simp only [Bool.cond_eq_ite, Nat.blt_eq]
  repeat' split
  all_goals first | rfl | omega
theorem holds_a {x w : Nat} {el : Bool} (h : (Nat.ble 227456 x && Nat.blt x 227488) = true) (hh : holds x w el = true) : w / 4 = 1 + (x - 227456) / 8 % 2 := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  unfold holds at hh; simp only [Bool.cond_eq_ite, Nat.blt_eq] at hh
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at hh
  exact Nat.eq_of_beq_eq_true hh
theorem seat_kind {x w : Nat} {el : Bool} (hx : x ∈ words) (hw : w < 24) (h : holds x w el = true) : 0 < count x ∧ w < 16 ∧ ((Nat.ble 227456 x && Nat.blt x 227488) = true ∧ count x = 128 ∨ (Nat.ble 227456 x && Nat.blt x 227488) = false ∧ el = true ∧ seat x w 0 < count x) := by
  have h1 := List.all_eq_true.1 seats_all x hx
  simp only [Bool.and_eq_true, Nat.blt_eq] at h1
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1.2 w (List.mem_range.2 hw)) el (by cases el <;> decide)
  rw [h] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq] at h2
  refine ⟨h1.1.1.1, h2.1, ?_⟩
  have h3 := h2.2
  cases hb : (Nat.ble 227456 x && Nat.blt x 227488)
  · rw [hb] at h3; simp only [Bool.cond_false, Bool.and_eq_true, Nat.blt_eq] at h3; exact .inr ⟨rfl, h3⟩
  · rw [hb] at h3; exact .inl ⟨rfl, Nat.eq_of_beq_eq_true h3⟩
theorem seat_lt {x w l : Nat} {el : Bool} (hx : x ∈ words) (hw : w < 24) (hl : l < 32) (h : holds x w el = true) : seat x w l < count x := by
  obtain ⟨-, -, ⟨h1, h2⟩ | ⟨h1, -, h2⟩⟩ := seat_kind hx hw h
  · rw [seat_a h1, h2]; omega
  · rw [seat_b h1]; exact h2
theorem seat_inj {x w l w' l' : Nat} {el el' : Bool} (hx : x ∈ words) (hw : w < 24) (hw' : w' < 24) (hl : l < 32) (hl' : l' < 32) (h : holds x w el = true) (h' : holds x w' el' = true) (he : seat x w l = seat x w' l') :
    w = w' ∧ (l = l' ∨ el = true ∧ el' = true) := by
  obtain ⟨-, h16, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩⟩ := seat_kind hx hw h
  · rw [seat_a h1, seat_a h1] at he
    have a1 := holds_a h1 h; have a2 := holds_a h1 h'
    omega
  · obtain ⟨-, h16', ⟨h1', _⟩ | ⟨-, h2', h3'⟩⟩ := seat_kind hx hw' h'
    · rw [h1] at h1'; cases h1'
    · subst h2 h2'
      refine ⟨?_, .inr ⟨rfl, rfl⟩⟩
      have := List.all_eq_true.1 seats_inj x hx
      rw [h1, Bool.false_or] at this
      have := List.all_eq_true.1 (List.all_eq_true.1 this w (List.mem_range.2 h16)) w' (List.mem_range.2 h16')
      rw [h, h', ← seat_b h1 (l := l), ← seat_b h1 (l := l'), he, Nat.beq_refl] at this
      exact Nat.eq_of_beq_eq_true (by simpa using this)
theorem parts_fine {x : Nat} (hx : x ∈ words) : 0 < count x ∧ (∀ p ∈ parts x, 0 < p) ∧ (parts x).sum < 2 ^ 20 := by
  have h1 := List.all_eq_true.1 seats_all x hx
  simp only [Bool.and_eq_true, Nat.blt_eq] at h1
  exact ⟨h1.1.1.1, fun p hp => by simpa [Nat.blt_eq] using List.all_eq_true.1 h1.1.2 p hp, h1.1.1.2⟩

theorem single : ∀ x ∈ words, count x = 1 ∨ parts x = [] := by decide +kernel

theorem upd_low {c p : Nat} {ps : List Nat} (h0 : p ≠ 0) (h : p < c) : (Mode.ring c ps).upd p = .mb 1 0 := (ite_eq_right h0).trans (ite_eq_left h)
theorem upd_copy {c i : Nat} {ps : List Nat} (h : 0 < c) : (Mode.ring c ps).upd (c + i) = .mb 0 (-(ps.getD i 0 : Nat)) := by
  refine (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ?_)
  rw [Nat.add_sub_cancel_left]

/-- A word of a block of a launch, by its address in the shared window. -/
structure Wd (S : Launches) where
  κ : Fin S.launches.length
  c : Nat
  x : Nat

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) (u : Threads S)

/-- The seat of what a mark's step does at its word. -/
noncomputable def seatOf (i : Nat) (m : Mark) : Nat := match m.k with | .cp _ => count m.a + (W.cnt u m.a i).c | _ => seat m.a (W.who u).w (W.who u).l

/-- **The plan of the words**: what thread arrives for which phase in which seat, and what wait is for how many. -/
noncomputable def ringP : Plan (Wd S) X.E where
  mode w := .ring (count w.x) (parts w.x)
  arr w n p a := ∃ u i m, u.1 = w.κ ∧ u.2.1.val = w.c ∧ m.a = w.x ∧ W.Marks u i m ∧ m.k.brings = true ∧ n = W.arrs u w.x i ∧ p = W.seatOf u i m ∧ Does X u i m a
  wait w n q := ∃ u i m b, u.1 = w.κ ∧ u.2.1.val = w.c ∧ m.a = w.x ∧ W.Marks u i m ∧ m.k = .hop b ∧ n = W.hops u w.x (i + 1) ∧ Does X u i m q

theorem marks_word {i : Nat} {m : Mark} (h : W.Marks u i m) : m.a ∈ words := by
  obtain ⟨j, x, h1, h2, -⟩ := h; exact (Tag.mark_in (W.tag_ok u h1) h2).2

theorem seat_thread {u u' : Threads S} (hκ : u.1 = u'.1) (hc : u.2.1.val = u'.2.1.val) {x : Nat} (hx : x ∈ words) (h : holds x (W.who u).w (W.who u).el = true) (h' : holds x (W.who u').w (W.who u').el = true) (he : seat x (W.who u).w (W.who u).l = seat x (W.who u').w (W.who u').l) : u = u' := by
  obtain ⟨hw, hl⟩ := seat_inj hx (W.fits u).w (W.fits u').w (W.fits u).l (W.fits u').l h h' he
  obtain ⟨κ, b, t⟩ := u; obtain ⟨κ', b', t'⟩ := u'
  cases hκ
  obtain rfl := Fin.ext hc
  have e1 := W.isEl ⟨κ, b, t⟩; have e2 := W.isEl ⟨κ, b, t'⟩
  rw [W.isW, W.isW] at hw
  have hl : t.val % 32 = t'.val % 32 := by
    rcases hl with hl | ⟨h1, h2⟩
    · rw [W.isL, W.isL] at hl; exact hl
    · rw [h1] at e1; rw [h2] at e2
      have e1 := of_decide_eq_true e1.symm; have e2 := of_decide_eq_true e2.symm
      simp only at hw e1 e2
      rw [← hw] at e2; omega
  simp only at hw
  obtain rfl : t = t' := Fin.ext (by omega)
  rfl

/-- What a thread that brings a word on has waited for. -/
theorem rest {i : Nat} {m : Mark} (h : W.Marks u i m) (hm : m.k.brings = true) {y d : Nat} (hr : (m.a, y, d) ∈ rests (W.who u).w (W.who u).el) : W.arrs u m.a i + d ≤ W.hops u y i := by
  have := (W.arrives u h hm).2 y d hr
  unfold Fine at this
  rw [Bool.and_eq_true, Nat.ble_eq] at this; exact this.1
/-- Its form, and a copy's place. -/
theorem form {i : Nat} {m : Mark} (h : W.Marks u i m) (hm : m.k.brings = true) : (match m.k with | .arr n tx => n = 1 ∧ tx = (parts m.a).sum | .com => parts m.a = [] | .cp b => (parts m.a)[(W.cnt u m.a i).c]? = some b | _ => True) := by
  obtain ⟨h1, h2⟩ := W.arrives u h hm
  have := h2 (prior m.a) (late m.a) (List.mem_append_left _ (List.mem_map.2 ⟨m.a, List.mem_filter.2 ⟨W.marks_word u h, h1⟩, rfl⟩))
  unfold Fine at this
  rw [Bool.and_eq_true] at this
  have := this.2
  cases hk : m.k <;> rw [hk] at this <;> simp only at this ⊢
  · rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at this; exact this
  · exact List.isEmpty_iff.1 this
  · exact eq_of_beq this

theorem po_does {i i' : Nat} {m m' : Mark} {q a : X.E} {b : Bool} (hq : Does X u i m q) (hk : m.k = .hop b) (ha : Does X u i' m' a) (hm : m'.k.brings = true) (hi : i < i') : X.H.Before q a := by
  obtain ⟨o, x, k⟩ := m; cases hk
  obtain ⟨v, hq⟩ := hq
  have hb : X.H.blocks q = true := by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  obtain ⟨o', x', k'⟩ := m'
  have iss : ∀ {i0 c fp q' v'}, X.H.ev i0 = .own u (u, i') 0 (.issue c) → X.H.ev a = .unit i0 (.signal fp q' v') → X.H.Before q a := by
    intro i0 c fp q' v' h1 h2
    have h3 : X.H.issueOf a = some i0 := by simp [Exec.issueOf, h2]
    refine .tail (.single (.inl (.inl ⟨.inl hb, Prog.po_own hro hq h1 (.inl hi), .inr ⟨.inr (.inr (.inl ⟨a, h3⟩)), .inr (.inl fun h' => ?_)⟩⟩))) (.inl (.inr (.inl h3)))
    have h1' := h'.1
    unfold Exec.Writes at h1'; rw [h1] at h1'
    simp [Exec.acc?, h1] at h1'
  cases k' with
  | init => cases hm
  | hop => cases hm
  | arr n tx =>
    obtain ⟨v', ha⟩ := ha
    exact .single (.inl (.inl ⟨.inl hb, Prog.po_own hro hq ha (.inl hi), .inr ⟨.inl (by simp [Exec.Writes, Exec.acc?, ha, Op.writes]), .inr (.inl fun h => h.2 (by simp [Exec.Reads, Exec.acc?, ha, Op.reads]))⟩⟩))
  | com => obtain ⟨i0, v', h1, h2⟩ := ha; exact iss h1 h2
  | cp => obtain ⟨i0, v', h1, h2⟩ := ha; exact iss h1 h2

theorem Does.step_one {u u' : Threads S} {i i' : Nat} {m m' : Mark} {a : X.E} (h : Does X u i m a) (h' : Does X u' i' m' a) : u = u' ∧ i = i' := by
  obtain ⟨i0, k, z, h1, h2⟩ := h.root
  obtain ⟨i0', k', z', h1', h2'⟩ := h'.root
  have : i0 = i0' := by
    rcases h2 with rfl | ⟨h2, -⟩ <;> rcases h2' with rfl | ⟨h2', -⟩
    · rfl
    · simp [Exec.issueOf, h1] at h2'
    · simp [Exec.issueOf, h1'] at h2
    · exact Option.some.inj (h2.symm.trans h2')
  subst this
  cases h1.symm.trans h1'
  exact ⟨rfl, rfl⟩
/-- The step of an event is there, with all that comes before. -/
theorem Does.here {u : Threads S} {i : Nat} {m : Mark} {a : X.E} (ha : Does X u i m a) : i < (X.all u).length ∧ X.Here u i := by
  obtain ⟨i0, k0, z0, h0, -⟩ := ha.root
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h0
  exact ⟨(List.getElem?_eq_some_iff.1 hr).1, Run.here h0⟩

/-- **The wait of a phase that a thread has been told of.** -/
theorem hop_there {w : Wd S} (h1 : u.1 = w.κ) (h2 : u.2.1.val = w.c) {i n : Nat} (hn : 0 < n) (h : n ≤ W.hops u w.x i) (hi : i ≤ (X.all u).length) (hh : X.Here u i) : ∃ i' < i, ∃ m b q, W.Marks u i' m ∧ m.a = w.x ∧ m.k = .hop b ∧ Does X u i' m q ∧ W.ringP.wait w n q := by
  obtain ⟨i', g1, m, b, g2, g3, g4, g5⟩ := W.hop_back u hn h
  obtain ⟨q, hq⟩ := W.does u g2 (by omega) (hh.mono (by omega))
  exact ⟨i', g1, m, b, q, g2, g3, g4, hq, u, i', m, b, h1, h2, g3, g2, g4, g5.symm, hq⟩

/-- **What an arrival rests on**, a wait of its own thread. -/
theorem up_of {w : Wd S} {n p y d : Nat} {a : X.E} (h : W.ringP.arr w n p a) (hr : ∀ u i m, m.a = w.x → m.k.brings = true → W.Marks u i m → p = W.seatOf u i m → (w.x, y, d) ∈ rests (W.who u).w (W.who u).el) (h0 : 0 < n + d) : ∃ q, W.ringP.wait ⟨w.κ, w.c, y⟩ (n + d) q ∧ X.H.Before q a := by
  obtain ⟨u, i, m, h1, h2, h3, h4, h5, rfl, hp, ha⟩ := h
  obtain ⟨g1, g2⟩ := Does.here ha
  have := W.rest u h4 h5 (h3 ▸ hr u i m h3 h5 h4 hp)
  rw [h3] at this
  obtain ⟨i', g3, m', b, q, -, -, g4, g5, g6⟩ := W.hop_there u (w := ⟨w.κ, w.c, y⟩) h1 h2 h0 this g1.le g2
  exact ⟨q, g6, po_does u g5 g4 ha h5 g3⟩
theorem up {w : Wd S} {n p : Nat} {a : X.E} (h : W.ringP.arr w n p a) (h0 : 0 < n + late w.x) : ∃ q, W.ringP.wait ⟨w.κ, w.c, prior w.x⟩ (n + late w.x) q ∧ X.H.Before q a :=
  W.up_of h (fun u i m h1 h2 h3 _ => List.mem_append_left _ (List.mem_map.2 ⟨w.x, List.mem_filter.2 ⟨h1 ▸ W.marks_word u h3, h1 ▸ (W.arrives u h3 h2).1⟩, rfl⟩)) h0
private theorem gate_seat : ∀ w < 24, ∀ l < 32, ∀ el : Bool, holds 227592 w el = true → 1 = seat 227592 w l → w = 12 ∧ el = true := by decide +kernel
theorem up_gate {κ : Fin S.launches.length} {c n : Nat} {a : X.E} (h : W.ringP.arr ⟨κ, c, 227592⟩ n 1 a) : ∃ q, W.ringP.wait ⟨κ, c, 227600⟩ (n + 1) q ∧ X.H.Before q a := by
  refine W.up_of h (fun u i m h1 h2 h3 h4 => ?_) (Nat.succ_pos n)
  have h1 : m.a = 227592 := h1
  have h5 := (W.arrives u h3 h2).1
  rw [h1] at h5
  have h6 : 1 = seat 227592 (W.who u).w (W.who u).l := by
    unfold seatOf at h4
    split at h4
    · rw [h1] at h4; have h4 : 1 = 5 + _ := h4; omega
    · rw [h1] at h4; exact h4
  obtain ⟨h7, h8⟩ := gate_seat _ (W.fits u).w _ (W.fits u).l _ h5 h6
  rw [h7, h8]; change (227592, 227600, 1) ∈ rests 12 true; decide

private theorem cycles : ∀ x ∈ words, prior x ∈ words ∧ prior (prior x) ∈ words ∧ (prior (prior x) = x ∧ late x + late (prior x) = 1 ∨ prior (prior (prior x)) = x ∧ late x + late (prior x) + late (prior (prior x)) = 2 ∨ x = 227600) ∧ late (prior (prior x)) ≤ 1 := by decide +kernel

theorem ring_mem {w : Wd S} (h : W.ringP.Active w) : w.x ∈ words := by
  obtain ⟨e, ⟨n, p, u, i, m, -, -, h, h', -⟩ | ⟨n, u, i, m, b, -, -, h, h', -⟩⟩ := h <;> exact h ▸ W.marks_word u h'

/-- One step at most fills a seat of a phase. -/
theorem seat_step {u u' : Threads S} {i i' : Nat} {m m' : Mark} (hκ : u.1 = u'.1) (hc : u.2.1.val = u'.2.1.val) (hx : m.a = m'.a) (h4 : W.Marks u i m) (h4' : W.Marks u' i' m') (h5 : m.k.brings = true) (h5' : m'.k.brings = true) (h6 : W.arrs u m.a i = W.arrs u' m'.a i') (h7 : W.seatOf u i m = W.seatOf u' i' m') : u = u' ∧ i = i' ∧ m = m' := by
  have ho := (W.arrives u h4 h5).1; have ho' := (W.arrives u' h4' h5').1
  have hl := seat_lt (l := (W.who u).l) (W.marks_word u h4) (W.fits u).w (W.fits u).l ho
  have hl' := seat_lt (l := (W.who u').l) (W.marks_word u' h4') (W.fits u').w (W.fits u').l ho'
  have key : ((∃ b, m.k = .cp b) ∧ (∃ b, m'.k = .cp b) ∧ (W.cnt u m.a i).c = (W.cnt u' m'.a i').c) ∨ ((∀ b, m.k ≠ .cp b) ∧ (∀ b, m'.k ≠ .cp b) ∧ seat m.a (W.who u).w (W.who u).l = seat m'.a (W.who u').w (W.who u').l) := by
    unfold seatOf at h7
    rw [← hx] at h7 hl' ⊢
    cases hk : m.k <;> cases hk' : m'.k <;> rw [hk, hk'] at h7 <;> simp only at h7 <;> first | exact .inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by omega⟩ | exact .inr ⟨nofun, nofun, h7⟩ | (exfalso; omega)
  obtain rfl : u = u' := by
    rcases key with ⟨⟨b, hb⟩, -, -⟩ | ⟨-, -, h⟩
    · have h9 := W.form u h4 h5
      rw [hb] at h9
      have h9 : (parts m.a)[_]? = some b := h9
      have := (single m.a (W.marks_word u h4)).resolve_right (fun h => by rw [h] at h9; cases h9)
      rw [← hx] at hl' ho'
      exact W.seat_thread hκ hc (W.marks_word u h4) ho ho' (by omega)
    · rw [← hx] at h ho'
      exact W.seat_thread hκ hc (W.marks_word u h4) ho ho' h
  obtain rfl : i = i' := by
    refine W.brings_one u h4 h4' h5 h5' hx (by rw [h6, hx]) ?_
    rcases key with ⟨a, b, c⟩ | ⟨a, b, -⟩
    · exact .inl ⟨a, b, by rw [c, hx]⟩
    · exact .inr ⟨a, b⟩
  exact ⟨rfl, rfl, W.marks_one u h4 h4'⟩

/-- **The rules of the words**, where each has its beginning. -/
theorem ring_rules (word : ∀ w, W.ringP.Active w → ∃ z, W.ringP.Word X.H w z) : W.ringP.Rules X.H where
  finite := Prog.ExecutesUpTo.finite_noninitial X.he
  valid w := by
    change 0 < count w.x ∧ (∀ p ∈ parts w.x, 0 < p) ∧ (parts w.x).sum < 2 ^ 20
    refine ⟨?_, ?_⟩
    · unfold count; simp only [Bool.cond_eq_ite]; repeat' split
      all_goals decide
    · unfold parts; simp only [Bool.cond_eq_ite]; repeat' split
      all_goals decide
  word := word
  bounds := by
    rintro w n p a ⟨u, i, m, h1, h2, h3, h4, h5, -, rfl, -⟩
    have h6 := W.form u h4 h5
    have h7 := seat_lt (l := (W.who u).l) (W.marks_word u h4) (W.fits u).w (W.fits u).l (W.arrives u h4 h5).1
    change _ < count w.x + (parts w.x).length
    rw [← h3]
    unfold seatOf
    cases hk : m.k with
    | cp b => rw [hk] at h6; have := (List.getElem?_eq_some_iff.1 h6).1; simp only; omega
    | _ => simp only; omega
  unique := by
    rintro w n p a a' ⟨u, i, m, h1, h2, h3, h4, h5, h6, h7, h8⟩ ⟨u', i', m', h1', h2', h3', h4', h5', h6', h7', h8'⟩
    obtain ⟨rfl, rfl, rfl⟩ := W.seat_step (h1.trans h1'.symm) (h2.trans h2'.symm) (h3.trans h3'.symm) h4 h4' h5 h5' (by rw [h3, h3', ← h6, ← h6']) (h7.symm.trans h7')
    exact W.does_one u h4 h8 h8'
  seat := by
    rintro w n p n' p' a ⟨u, i, m, h1, h2, h3, h4, h5, h6, h7, h8⟩ ⟨u', i', m', h1', h2', h3', h4', h5', h6', h7', h8'⟩
    obtain ⟨rfl, rfl⟩ := Does.step_one h8 h8'
    obtain rfl := W.marks_one u h4 h4'
    exact ⟨h6.trans h6'.symm, h7.trans h7'.symm⟩
  update := by
    rintro w n p a ⟨u, i, m, h1, h2, h3, h4, h5, h6, rfl, h8⟩
    have h9 := W.form u h4 h5
    have hl := seat_lt (l := (W.who u).l) (W.marks_word u h4) (W.fits u).w (W.fits u).l (W.arrives u h4 h5).1
    change Update X.H a (Mode.upd (.ring (count w.x) (parts w.x)) _)
    rw [← h3]
    generalize he : (Mode.ring (count m.a) (parts m.a)).upd (W.seatOf u i m) = q
    obtain ⟨o, x, k⟩ := m
    have hl : seat x (W.who u).w (W.who u).l < count x := hl
    cases k with
    | init => cases h5
    | hop => cases h5
    | arr n tx =>
      obtain ⟨rfl, h9⟩ := h9
      have h9 : tx = (parts x).sum := h9
      subst h9
      obtain ⟨v, h8⟩ := h8
      obtain rfl : Upd.mb 1 ((parts x).sum : Nat) = q := by
        rw [← he]
        change _ = (Mode.ring (count x) (parts x)).upd (seat x _ _)
        by_cases h0 : seat x (W.who u).w (W.who u).l = 0
        · rw [h0]; rfl
        · have : parts x = [] := (single x (W.marks_word u h4)).resolve_left (by omega)
          rw [upd_low h0 hl, this]; rfl
      exact ⟨.thread, .release, .cta, some .ret, v, by simp [Exec.acc?, h8], trivial⟩
    | com =>
      obtain ⟨i0, v, -, h8⟩ := h8
      have h9 : parts x = [] := h9
      obtain rfl : Upd.mb 1 0 = q := by
        rw [← he]
        change _ = (Mode.ring (count x) (parts x)).upd (seat x _ _)
        by_cases h0 : seat x (W.who u).w (W.who u).l = 0
        · rw [h0, h9]; rfl
        · rw [upd_low h0 hl]
      exact ⟨.unit, .release, .cluster, none, v, by simp [Exec.acc?, h8, Access.signal], trivial⟩
    | cp b =>
      obtain ⟨i0, v, -, h8⟩ := h8
      have h9 : (parts x)[(W.cnt u x i).c]? = some b := h9
      obtain rfl : Upd.mb 0 (-(b : Nat)) = q := by
        rw [← he]
        change _ = (Mode.ring (count x) (parts x)).upd (count x + _)
        rw [upd_copy (by omega), List.getD_eq_getElem?_getD, h9]; rfl
      exact ⟨.unit, .release, .cluster, none, v, by simp [Exec.acc?, h8, Access.signal], trivial⟩
  test := by
    rintro w n q ⟨u, i, m, b, h1, h2, h3, h4, h5, rfl, h7⟩
    refine .inl ⟨rfl, ?_⟩
    obtain ⟨o, x, k⟩ := m
    cases h5
    obtain ⟨v, h7⟩ := h7
    have := (Cnt.step_hop (s := W.cnt u x i) (m := ⟨o, x, .hop b⟩) rfl).1
    rw [← W.cnt_at u h4 x] at this
    rw [show (W.hops u w.x (i + 1) % 2 == 0) = b by rw [← h3]; exact this]
    exact ⟨u, _, 1, _, .acquire, .cta, v, h7⟩
  reuse := by
    rintro w n p a h E
    obtain ⟨κ, c, x⟩ := w
    have hx : x ∈ words := W.ring_mem ⟨a, .inl ⟨_, _, h⟩⟩
    obtain ⟨c1, c2, hc, hl⟩ := cycles x hx
    have slot : ∀ {y}, y ∈ words → 0 < (W.ringP.mode ⟨κ, c, y⟩).slots := fun hy => Nat.lt_of_lt_of_le (parts_fine hy).1 (Nat.le_add_right _ _)
    obtain ⟨q1, w1, b1⟩ := W.up h (by omega)
    obtain ⟨a1, h1, b2, -⟩ := E _ _ _ w1 b1 (n + late x) (by simp only; omega) 0 (slot c1)
    have b3 := b2.trans b1
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ | rfl
    · obtain ⟨q2, w2, b4⟩ := W.up h1 (by simp only; omega)
      simp only [e1, show n + late x + late (prior x) = n + 1 by omega] at w2
      exact ⟨q2, w2, b4.trans b3⟩
    · obtain ⟨q2, w2, b4⟩ := W.up h1 (by simp only; omega)
      obtain ⟨a2, h2, b5, -⟩ := E _ _ _ w2 (b4.trans b3) (n + late x + late (prior x) - 1) (by simp only; omega) 0 (slot c2)
      obtain ⟨q3, w3, b6⟩ := W.up h2 (by simp only; omega)
      simp only [e1, show n + late x + late (prior x) - 1 + late (prior (prior x)) = n + 1 by omega] at w3
      exact ⟨q3, w3, b6.trans (b5.trans (b4.trans b3))⟩
    · obtain ⟨q2, w2, b4⟩ := W.up h1 (by change 0 < n + 1 + 0; omega)
      obtain ⟨a2, h2, b5, -⟩ := E _ _ _ w2 (b4.trans b3) n (by change n < n + 1 + 0; omega) 1 (by change 1 < 5; omega)
      obtain ⟨q3, w3, b6⟩ := W.up_gate h2
      exact ⟨q3, w3, b6.trans (b5.trans (b4.trans b3))⟩
  floor := by
    rintro w j q ⟨u, i, m, b, h1, h2, h3, h4, h5, h6, h7⟩ -
    obtain ⟨g1, g2⟩ := Does.here h7
    have : W.hops u w.x (i + 1) ≤ W.hops u w.x i + 1 := by unfold hops; rw [W.cnt_at u h4]; exact (Cnt.step_le ..).2.2.1
    obtain ⟨i', g3, m', b', q', -, -, g4, g5, g6⟩ := W.hop_there u h1 h2 (Nat.succ_pos j) (by omega) g1.le g2
    refine ⟨q', g6, ?_⟩
    obtain ⟨o, x, k⟩ := m; cases h5
    obtain ⟨o', x', k'⟩ := m'; cases g4
    obtain ⟨_, h7⟩ := h7; obtain ⟨_, g5⟩ := g5
    obtain ⟨name, -, -, -, hro, -⟩ := id X.he
    exact Prog.po_own hro g5 h7 (.inl g3)
end Ways
end Lachesis.MegaMhc
