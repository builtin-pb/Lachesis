import Kernels.MegaMoeEightGpus.SlicesP
import Kernels.MegaMoeEightGpus.PoolC
import Kernels.MegaMoeEightGpus.PoolB
import Kernels.MegaMoeEightGpus.SlicesE
import Kernels.MegaMoeEightGpus.SlicesW

/-! # The words by which the products' tasks count their slices are in order

Each is a word that lines of one scope add to or mark, and poll; the clearings 896 to 961 and 821 set them back to 0 behind the farewell. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **A use of byte `o` in a word that line `U` updates and line `P` polls**: such an update, such a poll, or a zero behind the farewell. -/
structure Use (W : World k C) (U P s o : Nat) (e : W.E) (t : Thread k) (i j a : Nat) (op : Op Empty .thread) : Prop where
  ev : W.H.ev e = .own t (t, i) j (.acc ⟨MegaMoeEightGpus.bytesOf k k.r a s, op⟩)
  lt : i < (W.runs t).length
  past : W.Past t i
  al : a % s = 0
  at_ : a ≤ o ∧ o < a + s
  how : op = .write .weak 0 ∧ Aft W t i ∧ zeroSt (W.pc t i) = true ∨
    (W.pc t i = U ∧ j = 0 ∧ ∃ w A x b u y, line (W.pc t i) = (none, .red (.strong (.relaxed, w) .gpu) (.sp .global) s 1 A x [b]) ∧ (W.st t i).val (env k t) x = some (C.buffer k.r k.r + a) ∧ (W.st t i).val (env k t) b = some y ∧ op = .rmw (.strong (.relaxed, w) .gpu) (.atom A [y % 2 ^ (8 * s)] s) none u) ∨
    W.pc t i = P ∧ P ≠ 658 ∧ ∃ o0 c u, (op = .read (.strong o0 .gpu) (.test c) u ∨ op = .read (.strong o0 .gpu) (.wait c) u) ∧ ∀ n, (c.eval (.num n)).isSome

/-- One event is all that a thread has of a record of one. -/
theorem sole_acc {t : Thread k} {i j : Nat} {e : W.E} {a : Access Loc Empty .thread} {x : Access Loc Empty .thread} {rc : Rec} (h : W.H.ev e = .own t (t, i) j (.acc a)) (hr : (W.runs t)[i]? = some rc) (hrc : rc = ⟨[[.acc x]], []⟩) : j = 0 ∧ a = x := by
  obtain ⟨h1, h2⟩ := rec_one h hr (y' := .acc x) (by rw [hrc])
  exact ⟨h1, by injection h2⟩
/-- What `Lands` says of a line of one kind: the word that it is at. -/
theorem in_buffer (W : World k C) (t : Thread k) {a s : Nat} (ho : a + s ≤ At.size) (h0 : 0 < s) (hw : 128 % s = 0) (ha : a % s = 0) : (env k t).bytes (.sp .global) s s (C.buffer k.r k.r + a) = some (MegaMoeEightGpus.bytesOf k k.r a s) := W.set.bytes_buf t W.set.gpu ho h0 (Nat.dvd_of_mod_eq_zero hw) ha

/-! ## What stands before the farewell -/

theorem cntL_none {L : List Nat} {st : Nat → State} : ∀ {i}, (∀ K ∈ L, cnt st K i = 0) → cntL L st i = 0
  | 0, _ => rfl
  | i + 1, h => by
    have h0 : ∀ K ∈ L, cnt st K i = 0 ∧ (st i).pc ≠ K := fun K hK => by
      have := h K hK; simp only [cnt] at this
      by_cases h1 : (st i).pc = K
      · rw [ite_eq_left h1] at this; omega
      · exact ⟨by omega, h1⟩
    simp only [cntL, cntL_none fun K hK => (h0 K hK).1, ite_eq_right fun hm => (h0 _ hm).2 rfl]
/-- A lane of the epilogue among the tasks is before the farewell. -/
theorem fore_epi {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 3257 ≤ W.pc t i ∧ W.pc t i < 5777 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) : Fore W t i := by
  have h8 := epi_warp hi hp h
  have := (W.way t).pot epi_fore hi.le (show W.pc t i < tlen by unfold tlen; omega) (a := 0) (by
    change tab _ (W.pc t i) = _
    rcases h with h | h <;> simp only [tab, ble_dec, blt_dec, show ¬W.pc t i < 286 by omega, show ¬W.pc t i < 1095 by omega, show ¬W.pc t i < 1107 by omega, show ¬W.pc t i < 3256 by omega, show 3257 ≤ W.pc t i by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.true_and, Bool.cond_false, Bool.cond_true]
    · simp [show W.pc t i < 5778 by omega]
    · simp [show ¬W.pc t i < 5778 by omega, h.1, h.2])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨by omega, by omega⟩
/-- So is the tokens' loader among them. -/
theorem fore_la {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1288 ≤ W.pc t i ∧ W.pc t i < 1450) : Fore W t i := by
  have hw := la_warp hi hp (by omega)
  have := (W.way t).pot la_fore hi.le (show W.pc t i < tlen by unfold tlen; omega) (a := 0) (by
    change tab _ (W.pc t i) = _
    simp [tab, ble_dec, blt_dec, show ¬W.pc t i < 286 by omega, show ¬W.pc t i < 1092 by omega, show ¬W.pc t i < 1227 by omega, h.1, h.2])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  refine ⟨cntL_none fun K hK => ?_, fun h => ?_⟩
  · simp only [barLs, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [barLs, List.mem_cons, List.not_mem_nil, or_false] at h; omega
/-- No row's place lies behind the ring, so that nobody waits for one to be free. -/
theorem no_reuse (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : W.pc t i ≠ 658 := by
  intro h
  have c := passed_br (q := 650) (r := 492) (z := 659) (c := .binary (.setp .lt 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 5100) (.var 106403)) (.lit 192) (.binary (.sub 32) (.binary (.sub 32) (.var 105889) (.var 106402)) (.binary (.mulLo 32) (.var 5100) (.var 106912)))) (.lit 122880)) hi.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  have hl := place_lt S hi hp (by unfold Turning; omega)
  have hm : placeT.eval (W.ρ t i) < 107328 := hl
  simp only [placeT, Term.eval, op_min] at hm
  simp only [Term.eval, op_lt] at c
  have c := ite01 c
  omega

/-- **Whoever of the launch touches these words** updates, polls or clears them. -/
theorem use_of (S : Sums W) (TN : ToldAll W) {lo hi s U P : Nat} (h : (lo, hi, s, U, P) ∈ wordsT) {o : Nat} (h1 : lo ≤ o) (h2 : o < hi) {e : W.E} (me : W.Mine e) (hm : W.H.IsMemOp e) (hl : W.H.In e (buf k o)) : ∃ t i j a op, Use W U P s o e t i j a op := by
  have hs : (s = 4 ∨ s = 8) ∧ 37632 ≤ lo ∧ hi ≤ 21140224 := (by decide : ∀ x ∈ wordsT, (x.2.2.1 = 4 ∨ x.2.2.1 = 8) ∧ 37632 ≤ x.1 ∧ x.2.1 ≤ 21140224) _ h
  have hsz : At.size = 3699186432 := rfl
  have hw := List.all_eq_true.1 words_lines _ h
  simp only [Bool.and_eq_true, Nat.beq_eq] at hw
  obtain ⟨⟨w1, w2⟩, hw⟩ := hw
  rcases lands me hm hl with ⟨t, i, j, x, L⟩ | ⟨t, i, Cp⟩
  swap
  · exact absurd ⟨t, i, Cp⟩ (no_copy (World.tails (W := W)) TN me hm (by omega : 37632 ≤ o ∧ o < 21140224) hl)
  have hil := L.lt
  have hp := L.past
  obtain ⟨rc, hr, hv, st, hst, hxst⟩ := L.has
  obtain rfl : (W.runs t)[i] = rc := Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hr)
  obtain ⟨y, hy, v, j', g1, g2, g3⟩ := L.at_
  obtain ⟨a, lo', hi', h3, rfl, h4, h5, h6, h7, h8⟩ := asked (fetches_all W) TN hil hp hy g1 g2 g3 (.inl (by omega))
  have N := W.nx hr
  have hc := List.all_eq_true.1 hw _ h3
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at hc
  have h0 : 0 < y.2 := by omega
  have h9 : hi' ≤ 3699186432 := (by decide : ∀ x ∈ askT ++ wipeT, x.2.2 ≤ 3699186432) _ h3
  have hbig : a + y.2 ≤ At.size := by omega
  -- the line's kind
  by_cases hz : zeroSt (W.pc t i) = true ∧ lo' = lo ∧ hi' = hi
  · obtain ⟨hz, rfl, rfl⟩ := hz
    have hzt := List.mem_append.1 h3
    have hmem : (W.pc t i, lo', hi') ∈ wipeT := hzt.resolve_left fun h9 => by
      rw [(by decide +kernel : ∀ x ∈ askT, zeroSt x.1 = false) _ h9] at hz; cases hz
    have h9 := List.all_eq_true.1 wipe_lines _ hmem
    simp only at h9
    split at h9
    swap
    · cases h9
    rename_i s' ad hln
    have h10 := List.all_eq_true.1 h9 y (by exact hy)
    rw [Bool.and_eq_true, Nat.beq_eq] at h10
    obtain ⟨w, h11, h12⟩ := List.any_eq_true.1 h10.2
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h12
    have hss : s = s' := by
      rw [← h12.2]
      exact (by decide : ∀ x ∈ wordsT, ∀ y ∈ wordsT, y.1 = x.1 → x.2.2.1 = y.2.2.1) _ h _ h11 h12.1
    subst hss
    have hys := h10.1
    have hya : y = (ad, s * 1) := by rw [hln] at hy; exact List.mem_singleton.1 hy
    rw [hya] at g1
    rw [hys] at h4 h5 h6 h0 hbig
    have hrec := N.rec_st1 (show line (W.st t i).pc = _ from hln) g1 (in_buffer W t hbig h0 h5 h4) (show (W.st t i).val (env k t) (.imm 0) = some 0 from rfl)
    obtain ⟨rfl, rfl⟩ := sole_acc L.ev hr hrec
    refine ⟨t, i, 0, a, _, ⟨L.ev, hil, hp, h4, h6, .inl ⟨by rw [Nat.zero_mod], aft_clear hil hp ?_, hz⟩⟩⟩
    exact (by decide : ∀ x ∈ wipeT, 785 ≤ x.1 ∧ x.1 < 1088) _ hmem
  · have hc : W.pc t i = U ∨ W.pc t i = P := by
      rcases hc with ((hc | hc) | hc | hc) | hc
      all_goals first | omega | exact .inl hc | exact .inr hc | exact absurd ⟨hc.1.1, hc.1.2, hc.2⟩ hz
    rcases hc with hc | hc
    · have h9 := List.all_eq_true.1 U_lines _ h
      simp only [← hc] at h9
      split at h9
      swap
      · cases h9
      rename_i w s' op ad b hln
      rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h9
      obtain ⟨rfl, h10⟩ := h9
      have hya : y = (ad, s' * 1) := by rw [hln] at hy; exact List.mem_singleton.1 hy
      have hys : y.2 = s' := by rw [hya]; exact Nat.mul_one _
      rw [hya] at g1
      rw [hys] at h4 h5 h6 h0 hbig
      obtain ⟨tb, -, hb⟩ := N.reads (show line (W.st t i).pc = _ from hln) b (by simp [Instr.srcs])
      obtain ⟨u, hrec⟩ := N.rec_red1 (show line (W.st t i).pc = _ from hln) h10 g1 (in_buffer W t hbig h0 h5 h4) hb
      obtain ⟨rfl, rfl⟩ := sole_acc L.ev hr hrec
      exact ⟨t, i, 0, a, _, ⟨L.ev, hil, hp, h4, h6, .inr (.inl ⟨hc, rfl, _, _, _, _, u, _, hln, g1, hb, rfl⟩)⟩⟩
    · have hne : P ≠ 658 := hc ▸ no_reuse S hil hp
      have hP : W.pc t i ∈ [1342, 1348, 1387, 3487] ∧ s = y.2 := by
        have h9 := (by decide +kernel : ∀ x ∈ wordsT, x.2.2.2.2 ≠ 658 → x.2.2.2.2 ∈ [1342, 1348, 1387, 3487] ∧ ∀ y ∈ gtaps (line x.2.2.2.2).2, x.2.2.1 = y.2) _ h hne
        rw [← hc] at h9
        exact ⟨h9.1, h9.2 y hy⟩
      obtain ⟨hP, rfl⟩ := hP
      obtain ⟨S', f, ⟨c, u0, u1, pk, hrec, hev, -⟩, -⟩ := polled hil hv hP hy rfl g1 hbig h0 h5 h4
      obtain ⟨i1, n, rc', q1, q2, q3⟩ := own_pos L.ev
      cases q1
      obtain rfl := Option.some.inj (hrec.symm.trans q2)
      have hev' : ∀ n, (c.eval (.num n)).isSome := fun n => by rw [hev]; rfl
      match j, n, q3 with
      | 0, 0, q3 =>
        have q3 : (⟨MegaMoeEightGpus.bytesOf k k.r a y.2, .read (.strong .acquire .gpu) (.test c) u0⟩ : Access Loc Empty .thread) = x := by simpa using q3
        subst q3
        exact ⟨t, i, 0, a, _, ⟨L.ev, hil, hp, h4, h6, .inr (.inr ⟨hc, hne, _, c, u0, .inl rfl, hev'⟩)⟩⟩
      | 1, 0, q3 =>
        have q3 : (⟨MegaMoeEightGpus.bytesOf k k.r a y.2, .read (.strong .acquire .gpu) (.wait c) u1⟩ : Access Loc Empty .thread) = x := by simpa using q3
        subst q3
        exact ⟨t, i, 1, a, _, ⟨L.ev, hil, hp, h4, h6, .inr (.inr ⟨hc, hne, _, c, u1, .inr rfl, hev'⟩)⟩⟩
      | 0, n + 1, q3 => simp at q3
      | 1, n + 1, q3 => simp at q3
      | j + 2, _, q3 => simp at q3

/-- One word of size `s` has a byte. -/
theorem one_word {a a' s o : Nat} (hs : s = 4 ∨ s = 8) (h1 : a % s = 0) (h2 : a' % s = 0) (h3 : a ≤ o ∧ o < a + s) (h4 : a' ≤ o ∧ o < a' + s) : a = a' := by
  rcases hs with rfl | rfl <;> omega

/-- **An update or a poll comes before every clearing**: it is before the farewell, or of a row whose tile has been heard whole. -/
theorem use_before (S : Sums W) (O : Opened W) {lo hi s U P o : Nat} (h : (lo, hi, s, U, P) ∈ wordsT) {e : W.E} {t : Thread k} {i j a : Nat} {op : Op Empty .thread} (X : W.Use U P s o e t i j a op) (hn : ¬(op = .write .weak 0 ∧ Aft W t i ∧ zeroSt (W.pc t i) = true)) :
    op.scope? = some .gpu ∧ op.reads = true ∧ W.H.proxy e = .generic ∧ W.H.tcgen05 e = false ∧ ∀ {z : W.E} {u : Thread k} {i' j' : Nat} {y : Ev Loc}, W.H.ev z = .own u (u, i') j' y → Aft W u i' → W.H.tcgen05 z = false → W.H.BasePath e z := by
  have hfar : ∀ p, p = U ∨ p = P ∧ P ≠ 658 → p = 776 ∨ (3257 ≤ p ∧ p < 5777 ∨ 1288 ≤ p ∧ p < 1450) := fun p hp =>
    (by decide : ∀ x ∈ wordsT, ∀ p ∈ [x.2.2.2.1, x.2.2.2.2], p = x.2.2.2.1 ∨ p = x.2.2.2.2 ∧ x.2.2.2.2 ≠ 658 → p = 776 ∨ (3257 ≤ p ∧ p < 5777 ∨ 1288 ≤ p ∧ p < 1450)) _ h p (by rcases hp with rfl | ⟨rfl, -⟩ <;> simp) hp
  have go : W.pc t i = U ∨ W.pc t i = P ∧ P ≠ 658 → W.H.tcgen05 e = false → ∀ {z : W.E} {u : Thread k} {i' j' : Nat} {y : Ev Loc}, W.H.ev z = .own u (u, i') j' y → Aft W u i' → W.H.tcgen05 z = false → W.H.BasePath e z := fun hp ce {z u i' j' y} hz ha cz => by
    rcases hfar _ hp with h3 | h3 | h3
    · exact adds_over S O X.ev hz h3 ha cz
    · exact World.grid_cross (uses_all W) O.begins X.ev hz (fore_epi X.lt X.past (.inl h3)) ha ce cz
    · exact World.grid_cross (uses_all W) O.begins X.ev hz (fore_la X.lt X.past h3) ha ce cz
  rcases X.how with g | ⟨g, -, w, A, x, b, u, y, -, -, -, rfl⟩ | ⟨g, g', o0, c, u, rfl | rfl, -⟩
  · exact absurd g hn
  · exact ⟨rfl, rfl, proxy_own X.ev (by simp), by simp [Exec.tcgen05, X.ev], go (.inl g) (by simp [Exec.tcgen05, X.ev])⟩
  · exact ⟨rfl, rfl, proxy_own X.ev (by simp), by simp [Exec.tcgen05, X.ev], go (.inr ⟨g, g'⟩) (by simp [Exec.tcgen05, X.ev])⟩
  · exact ⟨rfl, rfl, proxy_own X.ev (by simp), by simp [Exec.tcgen05, X.ev], go (.inr ⟨g, g'⟩) (by simp [Exec.tcgen05, X.ev])⟩

/-- **The words by which rows and slices are counted are in order**: updates and polls are atomic with each other, and come before the clearings, which all store 0. -/
theorem neat_words (S : Sums W) (TN : ToldAll W) (O : Opened W) {lo hi s U P : Nat} (h : (lo, hi, s, U, P) ∈ wordsT) : NeatBuf W lo hi := by
  intro o h1 h2
  have hs : s = 4 ∨ s = 8 := (by decide : ∀ x ∈ wordsT, x.2.2.1 = 4 ∨ x.2.2.1 = 8) _ h
  refine ⟨fun {e} me hm hl => ?_, fun {a b} ma mb hne hw hm hl hl' hu => ?_⟩
  · obtain ⟨t, i, j, a, op, X⟩ := use_of S TN h h1 h2 me hm hl
    have he := X.ev
    rcases X.how with ⟨rfl, -, -⟩ | ⟨-, -, w, A, x, b, u, y, -, -, -, rfl⟩ | ⟨-, -, o0, c, u, hop, hc⟩
    · refine ⟨by simp [Exec.obj, Exec.acc?, he, Op.obj], fun x hx _ => ?_, fun _ _ => ⟨0, by simp [Exec.wv, Exec.acc?, he, Op.mapR]⟩⟩
      simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx
      subst hx; rfl
    · have hrv : W.H.rv e = u := by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
      have hrd : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads, Op.mapR]
      refine ⟨by simp [Exec.obj, Exec.acc?, he, Op.obj, Upd.obj, Op.mapR], fun x hx hn => ?_, fun _ hn => ?_⟩ <;> obtain ⟨n, hn⟩ := hn hrd <;> rw [hrv] at hn <;> subst hn
      · simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx
        subst hx; rfl
      · exact ⟨_, by simp only [Exec.wv, he, Exec.acc?, Op.mapR, Upd.eval]; rfl⟩
    · have hrv : W.H.rv e = u := by rcases hop with rfl | rfl <;> simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
      have hrd : W.H.Reads e := by rcases hop with rfl | rfl <;> simp [Exec.Reads, Exec.acc?, he, Op.reads, Op.mapR]
      refine ⟨?_, fun x hx hn => ?_, fun hw => ?_⟩
      · have hob : c.obj = false := by
          cases c <;> first | rfl | exact absurd (hc 0) (by simp [Cond.eval])
        rcases hop with rfl | rfl <;> simp [Exec.obj, Exec.acc?, he, Op.obj, Op.mapR, hob]
      · obtain ⟨n, hn⟩ := hn hrd
        rw [hrv] at hn; subst hn
        simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx
        subst hx
        rcases hop with rfl | rfl <;> exact hc n
      · exfalso; rcases hop with rfl | rfl <;> simp [Exec.Writes, Exec.acc?, he, Op.writes, Op.mapR] at hw
  · obtain ⟨t, i, j, x, op, X⟩ := use_of S TN h h1 h2 ma (.inr hw) hl
    obtain ⟨u, i', j', x', op', Y⟩ := use_of S TN h h1 h2 mb hm hl'
    obtain rfl := one_word hs X.al Y.al X.at_ Y.at_
    have hX := X.ev; have hY := Y.ev
    by_cases hx : op = .write .weak 0 ∧ Aft W t i ∧ zeroSt (W.pc t i) = true <;> by_cases hy : op' = .write .weak 0 ∧ Aft W u i' ∧ zeroSt (W.pc u i') = true
    · obtain ⟨rfl, -, -⟩ := hx; obtain ⟨rfl, -, -⟩ := hy
      right; right; right
      refine ⟨?_, ?_, by simp only [Exec.fp, hX, hY], by simp [Exec.wv, Exec.acc?, hX, hY, Op.mapR], by simp [Exec.wv, Exec.acc?, hX, Op.mapR]⟩ <;> simp [Exec.WriteOnly, Exec.Writes, Exec.Reads, Exec.acc?, hX, hY, Op.writes, Op.reads, Op.mapR]
    · obtain ⟨rfl, h5, -⟩ := hx
      obtain ⟨-, -, h6, -, h7⟩ := use_before S O h Y hy
      exact .inr (.inr (.inl (W.ha.base_cause (h7 hX h5 (by simp [Exec.tcgen05, hX])) h6 (proxy_own hX (by simp)) (same_addr hY hX))))
    · obtain ⟨rfl, h5, -⟩ := hy
      obtain ⟨-, -, h6, -, h7⟩ := use_before S O h X hx
      exact .inr (.inl (W.ha.base_cause (h7 hY h5 (by simp [Exec.tcgen05, hY])) h6 (proxy_own hY (by simp)) (same_addr hX hY)))
    · exact .inl (.inl (tile_strong hX hY (use_before S O h X hx).1 (use_before S O h Y hy).1))

/-! ## What `Rooms` asks of them -/
theorem neat_filled (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 37632 40192 := neat_words S TN O (.head _)
theorem neat_idle (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 4231936 4234496 := neat_words S TN O (.tail _ (.head _))
theorem neat_halves (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 8426240 8431360 := neat_words S TN O (.tail _ (.tail _ (.head _)))
theorem neat_stored (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 16814848 16817408 := neat_words S TN O (.tail _ (.tail _ (.tail _ (.head _))))
theorem neat_slices (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 21009152 21013472 := neat_words S TN O (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
end World
end Lachesis.MegaMoeEightGpus
