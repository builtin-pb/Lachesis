import Kernels.MegaMoeEightGpus.OthersA
import Kernels.MegaMoeEightGpus.Polls
import Kernels.MegaMoeEightGpus.PlacesP
import Kernels.MegaMoeEightGpus.Pull3
import Kernels.MegaMoeEightGpus.RowT

/-! # Nobody waits for ever for what the other ranks have told

Where all eight ranks have stored their counts and their rows' places and have announced them, no lane halts at a wait for them (491, 512, 2721, 2743; 588, 981; 623). For the word is cleared only by what comes behind each read of it, and the lane has read it. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j n : Nat} {a : Access Loc Empty .thread}

/-- **What all ranks have told the one**, in the kernel's call. -/
structure Spoken (W : World k C) : Prop where
  sums : ∀ (e : Fin 48) (q : Fin 8), ∃ a, W.X.ranks.announce k.j q W.me e a
  counts : ∀ (e : Fin 48) (q : Fin 8), ∃ a, (W.X.letters (Run.counts C)).put (W.me, e, q) k.j a
  slots : ∀ (e : Fin 48) (q : Fin 8) (s : Fin 17280), s < C.sent k.j q k.r e → ∃ a, (W.X.letters (Run.slots C)).put (W.me, e, q, s) k.j a

theorem and_high (z : Nat) (h : z < 2 ^ 64) : z &&& 18446744069414584320 = z / 2 ^ 32 * 2 ^ 32 := by
  have h2 : (z &&& 18446744069414584320) / 2 ^ 32 = z / 2 ^ 32 &&& (2 ^ 32 - 1) := by rw [Nat.and_div_two_pow]; exact congrArg (z / 2 ^ 32 &&& ·) (by norm_num)
  have h3 : (z &&& 18446744069414584320) % 2 ^ 32 = z % 2 ^ 32 &&& 0 := by rw [Nat.and_mod_two_pow]
  rw [Nat.and_two_pow_sub_one_eq_mod] at h2; rw [Nat.and_zero] at h3
  omega

namespace World
theorem byte_words (W : World k C) {q o w : Nat} (hq : q < 8) : (Lachesis.MegaMoeEightGpus.bytesOf k q o w).map k.byte = wordAt q o w := W.set.fp_buf hq
/-- What a poll of a word that all devices share has read is one of the reads that the clears wait for. -/
theorem look_of {r : W.E} {l : List Loc} {o : Rd} {us : Use .thread} {u : Val} {j : Nat} (h : W.H.ev r = .own t (t, i) j (.acc ⟨l, .read (.strong o .sys) us u⟩)) : W.X.Act k.j W.me r ∧ Looks W.X.H .sys (l.map k.byte) r :=
  ⟨act_of h (by simp [Exec.tcgen05, h]), _, _, _, _, _, _, _, h, fp_own h⟩

/-- **Nobody halts at the wait for a sum.** -/
theorem no_sum (L : W.X.Lone) (T : Spoken W) (hpc : W.pc t i ∈ [491, 512, 2721, 2743]) : ¬W.Rests t i := by
  rintro ⟨j, a, h, -⟩
  obtain ⟨P, hP, hpc⟩ : ∃ P ∈ pollsT, W.pc t i = P.p := by simpa [pollsT] using hpc
  obtain ⟨h48, c, u0, u1, -, hrec, -, hc, -⟩ := at_poll hP h.lt h.past hpc
  obtain ⟨⟨r, hr0, hr⟩, v, hv, hne⟩ := h.poll ((List.getElem?_eq_getElem h.lt).trans (congrArg some hrec))
  obtain ⟨e, he⟩ : ∃ e : Fin 48, e.val = P.off + ln t := ⟨⟨_, h48⟩, rfl⟩
  rw [← he, byte_words W W.set.gpu] at hv
  have hw : wordAt k.r (At.sum e) 8 = Run.words (.total W.me e) := rfl
  rw [hw] at hv
  obtain ⟨h1, h2⟩ := look_of hr0
  rw [← he, byte_words W W.set.gpu, hw] at h2
  have clean : ∀ z, ¬W.X.ranks.clear k.j W.me e z := fun z hz => hr z ((L.polled hz).2 r (.inr ⟨h1, h2⟩)).1.1
  obtain ⟨n, rfl, hn⟩ := L.sum_there (T.sums e) (fun s b hb => (L.cleared hb e).1.elim clean) clean hv
  exact hne ((hc n (by omega)).trans (congrArg some (decide_eq_true hn)))

/-- The two lines of a wait for a count, and of what they do with the number read. -/
theorem count_iter {x y z : Nat} (h1 : y ≠ x ∧ z ≠ x ∧ z ≠ y) {s : State} {m : Nat} (hm : m < 2 ^ 32) : ∃ s1, iter (env k t) s x [(.and 64, y, [.reg x, .imm 18446744069414584320]), (.setp .ne 64 false, z, [.reg y, .imm 4294967296])] (2 ^ 32 + m) = some s1 ∧ s1.regs z = some 0 := by
  refine ⟨((s.set x (2 ^ 32 + m)).set y (2 ^ 32)).set z 0, ?_, by simp [TState.set]⟩
  have h2 : AluOp.apply (.and 64) [2 ^ 32 + m, 18446744069414584320] = 2 ^ 32 := by
    rw [op_and, and_high _ (by omega)]; omega
  have h3 : AluOp.apply (.setp .ne 64 false) [2 ^ 32, 4294967296] = 0 := by decide
  simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, AluOp.unspec, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true, h2, h3]
  rfl

/-- **Nobody halts at the wait for a rank's count.** -/
theorem no_count_of (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) (T : Spoken W) (h : W.Rests t i) {x y z a : Nat} (hxy : y ≠ x ∧ z ≠ x ∧ z ≠ y)
    (hl : line (W.pc t i) = (none, .spin (.strong .relaxed .sys) (.sp .global) 8 x (.disp a 64 0) [(.and 64, y, [.reg x, .imm 18446744069414584320]), (.setp .ne 64 false, z, [.reg y, .imm 4294967296])] z true))
    {e : Fin 48} {q : Fin 8} (ha : (W.st t i).val (env k t) (.disp a 64 0) = some (C.buffer k.r k.r + At.count e q)) : False := by
  obtain ⟨j, b, h, hno⟩ := h
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  have hby := W.set.bytes_buf t (q := k.r) (o := At.count e q) (w := 8) W.set.gpu (by have := e.isLt; have := q.isLt; unfold At.count At.size; omega) (by decide) (by decide) (by unfold At.count; omega)
  obtain ⟨c, u0, u1, rfl, hc⟩ := poll_rec hv hr hl (by simp) ha hby
  obtain ⟨⟨r, hr0, hr⟩, v, hv, hne⟩ := h.poll hr
  rw [byte_words W W.set.gpu] at hv
  obtain ⟨h1, h2⟩ := look_of hr0
  rw [byte_words W W.set.gpu] at h2
  have clean : ∀ z, ¬(W.X.letters (Run.counts C)).clear (W.me, e, q) k.j z := fun z hz => hr z ((V.seen hz).2 r ⟨h1, h2⟩).1.1
  obtain ⟨b, hb⟩ := T.counts e q
  obtain ⟨n, rfl, rfl⟩ := V.there (Run.counts_fit W.X) L hb (fun s b hb => (V.cleared (w := (W.me, e, q)) trivial hb).1.elim clean) clean hv
  obtain ⟨s1, g1, g2⟩ := count_iter (k := k) (t := t) hxy (s := W.st t i) (m := C.sent k.j q W.me e) (by have := W.X.sent_le k.j q W.me e; omega)
  exact hne (hc _ s1 g1 g2)

theorem no_588 (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) (T : Spoken W) (hpc : W.pc t i = 588) : ¬W.Rests t i := fun h => by
  have hi := Stands.lt (.inl h); have hp := Stands.past (.inl h)
  obtain ⟨o588, l582, r582, h588, -, l571, r571⟩ := line588
  have h1 := (W.way t).passed1 (i := i) (p := 588) (q := 582) (r := 425) (u := 590) hi.le hpc (by decide) (by rw [h588]; decide) (by decide) l582 r582 (by decide)
  simp only [Term.eval, op_mov, op_gt, ln_num hi.le] at h1
  have hln : ln t < 8 := by
    have h2 := ln_lt t
    by_contra h3
    rw [ite_eq_left (by omega)] at h1; cases h1
  have he := (W.way t).passed1 (i := i) (p := 588) (q := 571) (r := 423) (u := 782) hi.le hpc (by decide) (by rw [h588]; decide) (by decide) l571 r571 (by decide)
  simp only [Term.eval, op_gt] at he
  have he : W.ρ t i 106400 % 2 ^ 32 ≤ 47 := by
    by_contra h3
    rw [ite_eq_left (by omega)] at he; cases he
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hB := (W.set.buf_low W.set.gpu)
  have ha := rd_ok Nx.win Nx.lt32 Nx.on.2 (by rw [show (W.st t i).pc = 588 from hpc]; exact o588)
  simp only [Term.eval, op_mov, op_add, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), ln_num hi.le, buf_at hi.le hp (by omega) (by unfold tlen; omega)] at ha
  rw [adr588 hB.1 he (by omega), show (0 : Int) = ((0 : Nat) : Int) from rfl, ofInt_add, Nat.add_zero, Nat.mod_eq_of_lt (by unfold At.count; unfold At.size at hB; omega)] at ha
  exact no_count_of L V T h (by decide) ((congrArg line hpc).trans l588) (e := ⟨_, by omega⟩) (q := ⟨_, hln⟩) ha

theorem no_981 (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) (T : Spoken W) (hpc : W.pc t i = 981) : ¬W.Rests t i := fun h => by
  have hi := Stands.lt (.inl h)
  have hp := Stands.past (.inl h)
  -- which count a lane that clears waits for
  obtain ⟨e, q, ha⟩ : ∃ (e : Fin 48) (q : Fin 8), (W.st t i).val (env k t) (.disp 728 64 0) = some (C.buffer k.r k.r + At.count e q) := by
    have N := W.nx (List.getElem?_eq_getElem hi)
    obtain ⟨-, -, h4, hE⟩ := list_here hi hp (by omega)
    obtain ⟨-, -, -, -, t2, -⟩ := spin_lines
    refine ⟨⟨listOf t / 8, by omega⟩, ⟨listOf t % 8, by omega⟩, ?_⟩
    have ha : (W.st t i).val (env k t) (.disp 728 64 0) = some (C.buffer k.r k.r + (17152 + 8 * listOf t)) := by
      rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 981 from hpc]; exact t2)]
      exact congrArg some (wait_term (buf_at hi.le hp (by omega) (by unfold tlen; omega)) hE h4 (W.set.buf_low W.set.gpu).1)
    have e : C.buffer k.r k.r + (17152 + 8 * listOf t) = C.buffer k.r k.r + (17152 + 64 * (listOf t / 8) + 8 * (listOf t % 8)) := by omega
    exact ha.trans (congrArg some e)
  exact no_count_of L V T h (by decide) ((congrArg line hpc).trans l981) ha

/-- **Nobody halts at the wait for a row's place.** -/
theorem no_623 (To : Totals W) (L : W.X.Lone) (V : W.X.Posted (Run.slots C)) (T : Spoken W) (hpc : W.pc t i = 623) : ¬W.Rests t i := fun h => by
  obtain ⟨e, q, s, hs, ha⟩ : ∃ (e : Fin 48) (q : Fin 8) (s : Nat), s < C.sent k.j q k.r e ∧ (W.st t i).val (env k t) (.disp 470 64 0) = some (C.buffer k.r k.r + At.slot e q s) := by
    have hi := Stands.lt (.inl h)
    have hp := Stands.past (.inl h)
    have N := W.nx (List.getElem?_eq_getElem hi)
    obtain ⟨e, he, q, hq, s, hs, h5⟩ := poll623 To.toSums To.counts hi hp hpc
    exact ⟨⟨e, he⟩, ⟨q, hq⟩, s, hs, by rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 470 64 0) (by rw [show (W.st t i).pc = 623 from hpc]; exact wait623.2), h5]⟩
  obtain ⟨j, b, h, hno⟩ := h
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  have hs8 := W.X.sent_le k.j q k.r e
  have hby := W.set.bytes_buf t (q := k.r) (o := At.slot e q s) (w := 4) W.set.gpu (by have := e.isLt; have := q.isLt; unfold At.slot At.size; omega) (by decide) (by decide) (by unfold At.slot; omega)
  obtain ⟨c, u0, u1, rfl, hc⟩ := poll_rec hv hr ((congrArg line hpc).trans l623) (by simp) ha hby
  obtain ⟨⟨r, hr0, hr⟩, v, hv, hne⟩ := h.poll hr
  rw [byte_words W W.set.gpu] at hv
  obtain ⟨h1, h2⟩ := look_of hr0
  rw [byte_words W W.set.gpu] at h2
  let w : Fin 8 × Fin 48 × Fin 8 × Fin 17280 := (W.me, e, q, ⟨s, by omega⟩)
  have clean : ∀ z, ¬(W.X.letters (Run.slots C)).clear w k.j z := fun z hz => hr z ((V.seen hz).2 r ⟨h1, h2⟩).1.1
  obtain ⟨b, hb⟩ := T.slots e q ⟨s, by omega⟩ hs
  obtain ⟨n, ⟨x, hx0, rfl⟩, rfl⟩ := V.there (Run.slots_fit W.X) L hb (fun s b hb => (V.cleared (w := w) hs hb).1.elim clean) clean hv
  have hx := (Run.slots_fit W.X).small (w := w) (j := k.j) (v := 6 * x.1 + x.2 + 1) ⟨x, hx0, rfl⟩
  have h3 : AluOp.apply (.setp .eq 32 false) [6 * x.1 + x.2 + 1, 0] = 0 := by rw [op_eq, ite_eq_right (by simp only [Run.slots] at hx; omega)]
  refine hne (hc _ (((W.st t i).set 471 (6 * x.1 + x.2 + 1)).set 472 0) ?_ (by simp [TState.set]))
  simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, AluOp.unspec, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true, h3]
  rfl
end World
end Lachesis.MegaMoeEightGpus
