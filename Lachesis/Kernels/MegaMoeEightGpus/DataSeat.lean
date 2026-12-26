import Kernels.MegaMoeEightGpus.DataTurn
import Kernels.MegaMoeEightGpus.Pull3
import Kernels.MegaMoeEightGpus.Places5
import Kernels.MegaMoeEightGpus.RowT
import Kernels.MegaMoeEightGpus.Told10
import Kernels.MegaMoeEightGpus.FarewellPoll

/-! # Each row that one of the rank's experts gets has a place in the ring

The rank that sends a row has written which one it is into one word of the owner's list, one for each. In a turn a warp reads one of these words (623), by the number of the turn; so each turn is for one row and place, and each row and place has a turn. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j q x c : Nat}

local notation "Nr" => rowsFor k C

/-- The row and place that word `s` of rank `q`'s list for the rank's expert `e` names. -/
def Listed (W : World k C) (e q s n : Nat) : Prop := ∃ (e' : Fin 48) (q' : Fin 8) (s' : Fin 17280) (a : W.E), e'.val = e ∧ q'.val = q ∧ s'.val = s ∧ (W.X.letters (Run.slots C)).put (W.me, e', q', s') k.j a ∧ W.H.wv a = .num n
theorem Listed.one (V : W.X.Posted (Run.slots C)) {e q s n m : Nat} (h : Listed W e q s n) (h' : Listed W e q s m) : n = m := by
  obtain ⟨e1, q1, s1, a, rfl, rfl, rfl, h1, h2⟩ := h
  obtain ⟨e2, q2, s2, b, he, hq, hs, h3, h4⟩ := h'
  obtain rfl := Fin.ext he; obtain rfl := Fin.ext hq; obtain rfl := Fin.ext hs
  rw [V.once h1 h3, h2] at h4; exact Val.num.inj h4

theorem same623 : heldT 623 777 (.var 105889) = true ∧ heldT 623 777 (.var 106400) = true ∧ heldT 623 777 (.var 106402) = true := by decide +kernel

theorem iter623 {s : State} {n : Nat} : iter (env k t) s 471 [(.setp .eq 32 false, 472, [.reg 471, .imm 0])] n = some ((s.set 471 n).set 472 (AluOp.apply (.setp .eq 32 false) [n, 0])) := by
  simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, AluOp.unspec, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true]
  rfl

/-- **What a lane has read at 623**, by the number of its turn. -/
theorem word623 (S : Sums W) (T : CountsRead W) (L : W.X.Lone) (V : W.X.Posted (Run.slots C)) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 623) :
    let y := Arith.seat (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402)
    W.ρ t i 106400 < 48 ∧ rankT.eval (W.ρ t i) = y.1.val ∧ y.2 < C.sent k.j y.1 k.r (W.ρ t i 106400) ∧ Listed W (W.ρ t i 106400) y.1 y.2 (W.ρ t (i + 1) (ans 623 0)) ∧ ∃ r ∈ C.places k.j y.1 k.r (W.ρ t i 106400), W.ρ t (i + 1) (ans 623 0) = 6 * r.1 + r.2 + 1 := by
  intro y
  have hp0 := hp.mono (Nat.le_succ i)
  have H := (World.seated S hi.le hp0 (.inl (by omega))).toHere
  obtain ⟨h1, h2⟩ := World.seat623 S T hi hp0 hpc
  have h3 := Arith.seat_is (c := sentTo k C (W.ρ t i)) (fun q => by have := W.sent_all (W.ρ t i) q; omega) (World.level_row H)
  change _ = y.1.val at h1
  change _ = y.2 at h2
  change y.2 < sentTo k C (W.ρ t i) y.1 ∧ _ at h3
  have hs : y.2 < 17280 := by have := W.sent_all (W.ρ t i) y.1; have := h3.1; omega
  have he := H.exp.lt
  refine ⟨he, h1, h3.1, ?_⟩
  have hb := buf_at hi.le hp0 (by omega) (by rw [hpc]; decide)
  have N := W.nx (List.getElem?_eq_getElem hi)
  have ha := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 623 from hpc]; exact wait623.2)
  have e1 : addrT.eval (W.ρ t i) = C.buffer k.r k.r + At.slot (W.ρ t i 106400) y.1 y.2 := by
    rw [addrT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval] at h1 ⊢
    rw [h1, h2, hb]
    simp only [op_add, op_wide32, op_mad, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide)]
    exact World.word_adr (W.set.buf_low W.set.gpu).1 he y.1.isLt hs
  rw [e1] at ha
  have hby := W.set.bytes_buf t (q := k.r) (o := At.slot (W.ρ t i 106400) y.1 y.2) (w := 4) W.set.gpu (by have := y.1.isLt; unfold At.slot At.size; omega) (by decide) (by decide) (by unfold At.slot; omega)
  obtain ⟨r, n, cn, hr, h4, h5⟩ := World.poll_over hi hp ((congrArg line hpc).trans l623) (.tail _ (.head _)) ha hby (World.spin_valid (W := W) hi hp0 (by omega) ((congrArg line hpc).trans l623) (q := k.r) W.set.gpu (by decide) (by decide) (by have := y.1.isLt; unfold At.slot At.size; omega) (by unfold At.slot; omega) ha)
  let w : Fin 8 × Fin 48 × Fin 8 × Fin 17280 := (W.me, ⟨_, he⟩, y.1, ⟨y.2, hs⟩)
  have hrd : (W.X.letters (Run.slots C)).read w k.j r := by
    refine ⟨act_of hr (by simp [Exec.tcgen05, hr]), _, _, _, _, _, _, _, hr, ?_⟩
    rw [World.fp_own hr]; exact W.set.fp_buf W.set.gpu
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [iter623, Option.bind_some] at h4
    exact absurd h4 (by simp [TState.set, op_eq])
  have hrv : W.H.rv r = .num n := by simp [Exec.rv, Exec.acc?, hr]
  obtain ⟨z, hz, g1, a, g2, -, g3⟩ := Run.Posted.slot L V hrd (by rw [hrv]; exact fun h => hn0 (Val.num.inj h))
  have hzn : n = 6 * z.1 + z.2 + 1 := Val.num.inj (hrv.symm.trans g1)
  have hz1 : n < 2 ^ 32 := by
    have := (Run.slots_fit W.X).small (w := w) (j := k.j) (v := n) ⟨z, hz, hzn⟩
    exact this
  have h6 : W.ρ t (i + 1) (ans 623 0) = n := by
    have h7 := (W.way t).gave hi (k := 0) (r := 471) (by rw [show (W.st t i).pc = 623 from hpc, l623]; rfl) (by decide)
    rw [show (W.st t i).pc = 623 from hpc, h5] at h7
    rw [h7, show n % 2 ^ (8 * 4) = n from Nat.mod_eq_of_lt hz1, iter623]
    rfl
  have hl : Listed W (W.ρ t i 106400) y.1 y.2 n := ⟨⟨_, he⟩, y.1, ⟨y.2, hs⟩, a, rfl, rfl, rfl, g2, g3.trans hrv⟩
  rw [h6]
  exact ⟨hl, z, hz, hzn⟩

/-- **What a lane knows in its turn, behind 642**, by the turn's number: the row's rank `q` and its number `s` among those that `q` sends to the expert, and what row and place that is. -/
theorem known_at (S : Sums W) (T : CountsRead W) (L : W.X.Lone) (V : W.X.Posted (Run.slots C)) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 643 ≤ W.pc t i ∧ W.pc t i < 777) :
    ∃ e < 48, ∃ z < Nr e, ∃ (q : Fin 8) (s : Nat), W.ρ t i 105889 = cum Nr e + z ∧ W.place t i = Arith.spot Nr e z ∧ Arith.seat (fun q => C.sent k.j q k.r e) z = (q, s) ∧ rankT.eval (W.ρ t i) = q ∧ s < C.sent k.j q k.r e ∧
      Listed W e q s (W.ρ t i (ans 623 0)) ∧ ∃ r ∈ C.places k.j q k.r e, W.ρ t i (ans 623 0) = 6 * r.1 + r.2 + 1 := by
  obtain ⟨z, a1, a2, a3, -, a5⟩ := World.turn_place S hi hp (by omega)
  have a4 : W.ρ t i 106402 = cum Nr (W.ρ t i 106400) := (World.seated S hi.le hp (.inl (by omega))).exp.st
  obtain ⟨j, g1, g2, g3⟩ := turn_back (W := W) (p := 623) (by decide) (by decide) hi.le (by omega) h.2
  have hr : ∀ m, j ≤ m → m ≤ i → 623 ≤ W.pc t m ∧ W.pc t m < 777 := fun m h1 h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · have := g3 m h1 h2; omega
    · omega
  have keep : ∀ x : Term, heldT 623 777 x = true → x.eval (W.ρ t i) = x.eval (W.ρ t j) := fun x => hold_far (by decide) g1.le hi.le hr x
  have e1 : W.ρ t i 105889 = W.ρ t j 105889 := keep _ same623.1
  have e2 : W.ρ t i 106400 = W.ρ t j 106400 := keep _ same623.2.1
  have e3 : W.ρ t i 106402 = W.ρ t j 106402 := keep _ same623.2.2
  have e4 := keep _ turn_held.1
  have e5 : W.ρ t i (ans 623 0) = W.ρ t (j + 1) (ans 623 0) := hold_far (lo := 624) (hi := 777) (by decide) (show j + 1 ≤ i by omega) hi.le (fun m a b => g3 m (by omega) b) _ turn_held.2.1
  obtain ⟨-, b2, b3, b4, b5⟩ := word623 S T L V (t := t) (i := j) (by omega) (hp.mono (by omega)) g2
  have hz : W.ρ t j 105889 - W.ρ t j 106402 = z := by omega
  have hs : sentTo k C (W.ρ t j) = fun q : Fin 8 => C.sent k.j q k.r (W.ρ t i 106400) := by funext q; simp only [sentTo, e2]
  rw [hs, hz] at b2 b3 b4 b5
  rw [← e2] at b3 b4 b5
  rw [← e5] at b4 b5
  rw [← e4] at b2
  exact ⟨_, a2, z, a1, _, _, a3, a5, rfl, b2, b3, b4, b5⟩

theorem rows_most (h0 : Setup k C) {e : Nat} {r : Nat × Nat} (h : r ∈ C.places k.j q k.r e) : r.1 < 2048 ∧ r.2 < 6 ∧ C.expert k.j q r.1 r.2 = 48 * k.r + e := by
  simp only [Calls.places, Finset.mem_filter, Finset.mem_product, Finset.mem_range, h0.rows, Option.getD_some] at h
  have := h0.host.rows
  exact ⟨by omega, h.1.2, h.2⟩

theorem turns_known (S : Sums W) (T : CountsRead W) (L : W.X.Lone) (V : W.X.Posted (Run.slots C)) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 643 ≤ W.pc t i ∧ W.pc t i < 777) : ∃ q x c, Turns W t i q x c := by
  obtain ⟨e, he, z, hz, q, s, -, -, -, b2, -, -, r, hr, b5⟩ := known_at S T L V hi hp h
  obtain ⟨c1, c2, -⟩ := rows_most W.set hr
  exact ⟨q, r.1, r.2, b2, q.isLt, b5, c2, c1⟩

/-- **The lanes of a warp have one row in a turn.** -/
theorem turns_one (S : Sums W) (T : CountsRead W) (L : W.X.Lone) (V : W.X.Posted (Run.slots C)) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h1 : 643 ≤ W.pc t i ∧ W.pc t i < 777) (h2 : 643 ≤ W.pc u j ∧ W.pc u j < 777)
    (hm : Mate t u) (hn : cnt (W.st t) 777 i = cnt (W.st u) 777 j) (A : Turns W t i q x c) : Turns W u j q x c := by
  obtain ⟨e, he, z, hz, q1, s, a1, -, a3, b2, -, b4, -⟩ := known_at S T L V hi hp h1
  obtain ⟨e', he', z', hz', q2, s', a1', -, a3', b2', -, b4', -⟩ := known_at S T L V hj hq h2
  rw [World.num_is S hi hp (by omega), hm.1, hm.2, hn, ← World.num_is S hj hq (by omega), a1'] at a1
  obtain ⟨rfl, rfl⟩ := cum_one hz' hz a1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (a3.symm.trans a3')
  have := b4.one V b4'
  exact ⟨b2'.trans (b2.symm.trans A.rank), A.low, by rw [← this]; exact A.word, A.copy, A.row⟩

/-- **A row's place is in a tile of its expert's.** -/
theorem sits_expert (F : Finished W) {p : Nat} (A : Sits W false p q x c) :
    C.expert k.j q x c / 48 = k.r ∧ ∃ m < Arith.blk (rowsFor k C (C.expert k.j q x c % 48)), p / 192 = blocksTo k C (C.expert k.j q x c % 48) + m := by
  obtain ⟨t, i, h1, h2, h3, h4, h5, h6, h7⟩ : ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 776 ∧ W.place u i = p ∧ rankT.eval (W.ρ u i) = q ∧ W.ρ u i (ans 623 0) = 6 * x + c + 1 ∧ c < 6 := A
  obtain ⟨e, he, z, hz, q1, s, a1, a2, a3, b2, -, -, r, hr, b5⟩ := known_at F.totals.toSums F.totals.count F.lone F.slots h1 h2 (by omega)
  obtain ⟨c1, c2, c3⟩ := rows_most W.set hr
  obtain ⟨e1, e2⟩ : r.1 = x ∧ r.2 = c := by omega
  rw [e1, e2, ← b2, h5] at c3
  have e3 : C.expert k.j q x c / 48 = k.r := by omega
  have e4 : C.expert k.j q x c % 48 = e := by omega
  rw [e4]
  refine ⟨e3, z / Arith.per (Nr e), (Arith.row_in hz).1, ?_⟩
  rw [← h4, a2]; exact (Arith.spot_is hz).1
end Lachesis.MegaMoeEightGpus
