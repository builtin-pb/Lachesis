import Kernels.MegaMhc.Laid
import Kernels.MegaMhc.Copied
import Proofs.Kit.ByLocation

/-! # What is read of the shared array

What a use reads of a slot was put there for it: a copy's byte, or the word that a lane of Post stored (`Ways.filled_source`, `Ways.saved_source`, `Ways.sum_source`). And it is a number (`Ways.shared_fed`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem rising_all : (Tag.all.all fun t => (t.log.items.foldl (fun (n, b) it => (it.o + 1, b && Nat.ble n it.o)) (0, true)).2) = true := by decide +kernel

/-- **An offset has one item.** -/
theorem Tag.item_one {t : Tag} (h : t.ok = true) {it it' : Item} (hi : it ∈ t.log.items) (hi' : it' ∈ t.log.items) (e : it.o = it'.o) : it = it' := by
  have key : ∀ (l : List Item) (n : Nat) (b : Bool), (l.foldl (fun (n, b) it => (it.o + 1, b && Nat.ble n it.o)) (n, b)).2 = true → b = true ∧ (∀ a ∈ l, n ≤ a.o) ∧ l.Pairwise fun a b => a.o < b.o := by
    intro l
    induction l with
    | nil => intro n b h; exact ⟨h, nofun, .nil⟩
    | cons a l ih =>
      intro n b h
      obtain ⟨h1, h2, h3⟩ := ih _ _ h
      rw [Bool.and_eq_true, Nat.ble_eq] at h1
      refine ⟨h1.1, fun a' ha => ?_, .cons (fun a' ha => h2 a' ha) h3⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h1.2
      · have := h2 a' ha; omega
  obtain ⟨-, -, H⟩ := key _ _ _ (List.all_eq_true.1 rising_all t (Tag.mem_all t h))
  generalize t.log.items = l at hi hi' H
  induction H with
  | nil => cases hi
  | cons h _ ih =>
    rcases List.mem_cons.1 hi with rfl | m1 <;> rcases List.mem_cons.1 hi' with rfl | m2
    · rfl
    · have := h _ m2; omega
    · have := h _ m1; omega
    · exact ih m1 m2

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {κ : Fin S.launches.length} {c o : Nat} {e w a : X.E} {u u' : Threads S} {j j' : Nat} {x x' : Tag × Spot} {it it' : Item} {p p' : Place} {wr wr' : Bool}

/-- **An access has one use.** -/
theorem Use.one (U : W.Use a u j x it p wr) (U' : W.Use a u' j' x' it' p' wr') : u = u' ∧ j = j' ∧ x = x' ∧ it = it' ∧ p = p' ∧ wr = wr' := by
  obtain ⟨rfl, rfl, rfl, h⟩ := U.same U'
  obtain rfl := Tag.item_one (W.tag_ok u U.tag) U.item U'.item h
  exact ⟨rfl, rfl, rfl, rfl, Option.some.inj (U.place.symm.trans U'.place), Bool.eq_iff_iff.2 (U.writes.trans U'.writes.symm)⟩

/-! ## What is written there is a number -/

/-- An input's byte that is read is a number. -/
theorem input_num (W : Ways X) {b : Buf} (hin : b ∈ inputs) (hrf : X.H.rf w (hp ⟨S, κ⟩ b o) e) : ∃ n, X.H.wv w = .num n := by
  obtain ⟨ww, rr, lw, lr⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have ir := rr.not_init
  have hc : b ≠ .counters := by rintro rfl; simp [inputs] at hin
  have hi : X.H.IsInit w := by
    by_contra hi
    exact W.unwritten hi (.inr ww) lw (by simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hin; tauto) ww
  obtain ⟨l', v, he⟩ := id hi
  obtain rfl : l' = _ := by have : _ ∈ X.H.fp w := lw; simpa [Exec.fp, he, eq_comm] using this
  have hv := X.he.initial_value he
  have ho : o < b.bytes (Job.rows ⟨S, κ⟩) := by
    obtain ⟨u, j, x, it, p, wr, h1, U, H⟩ := W.heap ir (.inl rr) lr
    obtain rfl := h1.resolve_left hc
    rcases H with @⟨n, g, v, hg, hp, hv, rfl, ho⟩ | ⟨-, -, -, -, rfl, hv, ho⟩ | ⟨hb, -, -, hv, ho⟩ | ⟨-, -, hw, -, -⟩
    · have := (heap_range (W.fits u) (show (W.who u).At _ (x.1, x.2) from U.who) hg).2
      rw [W.rows_eq] at this; omega
    · change o < 12; split_ifs at ho <;> omega
    · exact at_bytes hb ho hv
    · subst hw; exact (W.unwritten ir (.inl rr) lr (by simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hin; tauto) (U.writes.1 rfl)).elim
  rw [show S.prog.init (hp ⟨S, κ⟩ b o) = _ from (X.setup κ).init_input hin ho] at hv
  exact ⟨_, by simp only [Exec.wv, he]; exact hv⟩

/-- **What a copy into the array writes is a number.** -/
theorem fill_num {b : Buf} (hin : b ∈ inputs) {o' q : Nat} {y : Box} (U : W.Use a u j x it (.fill b o' q y) true) {i0 : X.E} {b' : Access Loc X.E .unit} (h : X.H.ev a = .unit i0 b') (h0 : X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .bulkMb)) (hD : (∃ s, b'.op = .copy s) ∨ b'.op = .write .weak 0) : ∃ n, X.H.wv a = .num n := by
  rcases hD with ⟨s, hs⟩ | hs
  swap
  · exact ⟨0, by simp [Exec.wv, Exec.acc?, h, hs]⟩
  obtain ⟨r, hr, v, v', rfl⟩ := U.record
  obtain ⟨name, hinj, h2⟩ := X.named
  obtain ⟨t, n, k, m, r', b0, e1, e2, e3, e4, e5⟩ := Prog.unit_name h2 h
  obtain ⟨n', m', e6, e7, -⟩ := Prog.own_name h2 h0
  cases e6
  rw [e4] at e7; cases e7
  obtain rfl := Option.some.inj (hr.symm.trans e2)
  obtain ⟨us, e8, e9⟩ := Option.bind_eq_some_iff.1 e3
  have e8' := e8
  rcases k with _ | k <;> [skip; simp [tileRec] at e8]
  have hn : name s = .unit u (W.base u j + it.o) 0 0 := by
    have e10 := congrArg Access.op e5
    dsimp only at e10
    rw [hs] at e10
    simp only [tileRec, List.getElem?_cons_zero, Option.some.injEq] at e8
    subst e8
    have := List.mem_of_getElem? e9
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with (rfl | rfl | rfl) | h5
    · cases e10
    · injection e10
    · cases e10
    · split at h5
      · cases h5
      · rw [List.mem_singleton] at h5; subst h5; cases e10
  have h3 := h2 s
  rw [hn] at h3
  simp only [Prog.evAt, hr, Option.bind_some, tileRec, List.getElem?_cons_zero, List.cons_append, List.nil_append, Option.map_some, Option.some.injEq] at h3
  obtain ⟨i1, b2, k1, k2, k3⟩ : ∃ i1 b2, X.H.ev s = .unit i1 b2 ∧ b2.fp = ((List.range b.box).filterMap (b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d))).map (gl ⟨S, u.1⟩ b) ∧ b2.op.mapR name = (.read .weak (.feed .src) v : Op Nat .unit).mapR (Name.unit u (W.base u j + it.o) 0) := by
    cases hev : X.H.ev s with
    | unit i1 b2 =>
      rw [hev] at h3
      simp only [Event.mapE] at h3
      injection h3 with _ h3
      injection h3 with h3 h4
      exact ⟨i1, b2, rfl, h3.symm, h4.symm⟩
    | _ => rw [hev] at h3; cases h3
  have rs : X.H.Reads s := by
    simp only [Exec.Reads, Exec.acc?, k1]
    obtain ⟨fp, op⟩ := b2
    dsimp only at k3
    cases op <;> first | rfl | (cases k3; done)
  obtain ⟨n, hn⟩ := (X.ha.wf.rv_wf s rs).number fun w l hrf => by
    have ls := (X.ha.wf.rf_wf _ _ _ hrf).2.2.2
    rw [Exec.In, Exec.fp_unit k1, k2] at ls
    obtain ⟨l', h5, rfl⟩ := List.mem_map.1 ls
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 h5
    rw [byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem] at hrf
    obtain ⟨n, h⟩ := input_num W hin hrf
    rw [h]; rfl
  exact ⟨n, by rw [← hn]; simp [Exec.wv, Exec.acc?, h, hs]⟩

/-- **What is written to a slot is a number.** -/
theorem slot_num (B : W.Begun) (hw : X.H.Writes w) (hi : ¬X.H.IsInit w) (hl : X.H.In w (sm ⟨S, κ⟩ c o)) (ho : o < 226304) : ∃ n, X.H.wv w = .num n := by
  obtain ⟨t, j, x, it, p, wr, rfl, U, D, T⟩ := ranked B hi (.inr hw) hl ho
  cases T with
  | unit nw => exact (nw hw).elim
  | copy U' F _ key =>
    obtain ⟨b, o', q, y, hp⟩ := copy_fill o (rankOf (j + (W.who ⟨κ, t⟩).skip) x.1 p)
    obtain ⟨-, -, -, -, rfl, rfl⟩ := U.one U'
    rw [← key] at hp; dsimp only at hp; subst hp
    obtain ⟨i0, b', h1, h2, -, -, h5⟩ := F
    refine fill_num ?_ U' h1 h2 h5
    cases D with
    | residual _ _ hp | x _ _ hp | fn _ _ hp => cases hp; simp [inputs]
    | coef _ hb hp => cases hp; rcases hb with rfl | rfl | rfl <;> simp [inputs]
    | newResidual _ _ hp | y _ _ hp | mul _ _ hp | row _ _ hp | rowX _ _ hp | prePost _ _ _ hp | comb _ _ hp | sum _ _ hp | drain _ _ hp | lane _ _ hp | setBase _ hp | getBase _ hp | setTicket _ hp | ticket _ hp => cases hp
    | barrier _ h => omega
  | own h =>
    rename_i n k b _ _ _ _ _ _ _ _ _
    have num : ∀ {st : Bool} {n o1 : Nat} {ρ : Rel}, p = .sm st n o1 ρ → n ≠ 8 → o1 ≠ 226588 → ∃ n, X.H.wv w = .num n := fun hp h8 h88 => by
      subst hp
      obtain ⟨k', fp, op, h', P⟩ := U.own h8 h88 (.inr hw)
      rcases P with ⟨-, v, rfl⟩ | ⟨-, V, rfl⟩
      · simp [Exec.Writes, Exec.acc?, h', Op.writes] at hw
      · exact ⟨V, by simp [Exec.wv, Exec.acc?, h']⟩
    cases D with
    | residual _ _ hp | x _ _ hp | fn _ _ hp | coef _ _ hp | newResidual _ _ hp | y _ _ hp | mul _ _ hp =>
      subst hp
      obtain ⟨_, _, h', -⟩ := U.unit rfl (.inr hw) hl (np_sm X rfl)
      rw [h] at h'; cases h'
    | row _ _ hp hv ho' => exact num hp (by decide) (by omega)
    | rowX _ _ hp hv ho' => exact num hp (by decide) (by omega)
    | prePost _ hb _ hp => exact num hp (by decide) (by rcases hb with rfl | rfl <;> simp only [Buf.slots] <;> omega)
    | comb _ _ hp | sum _ _ hp | drain _ _ hp | lane _ _ hp => exact num hp (by decide) (by omega)
    | barrier _ h => omega
    | setBase _ _ _ _ h | getBase _ _ _ _ h | setTicket _ _ _ _ h | ticket _ _ _ _ h => omega

/-! ## Where a copy filled the slot -/

/-- Its rank, by its place. -/
theorem copyAt_inj {r r' : Nat} (ho : o < 225280) (h : r % (roundOf o).length = 0) (h' : r' % (roundOf o).length = 0) (e : copyAt o r = copyAt o r') : r = r' := by
  unfold roundOf at h h'
  unfold copyAt at e
  split at e
  · next c1 => simp only [c1, ite_true, Prod.mk.injEq] at h h' e; change r % 3 = 0 at h; change r' % 3 = 0 at h'; omega
  split at e
  · next c1 c2 => simp only [c1, c2, ite_true, ite_false, Prod.mk.injEq] at h h' e; change r % 3 = 0 at h; change r' % 3 = 0 at h'; omega
  split at e
  · next c1 c2 c3 =>
    simp only [c1, c2, c3, ite_true, ite_false] at h h' e; change r % 2 = 0 at h; change r' % 2 = 0 at h'
    obtain ⟨e1, -, e2⟩ := by simpa only [Prod.mk.injEq] using e
    injection e2 with _ _ _ e2
    injection e2 with e2
    omega
  · next c1 c2 c3 =>
    have e := (Prod.mk.inj e).1
    omega

/-- **The copy that a use of the next rank is to find is before it.** -/
theorem copy_before (B : W.Begun) {r : Nat} (ho : o < 225280) (hr : r % (roundOf o).length = 0) (h1 : u'.1 = κ ∧ u'.2.1.val = c) (hs : (copyAt o r).1 < (if o < 212992 then 7 else 6) + (W.who u').splits) (T : W.Taken κ c o e u' (r + 1)) :
    ∃ (a : X.E) (u : Threads S), u.1 = κ ∧ u.2.1.val = c ∧ W.Taken κ c o a u r ∧ X.H.Writes a ∧ ¬X.H.IsInit a ∧ X.H.In a (sm ⟨S, κ⟩ c o) ∧ a ≠ e ∧ X.H.Cause a e := by
  obtain ⟨Q, R⟩ : ∃ Q, W.Rank Q e u' (roundOf o) (r + 1) := by cases T with | copy _ _ _ _ _ R | unit _ _ R | own _ _ _ _ _ R => exact ⟨_, R⟩
  obtain ⟨a, u, j, y, it, p, U, u1, u2, el, key, wa, la⟩ := copy_there B ho hr h1.1 h1.2 hs R
  have ia : ¬X.H.IsInit a := by rintro ⟨_, _, h⟩; have := U.thread; simp [Exec.thOf, h] at this
  obtain ⟨v, m, k1, Ta⟩ := taken B ia (.inr wa) la (by omega)
  obtain ⟨b, o', q, a', hp⟩ := copy_fill o r
  rw [← key] at hp; dsimp only at hp; subst hp
  obtain ⟨i0, b', h3, -⟩ := U.unit rfl (.inr wa) la (np_sm X u1)
  have hm : m = r := by
    cases Ta with
    | unit nw => exact (nw wa).elim
    | own h => rw [h] at h3; cases h3
    | copy U' F el' key' _ _ _ st =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := U.one U'
      exact copyAt_inj ho st hr (key'.symm.trans key)
  subst hm
  have hae : a ≠ e := by
    rintro rfl
    have len : 1 < (roundOf o).length := by unfold roundOf; (repeat' split) <;> simp
    cases Ta with
    | unit nw => exact nw wa
    | own h => rw [h] at h3; cases h3
    | copy _ F _ _ _ _ _ st =>
      cases T with
      | unit nw => exact nw wa
      | own h => rw [h] at h3; cases h3
      | copy _ _ _ _ _ _ _ st' => have := Nat.add_mod m 1 (roundOf o).length; rw [st, st', Nat.mod_eq_of_lt len] at this; simp [Nat.mod_eq_of_lt len] at this
  exact ⟨a, v, k1.1, k1.2, Ta, wa, ia, la, hae, Ta.lt B T k1 h1 (by omega) hae (.inl wa) (Nat.lt_succ_self _)⟩

/-- What a read finds in its slot: the copy of rank `r`, before its own rank. -/
theorem Use.finds (U : W.Use e u j x it p false) (D : SharedUse (W.who u) x.1 p false o) (np : ∀ b o' a, p ≠ .save b o' a) (ho : o < 225280) :
    ∃ r, rankOf (j + (W.who u).skip) x.1 p = r + 1 ∧ r % (roundOf o).length = 0 ∧ (copyAt o r).1 < (if o < 212992 then 7 else 6) + (W.who u).splits := by
  have hw := U.who; unfold Who.At at hw
  have hL := (W.fits u).l
  have l3 : ∀ {k}, roundOf o = resC k → (roundOf o).length = 3 := fun h => by rw [h]; rfl
  cases D with
  | residual _ _ _ hw | x _ _ _ hw | fn _ _ _ hw | coef _ _ _ hw | sum _ _ _ hw | setBase _ _ hw | setTicket _ _ hw | ticket _ _ hw => cases hw
  | newResidual _ _ hp | y _ _ hp => exact (np _ _ _ hp).elim
  | barrier _ h => omega
  | getBase _ _ _ _ h => omega
  | drain _ _ _ _ _ h | lane _ _ _ _ _ h => omega
  | @row g q k r h c' v el ht hk hp hv ho' =>
    rw [ht] at hw ⊢
    obtain ⟨h1, h2, hg, -, -, s, hs, hj, -⟩ := hw
    simp only [Rel.at, laneRow] at ho'
    obtain ⟨-, -, -, -, e5⟩ := row_split (w := (W.who u).w) (r := 4 * k + r) (a := 2 * c' + g) hL hk.2.2.1 (by omega) hv (ho'.trans (by ring))
    refine ⟨3 * s, by simp only [rankOf]; omega, ?_, ?_⟩
    · unfold roundOf; rw [ite_eq_left (by omega)]; change 3 * s % 3 = 0; omega
    · unfold copyAt; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; dsimp only; omega
  | @rowX g q k h c' v el ht hk hp hv ho' =>
    rw [ht] at hw ⊢
    obtain ⟨h1, h2, hg, -, -, s, hs, hj, -⟩ := hw
    simp only [Rel.at, laneRow] at ho'
    obtain ⟨-, -, -, -, e5⟩ := row_split (w := (W.who u).w) (r := 16 + k) (a := 2 * c' + g) hL hk.2.1 (by omega) hv (ho'.trans (by ring))
    refine ⟨3 * s, by simp only [rankOf]; omega, ?_, ?_⟩
    · unfold roundOf; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; change 3 * s % 3 = 0; omega
    · unfold copyAt; rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; dsimp only; omega
  | @mul q k h i s' m j' acc ht hk hp _ hm' ho' =>
    rw [ht] at hw ⊢
    obtain ⟨-, -, -, s, hs, hj, -⟩ := hw
    have := put_in (b := .fn) (o := 163840 + 24576 * (k % 2) + 12288 * h) (v := 32 * i + 3072 * s' + 128 * m + j') (by change _ < 12288; omega)
    rw [← ho'] at this
    change _ ∧ o < _ + 12288 at this
    refine ⟨2 * (2 * s + k / 2), by simp only [rankOf]; omega, ?_, ?_⟩
    · unfold roundOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; change 2 * (2 * s + k / 2) % 2 = 0; omega
    · unfold copyAt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; dsimp only; omega
  | @prePost b g q h v el ht hb hh hp _ hv ho' =>
    rw [ht] at hw ⊢
    obtain ⟨-, -, -, -, s, hs, hj, hq, -⟩ := hw
    simp only [Rel.at, laneRow] at ho'
    obtain ⟨o1, o2, er, ec⟩ := coef_round (o := o) (z := q % 2) (hb.imp_right .inl) (by omega) (by rcases hb with rfl | rfl <;> simp only [Buf.slots, Buf.box] at ho' ⊢ <;> omega) (by rcases hb with rfl | rfl <;> simp only [Buf.slots, Buf.box] at ho' ⊢ <;> omega)
    refine ⟨2 * (s / 2), by simp only [rankOf]; omega, by rw [er]; change 2 * (s / 2) % 2 = 0; omega, by rw [ec, ite_eq_right (show ¬o < 212992 by omega)]; dsimp only; omega⟩
  | @comb g q h j' v el ht hh hp _ hv ho' =>
    rw [ht] at hw ⊢
    obtain ⟨-, -, -, -, s, hs, hj, hq, -⟩ := hw
    simp only [Rel.at, laneRow] at ho'
    have hx : (W.who u).l / 8 ^^^ j' < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)
    obtain ⟨o1, o2, er, ec⟩ := coef_round (b := .comb) (o := o) (z := q % 2) (.inr (.inr rfl)) (by omega) (by simp only [Buf.slots, Buf.box]; omega) (by simp only [Buf.slots, Buf.box]; omega)
    refine ⟨2 * (s / 2), by simp only [rankOf]; omega, by rw [er]; change 2 * (s / 2) % 2 = 0; omega, by rw [ec, ite_eq_right (show ¬o < 212992 by omega)]; dsimp only; omega⟩

/-! ## The rows of Post -/

/-- A word of a slot that a lane loads or stores. -/
def _root_.Lachesis.MegaMhc.Place.word : Place → Option (Bool × Nat)
  | .sm st 4 o (.row a) => if a < 8 then some (st, 16 * o + a) else none
  | .sm st 4 o .sum => some (st, 16 * o + 8)
  | _ => none
theorem word_inv {p : Place} {st : Bool} {o a : Nat} (h : p.word = some (st, 16 * o + a)) (ha : a ≤ 8) : p = .sm st 4 o (if a < 8 then .row a else .sum) := by
  unfold Place.word at h
  split at h
  · split at h
    · next st' o' a' h8 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [ite_eq_left (by omega)]; congr 1 <;> [omega; (congr 1; omega)]
    · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [ite_eq_right (by omega)]; congr 1; omega
  · cases h

/-- The place of a lane's access to the byte of a row. -/
def rowPlace (st : Bool) (o : Nat) : Place := .sm st 4 (8192 * (o / 8192) + 1024 * (o % 8192 / 128 % 64 / 8 % 2)) (.row (o % 128 / 16 ^^^ o % 8192 / 128 % 64 % 8))
theorem rowPlace_word (st : Bool) (o : Nat) : (rowPlace st o).word = some (st, 16 * (8192 * (o / 8192) + 1024 * (o % 8192 / 128 % 64 / 8 % 2)) + (o % 128 / 16 ^^^ o % 8192 / 128 % 64 % 8)) := by
  change (if _ ^^^ _ < 8 then _ else none) = _; rw [ite_eq_left (xor_lt8 (by omega) (by omega))]
/-- Its hidden block. -/
def rowBlock (o : Nat) : Nat := if o < 131072 then o / 32768 else (o - 131072) / 8192

theorem rowed {v : Who} (hL : v.l < 32) (hw : 4 ≤ v.w ∧ v.w < 12) {g q k : Nat} (hg : g = v.w / 4 - 1) {el : Bool} (D : SharedUse v (.postK g el q k) p wr o) (ho : o < 163840) : p = rowPlace wr o ∧ k = rowBlock o ∧ k < 4 := by
  have key : ∀ {r h c' n : Nat}, h < 2 → c' < 4 → n < 4 → o = 8192 * r + 1024 * h + (Rel.row (2 * c' + g)).at v.w v.l + n → rowPlace wr o = .sm wr 4 (8192 * r + 1024 * h) (.row (2 * c' + g)) ∧ o / 8192 = r := by
    intro r h c' n h1 h2 h3 e
    simp only [Rel.at, laneRow] at e
    obtain ⟨e1, e2, e3, e4, e5⟩ := row_split (w := v.w) (r := r) (a := 2 * c' + g) hL h1 (by omega) h3 e
    have e6 : o % 8192 / 128 % 64 / 8 % 2 = h := by
      clear e3
      have := xor_lt8 (a := v.l / 4) (b := 2 * c' + g) (by omega) (by omega)
      omega
    exact ⟨by unfold rowPlace; rw [e1, e3, e5, e6], e5⟩
  cases D with
  | residual ht | x ht | fn ht | newResidual ht | y ht | mul ht | prePost ht | comb ht | sum ht | drain ht | lane ht | setBase ht | getBase ht | setTicket ht => cases ht
  | ticket ht => rcases ht with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | coef ht => rcases ht with ⟨⟨_, h⟩, -⟩ | ⟨_, _, h, -⟩ <;> cases h
  | barrier _ h => omega
  | @row g' q' k' r h c' n el' ht hk hp hv ho' =>
    cases ht
    obtain ⟨e1, e2⟩ := key (r := 4 * k + r) hk.2.2.1 hk.2.2.2 hv (ho'.trans (by omega))
    exact ⟨by rw [e1, hp]; congr 1; omega, by unfold rowBlock; rw [ite_eq_left (by omega)]; omega, hk.1⟩
  | @rowX g' q' k' h c' n el' ht hk hp hv ho' =>
    cases ht
    obtain ⟨e1, e2⟩ := key (r := 16 + k) hk.2.1 hk.2.2 hv (ho'.trans (by omega))
    exact ⟨by rw [e1, hp]; congr 1; omega, by unfold rowBlock; rw [ite_eq_right (by omega)]; omega, hk.1⟩

set_option maxRecDepth 100000 in
private theorem words_all : (Tag.all.all fun t => match t with
    | .postK g _ _ k => let l := t.log.items.filterMap fun it => (it.place.bind Place.word).map (it.o, ·)
      (l.all fun a => l.all fun b => !Nat.beq a.2.2 b.2.2 || !b.2.1 || (bif a.2.1 then Nat.beq a.1 b.1 else Nat.blt a.1 b.1)) &&
        (List.range 2).all fun h => (List.range 4).all fun c => ((List.range 4).all fun r => l.any fun a => a.2.1 && Nat.beq a.2.2 (16 * (32768 * k + 8192 * r + 1024 * h) + (2 * c + g))) && l.any fun a => a.2.1 && Nat.beq a.2.2 (16 * (131072 + 8192 * k + 1024 * h) + (2 * c + g))
    | .postE g _ _ false _ => let l := t.log.items.filterMap fun it => (it.place.bind Place.word).map (it.o, ·)
      (l.all fun a => l.all fun b => !Nat.beq a.2.2 b.2.2 || !b.2.1 || (bif a.2.1 then Nat.beq a.1 b.1 else Nat.blt a.1 b.1)) &&
        (List.range 2).all fun h => (List.range 2).all fun n => l.any fun a => a.2.1 && Nat.beq a.2.2 (16 * (225280 + 512 * n + 256 * g + 32 * h) + 8)
    | _ => true) = true := by decide +kernel

/-- The items of a leg of Post at one word: one stores, and those that load come before it. -/
theorem word_order {t : Tag} (ht : (∃ g el q k, t = .postK g el q k) ∨ ∃ g el q l, t = .postE g el q false l) (h : t.ok = true) (hi : it ∈ t.log.items) (hi' : it' ∈ t.log.items) {st : Bool} {n : Nat} (h1 : it.place.bind Place.word = some (st, n)) (h2 : it'.place.bind Place.word = some (true, n)) : if st then it = it' else it.o < it'.o := by
  have H := List.all_eq_true.1 words_all t (Tag.mem_all t h)
  have m1 : (it.o, st, n) ∈ t.log.items.filterMap fun it => (it.place.bind Place.word).map (it.o, ·) := List.mem_filterMap.2 ⟨it, hi, by rw [h1]; rfl⟩
  have m2 : (it'.o, true, n) ∈ t.log.items.filterMap fun it => (it.place.bind Place.word).map (it.o, ·) := List.mem_filterMap.2 ⟨it', hi', by rw [h2]; rfl⟩
  have fin : (!Nat.beq n n || !true || (bif st then Nat.beq it.o it'.o else Nat.blt it.o it'.o)) = true → if st then it = it' else it.o < it'.o := fun h => by
    cases st
    · simpa using h
    · exact Tag.item_one ‹_› hi hi' (by simpa using h)
  rcases ht with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact fin (List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 H).1 _ m1) _ m2)

theorem round_len (o : Nat) : (roundOf o).length = if o < 163840 then 3 else 2 := by unfold roundOf; (repeat' split) <;> first | rfl | omega

/-- The step of a thread's own use. -/
theorem Use.pos (U : W.Use e u j x it p wr) {n k : Nat} {z : Ev Loc} (h : X.H.ev e = .own u (u, n) k z) : n = W.base u j + it.o := by
  rcases U.step with ⟨_, _, h'⟩ | ⟨_, _, _, h', -⟩ <;> rw [h] at h' <;> cases h'; rfl

/-- **A use of a row by its lane** is of the byte's hidden block, in the split that its rank says. -/
theorem Use.row_leg (U : W.Use e u j x it p wr) (D : SharedUse (W.who u) x.1 p wr o) (ho : o < 163840) (hr : rankOf (j + (W.who u).skip) x.1 p % 3 = 1) :
    ∃ g el q s, x.1 = .postK g el q (rowBlock o) ∧ j + (W.who u).skip = 7 + (6 * s + 1 + rowBlock o) ∧ s < (W.who u).splits ∧ p = rowPlace wr o ∧ rankOf (j + (W.who u).skip) x.1 p = 3 * s + 1 ∧ 4 ≤ (W.who u).w ∧ (W.who u).w < 12 := by
  have row : ∀ {g el q k}, x.1 = .postK g el q k → ∃ g el q s, x.1 = .postK g el q (rowBlock o) ∧ j + (W.who u).skip = 7 + (6 * s + 1 + rowBlock o) ∧ s < (W.who u).splits ∧ p = rowPlace wr o ∧ rankOf (j + (W.who u).skip) x.1 p = 3 * s + 1 ∧ 4 ≤ (W.who u).w ∧ (W.who u).w < 12 := by
    intro g el q k ht
    have hw := U.who; unfold Who.At at hw
    rw [ht] at hw D ⊢
    obtain ⟨h1, h2, hg, -, hk, s, hs, hj, -⟩ := hw
    obtain ⟨e1, e2, e3⟩ := rowed (W.fits u).l ⟨h1, h2⟩ hg D ho
    subst e2
    exact ⟨g, el, q, s, rfl, by omega, hs, e1, by simp only [rankOf]; omega, h1, h2⟩
  cases D with
  | row ht | rowX ht => exact row ht
  | residual ht | x ht => rw [ht] at hr; simp only [rankOf] at hr; omega
  | newResidual ht _ hp | y ht _ hp => rw [ht, hp] at hr; simp only [rankOf] at hr; omega
  | fn _ _ _ _ hv ho' => have := (put_in (b := .fn) hv).1.trans_eq ho'.symm; omega
  | coef _ hb _ _ hv ho' => have := (put_in hv).1.trans_eq ho'.symm; rcases hb with rfl | rfl | rfl <;> simp only [Buf.slots] at this <;> omega
  | @mul q k h i s m j' _ _ hk _ _ hm' ho' => have := (put_in (b := .fn) (o := 163840 + 24576 * (k % 2) + 12288 * h) (v := 32 * i + 3072 * s + 128 * m + j') (by change _ < 12288; omega)).1; rw [← ho'] at this; omega
  | prePost _ hb _ _ _ _ ho' => rcases hb with rfl | rfl <;> simp only [Buf.slots] at ho' <;> omega
  | comb _ _ _ _ _ ho' | sum _ _ _ _ _ ho' | drain _ _ _ _ _ ho' | lane _ _ _ _ _ ho' => omega
  | barrier _ h => omega
  | setBase _ _ _ _ h | getBase _ _ _ _ h | setTicket _ _ _ _ h | ticket _ _ _ _ h => omega

/-- A lane's use of a row or of a sum is its own access, by the lane whose word it is. -/
theorem Taken.laned {r : Nat} (T : W.Taken κ c o e u r) (h : o < 163840 ∧ r % 3 = 1 ∨ 225280 ≤ o ∧ X.H.Writes e) :
    ((W.who u).w, (W.who u).l) = laneFor o ∧ ∃ n k b, X.H.ev e = .own u (u, n) k (.acc b) ∧ X.H.tcgen05 e = false ∧ X.Inside κ c e ∧ X.H.proxy e = .generic := by
  have len : o < 163840 → (roundOf o).length = 3 := fun h => by rw [round_len, ite_eq_left h]
  cases T with
  | copy _ _ _ _ _ _ _ st => rcases h with ⟨h1, h2⟩ | h <;> [(rw [len h1] at st; omega); omega]
  | unit nw _ _ _ _ st => rcases h with ⟨h1, h2⟩ | h <;> [(rw [len h1] at st; omega); omega]
  | own h' _ tc I g _ _ _ ln => exact ⟨(ln (h.imp (·.1) (·.2))).resolve_left (by omega), _, _, _, h', tc, I, g⟩

/-- **What a use reads of a slot that a copy fills, the copy of its round has put there**: `copyAt` says by which leg, warp and place, for the rank before the reader's. -/
theorem filled_source (B : W.Begun) (U : W.Use e u' j x it p false) (np : ∀ b o' a, p ≠ .save b o' a) (ho : o < 225280) (hrf : X.H.rf w (sm ⟨S, κ⟩ c o) e) :
    u'.1 = κ ∧ u'.2.1.val = c ∧ ∃ (v : Threads S) (j' : Nat) (y : Tag × Spot) (it' : Item) (p' : Place), v.1 = κ ∧ v.2.1.val = c ∧ (W.who v).el = true ∧ W.Use w v j' y it' p' true ∧ (j' + (W.who v).skip, (W.who v).w, p') = copyAt o (rankOf (j + (W.who u').skip) x.1 p - 1) := by
  obtain ⟨ww, re, lw, le⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have ie := re.not_init
  have nwe : ¬X.H.Writes e := fun h => Bool.false_ne_true (U.writes.2 h)
  obtain ⟨t, j1, x1, it1, p1, wr1, hc, U1, D, T⟩ := ranked B ie (.inl re) le (by omega)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := U.one U1
  refine ⟨rfl, hc, ?_⟩
  obtain ⟨r, hr, st, hs⟩ := U.finds D np ho
  rw [hr] at T ⊢
  rw [Nat.add_sub_cancel]
  obtain ⟨a, u, u1, u2, Ta, wa, ia, la, hae, -⟩ := copy_before B ho st ⟨rfl, hc⟩ hs T
  have done : ∀ {v : Threads S}, v.1 = κ ∧ v.2.1.val = c → W.Taken κ c o w v r → ∃ (v : Threads S) (j' : Nat) (y : Tag × Spot) (it' : Item) (p' : Place), v.1 = κ ∧ v.2.1.val = c ∧ (W.who v).el = true ∧ W.Use w v j' y it' p' true ∧ (j' + (W.who v).skip, (W.who v).w, p') = copyAt o r := by
    intro v hv Tw
    cases Tw with
    | copy U' _ el key => exact ⟨v, _, _, _, _, hv.1, hv.2, el, U', key⟩
    | unit nw => exact (nw ww).elim
    | own _ _ _ _ _ _ _ _ _ st' =>
      exfalso
      rw [round_len] at st
      by_cases h : o < 163840
      · rw [ite_eq_left h] at st st'; omega
      · rw [ite_eq_right h, ite_eq_left ho] at st'; exact st'.2 ww
  rcases shared_source B (by omega) hrf ⟨rfl, hc⟩ T wa la hae ⟨u1, u2⟩ Ta (Nat.lt_succ_self _) with rfl | ⟨iw, H⟩
  · exact done ⟨u1, u2⟩ Ta
  obtain ⟨t2, j2, x2, it2, p2, wr2, hc2, U2, D2, T2⟩ := ranked B iw (.inr ww) lw (by omega)
  have hwe : w ≠ e := by rintro rfl; exact nwe ww
  obtain ⟨h1, h2⟩ := H ⟨rfl, hc2⟩ T2
  have h2 := h2 hwe
  by_cases h3 : rankOf (j2 + (W.who ⟨κ, t2⟩).skip) x2.1 p2 = r
  · exact done ⟨rfl, hc2⟩ (h3 ▸ T2)
  exfalso
  have h3 : rankOf (j2 + (W.who ⟨κ, t2⟩).skip) x2.1 p2 = r + 1 := by omega
  obtain rfl := U2.writes.2 ww
  rw [h3] at T2
  -- the lane's own store of the word, after its load
  have h4 : o < 163840 := by
    by_contra h4
    have l2 : (roundOf o).length = 2 := by rw [round_len, ite_eq_right h4]
    cases T2 with
    | copy _ _ _ _ _ _ _ st' => rw [l2] at st st'; omega
    | unit nw => exact nw ww
    | own _ _ _ _ _ _ _ _ _ st' => rw [ite_eq_right h4, ite_eq_left ho] at st'; exact st'.2 ww
  have l3 : r % 3 = 0 := by rw [round_len, ite_eq_left h4] at st; exact st
  obtain ⟨n1, i1, k1, b1, e1, tc1, I1, g1⟩ := T.laned (.inl ⟨h4, by omega⟩)
  obtain ⟨n2, i2, k2, b2, e2, tc2, I2, g2⟩ := T2.laned (.inl ⟨h4, by omega⟩)
  have hu := n1.trans n2.symm
  rw [Prod.mk.injEq] at hu
  obtain rfl : t = t2 := by have := who_one (W := W) (u := ⟨κ, t⟩) (u' := ⟨κ, t2⟩) rfl (hc.trans hc2.symm) hu.1 hu.2; cases this; rfl
  obtain ⟨g, el, q, s, x1, j1, -, hp1, r1, -⟩ := U.row_leg D h4 (by omega)
  obtain ⟨_, _, _, s', -, j2', -, hp2, r2, -⟩ := U2.row_leg D2 h4 (by omega)
  obtain rfl : j = j2 := by omega
  obtain rfl := Option.some.inj (U.tag.symm.trans U2.tag)
  have hlt := word_order (.inl ⟨_, _, _, _, x1⟩) (W.tag_ok _ U.tag) U.item U2.item (st := false) (n := _) (by rw [U.place, hp1]; exact rowPlace_word _ _) (by rw [U2.place, hp2]; exact rowPlace_word _ _)
  simp only [Bool.false_eq_true, ite_false] at hlt
  have p1 := U.pos e1; have p2 := U2.pos e2
  exact X.ha.not_cause_rf hrf (BaseCause.cause (Exec.BasePath.reach (Run.path e1 e2 (.inl (by omega)) (.inl tc1) (.inl tc2))) (Ne.symm hwe) g1 g2 (I1.addr.trans I2.addr.symm))

/-! ## Where a lane stored the word -/

theorem row_glue (o g : Nat) : 8192 * (o / 8192) + 1024 * (o % 8192 / 128 % 64 / 8 % 2) + (128 * (16 * ((4 + 4 * g + o % 8192 / 128 % 64 / 16) % 4) + o % 8192 / 128 % 64 % 8) + 16 * (o % 128 / 16) + 4 * ((4 * (o % 8192 / 128 % 64 % 8) + o % 16 / 4) % 4)) + o % 4 = o := by
  obtain ⟨R, hR⟩ : ∃ R, o % 8192 / 128 % 64 = R := ⟨_, rfl⟩
  have h1 : o = 8192 * (o / 8192) + 128 * R + o % 128 := by omega
  have h2 : R < 64 := by omega
  have h3 : o % 128 = 16 * (o % 128 / 16) + 4 * (o % 16 / 4) + o % 4 := by omega
  have h4 : R = 8 * (R / 8 % 2) + 16 * ((4 + 4 * g + R / 16) % 4) + R % 8 := by clear h1 h3 hR; omega
  have h5 : (4 * (R % 8) + o % 16 / 4) % 4 = o % 16 / 4 := by clear h1 h3 hR h4; omega
  rw [hR, h5]
  clear hR h5
  generalize (4 + 4 * g + R / 16) % 4 = A at *; generalize o / 8192 = B at *; generalize o % 128 / 16 = C at *; generalize o % 16 / 4 = D at *; generalize R / 8 % 2 = E at *; generalize R % 8 = F at *
  omega

/-- The place of the store of a row's sum. -/
def sumPlace (o : Nat) : Place := .sm true 4 (225280 + 512 * ((o - 225280) / 512) + 256 * ((o - 225280) / 256 % 2) + 32 * ((o - 225280) % 256 / 4 / 8 % 2)) .sum

/-- **The store of a row's word is there**, for who has waited for the split's lanes to be done with the hidden block. -/
theorem row_there (B : W.Begun) {s : Nat} (ho : o < 163840) (hs : s < (W.who u').splits) {Q : X.E → Prop} (R : W.Rank Q e u' (resC (rowBlock o)) (3 * s + 2)) :
    ∃ (a : X.E) (v : Threads S) (j : Nat) (y : Tag × Spot) (it : Item), v.1 = u'.1 ∧ v.2.1.val = u'.2.1.val ∧ W.Use a v j y it (rowPlace true o) true ∧ ((W.who v).w, (W.who v).l) = laneFor o ∧ j + (W.who v).skip = 7 + (6 * s + 1 + rowBlock o) ∧ (∃ g el q, y.1 = .postK g el q (rowBlock o)) ∧ X.H.Writes a ∧ X.H.In a (sm ⟨S, u'.1⟩ u'.2.1 o) := by
  obtain ⟨k, hk, ek⟩ : ∃ k < 4, rowBlock o = k := ⟨_, by unfold rowBlock; split <;> omega, rfl⟩
  rw [ek] at R ⊢
  obtain ⟨m, hm, em⟩ : ∃ m < 8, o % 128 / 16 ^^^ o % 8192 / 128 % 64 % 8 = m := ⟨_, xor_lt8 (by omega) (by omega), rfl⟩
  obtain ⟨h, hh, eh⟩ : ∃ h < 2, o % 8192 / 128 % 64 / 8 % 2 = h := ⟨_, by omega, rfl⟩
  have el0 : laneFor o = (4 + 4 * (m % 2) + o % 8192 / 128 % 64 / 16, 4 * (o % 8192 / 128 % 64 % 8) + o % 16 / 4) := by unfold laneFor; rw [ite_eq_left ho]; dsimp only; rw [em]
  obtain ⟨v, v1, v2, v3, v4⟩ := W.thread_at u'.1 (b := u'.2.1.val) (w := 4 + 4 * (m % 2) + o % 8192 / 128 % 64 / 16) (l := 4 * (o % 8192 / 128 % 64 % 8) + o % 16 / 4) (lt_of_lt_of_eq u'.2.1.isLt (X.setup u'.1).nctas) (by omega) (by omega)
  have v2 : v.2.1.val = u'.2.1.val := (W.isB v).symm.trans v2
  have hsp := splits_eq (W := W) (u := v) (v := u') v1 v2
  have hsk := W.skip_le v
  have ht : 6 * s + 1 + k < (W.who v).turns := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  obtain ⟨j, hj⟩ : ∃ j, j + (W.who v).skip = 7 + (6 * s + 1 + k) := ⟨7 + (6 * s + 1 + k) - (W.who v).skip, by omega⟩
  have hx : W.tag v j = some ((W.who v).turn (6 * s + 1 + k)) := by change (W.who v).sched _ = _; rw [hj, Who.sched_turn ht]
  obtain ⟨el, q, hx1⟩ : ∃ el q, ((W.who v).turn (6 * s + 1 + k)).1 = .postK (m % 2) el q k := by
    unfold Who.turn
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), v3, show (6 * s + 1 + k) % 6 - 1 = k by omega, show (4 + 4 * (m % 2) + o % 8192 / 128 % 64 / 16) / 4 - 1 = m % 2 by omega]
    exact ⟨_, _, rfl⟩
  generalize (W.who v).turn (6 * s + 1 + k) = y at hx hx1
  have hok := W.tag_ok v hx
  -- its item
  obtain ⟨it, hit, hp⟩ : ∃ it ∈ y.1.log.items, it.place = some (rowPlace true o) := by
    have H := List.all_eq_true.1 words_all _ (Tag.mem_all _ hok)
    rw [hx1] at H
    have H := List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 H).2 h (List.mem_range.2 hh)) (m / 2) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true] at H
    have fin : ∀ {n : Nat}, n = 16 * (8192 * (o / 8192) + 1024 * h) + m → ((Tag.postK (m % 2) el q k).log.items.filterMap fun it => (it.place.bind Place.word).map (it.o, ·)).any (fun a => a.2.1 && Nat.beq a.2.2 n) = true → ∃ it ∈ y.1.log.items, it.place = some (rowPlace true o) := by
      rintro n rfl H
      obtain ⟨⟨o1, st, n⟩, ha, hb⟩ := List.any_eq_true.1 H
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨it, hit, h1⟩ := List.mem_filterMap.1 ha
      obtain ⟨z, h2, h3⟩ := Option.map_eq_some_iff.1 h1
      cases h3
      obtain ⟨p, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
      refine ⟨it, by rw [hx1]; exact hit, ?_⟩
      rw [h4, word_inv h5 (by omega), ite_eq_left hm]; unfold rowPlace; rw [em, eh]
    unfold rowBlock at ek
    by_cases h1 : o < 131072
    · rw [ite_eq_left h1] at ek
      exact fin (by omega) (List.all_eq_true.1 H.1 (o / 8192 % 4) (List.mem_range.2 (by omega)))
    · rw [ite_eq_right h1] at ek
      exact fin (by omega) H.2
  have hn := within_at hok hit hp
  have hL := lined_at hok
  rw [hx1] at hn hL
  unfold rowPlace at hn
  simp only [within, lined, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hn hL
  have E := fun (h l : Bool) => (ep_postK (w := (W.who v).w) (el := true) (h := h) (l := l) (c := (6 * s + 1 + k) % 24) (by omega) (by omega) (by omega) (by omega)).2.1
  rw [show (6 * s + 1 + k) % 24 % 6 - 1 = k by omega, show (6 * s + 1 + k) % 24 / 6 = s % 4 by omega, show (W.who v).w / 4 - 1 = m % 2 by omega] at E
  have L := lane_there B hx hj ht (by omega) (by omega) hit (o := 8192 * (o / 8192) + 1024 * (o % 8192 / 128 % 64 / 8 % 2)) hp (by omega) (by rw [hx1]; exact hL.1.1) (by rw [hx1]; exact hn.2.le) (oo := fun _ => 749 + 2 * (m % 2)) (fun h => E h _) (no_commit_ok.1 k hk).2 (fun h => by rw [hx1]; change 734 + 2 * (m % 2) < _; omega)
  obtain ⟨i0, g1, g2, g3⟩ := R.gets (P := fun _ => _) (fun _ _ h _ => h) (by omega) (by
    unfold Stage
    change W.Reaches _ u' ([resE k, resF k, resR k].getD ((3 * s + 2) % 3) 0) ((3 * s + 2 - 1) / 3)
    rw [show (3 * s + 2) % 3 = 2 by omega]
    exact (L.mono (by omega)).into v1.symm v2.symm)
  have eb : 8192 * (o / 8192) + 1024 * (o % 8192 / 128 % 64 / 8 % 2) + (Rel.row (o % 128 / 16 ^^^ o % 8192 / 128 % 64 % 8)).at (W.who v).w (W.who v).l + o % 4 = o := by
    simp only [Rel.at, laneRow]
    rw [v3, v4, show (4 * (o % 8192 / 128 % 64 % 8) + o % 16 / 4) / 4 = o % 8192 / 128 % 64 % 8 by omega, Nat.xor_comm (o % 128 / 16), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact row_glue _ _
  obtain ⟨a, Ua, wa, la⟩ := lane_stored hx hit hp (by omega) (by omega) g1 g2 g3 (n := o % 4) (by omega)
  rw [eb] at la
  refine ⟨a, v, j, y, it, v1, v2, Ua, by rw [v3, v4, el0], hj, ⟨_, _, _, hx1⟩, wa, ?_⟩
  rw [show sm ⟨S, u'.1⟩ u'.2.1 o = sm ⟨S, v.1⟩ v.2.1 o by rw [v2, v1]]; exact la

/-- **And that of a row's sum**, for who has waited for the split's sums. -/
theorem sum_there (B : W.Begun) {s : Nat} (h0 : 225280 ≤ o) (ho : o < 226304) (hs : s < (W.who u').splits) {Q : X.E → Prop} (R : W.Rank Q e u' sumC (2 * s + 1)) :
    ∃ (a : X.E) (v : Threads S) (j : Nat) (y : Tag × Spot) (it : Item), v.1 = u'.1 ∧ v.2.1.val = u'.2.1.val ∧ W.Use a v j y it (sumPlace o) true ∧ ((W.who v).w, (W.who v).l) = laneFor o ∧ j + (W.who v).skip = 7 + (6 * s + 5) ∧ (∃ g el q l, y.1 = .postE g el q false l) ∧ X.H.Writes a ∧ X.H.In a (sm ⟨S, u'.1⟩ u'.2.1 o) := by
  obtain ⟨r, hr, er⟩ : ∃ r < 64, (o - 225280) % 256 / 4 = r := ⟨_, by omega, rfl⟩
  obtain ⟨g, hg, eg⟩ : ∃ g < 2, (o - 225280) / 256 % 2 = g := ⟨_, by omega, rfl⟩
  obtain ⟨n, hn2, en⟩ : ∃ n < 2, (o - 225280) / 512 = n := ⟨_, by omega, rfl⟩
  have el0 : laneFor o = (4 + 4 * g + r / 16, 4 * (r % 8)) := by unfold laneFor; rw [ite_eq_right (by omega)]; dsimp only; rw [er, eg]
  obtain ⟨v, v1, v2, v3, v4⟩ := W.thread_at u'.1 (b := u'.2.1.val) (w := 4 + 4 * g + r / 16) (l := 4 * (r % 8)) (lt_of_lt_of_eq u'.2.1.isLt (X.setup u'.1).nctas) (by omega) (by omega)
  have v2 : v.2.1.val = u'.2.1.val := (W.isB v).symm.trans v2
  have hsp := splits_eq (W := W) (u := v) (v := u') v1 v2
  have hsk := W.skip_le v
  have ht : 6 * s + 5 < (W.who v).turns := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  obtain ⟨j, hj⟩ : ∃ j, j + (W.who v).skip = 7 + (6 * s + 5) := ⟨7 + (6 * s + 5) - (W.who v).skip, by omega⟩
  have hx : W.tag v j = some ((W.who v).turn (6 * s + 5)) := by change (W.who v).sched _ = _; rw [hj, Who.sched_turn ht]
  obtain ⟨el, q, l, hx1⟩ : ∃ el q l, ((W.who v).turn (6 * s + 5)).1 = .postE g el q false l := by
    unfold Who.turn
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), v3, v4, show (4 + 4 * g + r / 16) / 4 - 1 = g by omega, show decide (4 * (r % 8) % 4 ≠ 0) = false by simp]
    exact ⟨_, _, _, rfl⟩
  generalize (W.who v).turn (6 * s + 5) = y at hx hx1
  have hok := W.tag_ok v hx
  obtain ⟨it, hit, hp⟩ : ∃ it ∈ y.1.log.items, it.place = some (sumPlace o) := by
    have H := List.all_eq_true.1 words_all _ (Tag.mem_all _ hok)
    rw [hx1] at H
    have H := List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 H).2 (r / 8 % 2) (List.mem_range.2 (by omega))) n (List.mem_range.2 hn2)
    obtain ⟨⟨o1, st, n'⟩, ha, hb⟩ := List.any_eq_true.1 H
    simp only [Bool.and_eq_true, Nat.beq_eq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨it, hit, h1⟩ := List.mem_filterMap.1 ha
    obtain ⟨z, h2, h3⟩ := Option.map_eq_some_iff.1 h1
    cases h3
    obtain ⟨p, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
    refine ⟨it, by rw [hx1]; exact hit, ?_⟩
    rw [h4, word_inv h5 le_rfl, ite_eq_right (by decide)]; unfold sumPlace; rw [er, eg, en]
  have hn := within_at hok hit hp
  have hL := lined_at hok
  rw [hx1] at hn hL
  unfold sumPlace at hn
  simp only [within, lined, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hn hL
  have E := fun (h l : Bool) => (ep_postE (w := (W.who v).w) (el := true) (h := h) (l := l) (c := (6 * s + 5) % 24) (by omega) (by omega) (by omega)).2
  rw [show (6 * s + 5) % 24 / 6 = s % 4 by omega] at E
  have L := lane_there B hx hj ht (by omega) (by omega) hit (o := 225280 + 512 * ((o - 225280) / 512) + 256 * ((o - 225280) / 256 % 2) + 32 * ((o - 225280) % 256 / 4 / 8 % 2)) hp (by omega) (by rw [hx1]; exact hL) (by rw [hx1]; exact hn.2.le) (oo := fun h => if h then 39 else 50) (fun h => E h _) (by decide) (fun h => by rw [hx1]; change (if h then 28 else 39) < if h then 39 else 50; cases h <;> simp)
  obtain ⟨i0, g1, g2, g3⟩ := R.gets (P := fun _ => _) (fun _ _ h _ => h) (by omega) (by
    unfold Stage
    change W.Reaches _ u' ([sumE, sumF].getD ((2 * s + 1) % 2) 0) ((2 * s + 1 - 1) / 2)
    rw [show (2 * s + 1) % 2 = 1 by omega]
    exact (L.mono (by omega)).into v1.symm v2.symm)
  have eb : 225280 + 512 * ((o - 225280) / 512) + 256 * ((o - 225280) / 256 % 2) + 32 * ((o - 225280) % 256 / 4 / 8 % 2) + Rel.sum.at (W.who v).w (W.who v).l + o % 4 = o := by
    simp only [Rel.at, laneRow]
    rw [v3, v4]
    clear E L; omega
  obtain ⟨a, Ua, wa, la⟩ := lane_stored hx hit hp (by omega) (by omega) g1 g2 g3 (n := o % 4) (by omega)
  rw [eb] at la
  refine ⟨a, v, j, y, it, v1, v2, Ua, by rw [v3, v4, el0], hj, ⟨_, _, _, _, hx1⟩, wa, ?_⟩
  rw [show sm ⟨S, u'.1⟩ u'.2.1 o = sm ⟨S, v.1⟩ v.2.1 o by rw [v2, v1]]; exact la

theorem Taken.ranks {r : Nat} (T : W.Taken κ c o e u r) : ∃ Q, W.Rank Q e u (roundOf o) r := by cases T with | copy _ _ _ _ _ R | unit _ _ R | own _ _ _ _ _ R => exact ⟨_, R⟩

theorem put_top {b : Buf} {o1 v : Nat} (hv : v < b.box) (h : o = put b o1 v) : o < o1 + b.box := h ▸ (put_in hv).2

variable (W) in
/-- `a` is a write of the byte, of rank `n`. -/
def Wrote (κ : Fin S.launches.length) (c o : Nat) (a : X.E) (n : Nat) : Prop :=
  X.H.Writes a ∧ ¬X.H.IsInit a ∧ X.H.In a (sm ⟨S, κ⟩ c o) ∧ ∃ (v : Threads S) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place), (v.1 = κ ∧ v.2.1.val = c) ∧ W.Use a v j x it p true ∧ SharedUse (W.who v) x.1 p true o ∧ W.Taken κ c o a v n ∧ rankOf (j + (W.who v).skip) x.1 p = n

theorem Use.wrote (B : W.Begun) (U : W.Use a u j x it p true) (h : u.1 = κ ∧ u.2.1.val = c) (wa : X.H.Writes a) (la : X.H.In a (sm ⟨S, κ⟩ c o)) (ho : o < 226304) : W.Wrote κ c o a (rankOf (j + (W.who u).skip) x.1 p) := by
  have ia : ¬X.H.IsInit a := by rintro ⟨_, _, h⟩; have := U.thread; simp [Exec.thOf, h] at this
  obtain ⟨t, j', x', it', p', wr', hc, U', D, T⟩ := ranked B ia (.inr wa) la ho
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := U.one U'
  exact ⟨wa, ia, la, _, _, _, _, _, h, U, D, T, rfl⟩

/-- What a use reads that follows a write of rank `n`, if nothing writes at the ranks from there to its own, has rank `n`. -/
theorem prior_source (B : W.Begun) (ho : o < 226304) (hrf : X.H.rf w (sm ⟨S, κ⟩ c o) e) {n r' : Nat} (h2 : u'.1 = κ ∧ u'.2.1.val = c) (he : W.Taken κ c o e u' r') (nwe : ¬X.H.Writes e) (ha : W.Wrote κ c o a n) (hn : n < r')
    (no : ∀ {v m}, n < m → m ≤ r' → W.Taken κ c o w v m → False) : W.Wrote κ c o w n := by
  obtain ⟨ww, -, lw, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have ha' := ha
  obtain ⟨wa, ia, la, u, j, x, it, p, h1, U, D, T, hr⟩ := ha
  have hae : a ≠ e := by rintro rfl; exact nwe wa
  have hwe : w ≠ e := by rintro rfl; exact nwe ww
  rcases shared_source B ho hrf h2 he wa la hae h1 T hn with rfl | ⟨iw, H⟩
  · exact ha'
  obtain ⟨t, j', x', it', p', wr, hc, U', D', T'⟩ := ranked B iw (.inr ww) lw ho
  obtain rfl := U'.writes.2 ww
  obtain ⟨h3, h4⟩ := H ⟨rfl, hc⟩ T'
  have h : rankOf (j' + (W.who ⟨κ, t⟩).skip) x'.1 p' = n := by
    by_contra h
    exact no (by omega) (h4 hwe) T'
  exact ⟨ww, iw, lw, _, _, _, _, _, ⟨rfl, hc⟩, U', D', h ▸ T', h⟩

/-- Before warp 3 copies a word of the rows out, Post has stored it in that split. -/
theorem saved_there (B : W.Begun) {b : Buf} {o' : Nat} {y : Box} (D : SharedUse (W.who u') x.1 (.save b o' y) false o) (hw : (W.who u').At (j + (W.who u').skip) x) (h2 : u'.1 = κ ∧ u'.2.1.val = c) (T : W.Taken κ c o e u' (rankOf (j + (W.who u').skip) x.1 (.save b o' y))) (ho : o < 226304) :
    o < 163840 ∧ ∃ s, j + (W.who u').skip = 7 + s ∧ s < (W.who u').splits ∧ rankOf (j + (W.who u').skip) x.1 (.save b o' y) = 3 * s + 2 ∧ ∃ a, W.Wrote κ c o a (3 * s + 1) := by
  suffices H : o < 163840 ∧ ∃ q last, x.1 = .coef true last q by
    obtain ⟨h1, q, last, ht⟩ := H
    unfold Who.At at hw; rw [ht] at hw T
    obtain ⟨-, -, s, hs, hj, -⟩ := hw
    have hr : rankOf (j + (W.who u').skip) (.coef true last q) (.save b o' y) = 3 * s + 2 := by simp only [rankOf]; omega
    rw [hr] at T
    obtain ⟨Q, R⟩ := T.ranks
    have er : roundOf o = resC (rowBlock o) := by unfold roundOf rowBlock; by_cases h : o < 131072 <;> simp only [h, h1, ite_true, ite_false]
    rw [er] at R
    obtain ⟨a, v, j', y', it', v1, v2, Ua, -, hj', ⟨g, el, q', hx⟩, wa, la⟩ := row_there B h1 hs R
    have hb : rowBlock o < 4 := by unfold rowBlock; split <;> omega
    have := Ua.wrote B ⟨v1.trans h2.1, v2.trans h2.2⟩ wa (by obtain ⟨rfl, rfl⟩ := h2; exact la) ho
    rw [hx, hj', show rankOf (7 + (6 * s + 1 + rowBlock o)) (.postK g el q' (rowBlock o)) (rowPlace true o) = 3 * s + 1 by simp only [rankOf]; omega] at this
    exact ⟨h1, s, hj, hs, by rw [ht]; exact hr, a, this⟩
  cases D with
  | newResidual ht hk _ _ hv ho' => have := put_top hv ho'; change o < _ + 32768 at this; exact ⟨by omega, _, _, ht⟩
  | y ht hk _ _ hv ho' => have := put_top hv ho'; change o < _ + 8192 at this; exact ⟨by omega, _, _, ht⟩
  | barrier _ h => omega
  | residual _ _ hp | x _ _ hp | fn _ _ hp | coef _ _ hp | mul _ _ hp | row _ _ hp | rowX _ _ hp | prePost _ _ _ hp | comb _ _ hp | sum _ _ hp | drain _ _ hp | lane _ _ hp | setBase _ hp | getBase _ hp | setTicket _ hp | ticket _ hp => cases hp

/-- **What warp 3 copies out of the residual's and of y's slot, Post stored in that split**: the lane whose word it is, in the leg of the word's hidden block. -/
theorem saved_source (B : W.Begun) {b : Buf} {o' : Nat} {y : Box} (U : W.Use e u' j x it (.save b o' y) false) (ho : o < 226304) (hrf : X.H.rf w (sm ⟨S, κ⟩ c o) e) :
    u'.1 = κ ∧ u'.2.1.val = c ∧ o < 163840 ∧ ∃ s, j + (W.who u').skip = 7 + s ∧ s < (W.who u').splits ∧ ∃ (v : Threads S) (j' : Nat) (x' : Tag × Spot) (it' : Item), v.1 = κ ∧ v.2.1.val = c ∧ ((W.who v).w, (W.who v).l) = laneFor o ∧ W.Use w v j' x' it' (rowPlace true o) true ∧ (∃ g el q, x'.1 = .postK g el q (rowBlock o)) ∧ j' + (W.who v).skip = 7 + (6 * s + 1 + rowBlock o) := by
  obtain ⟨ww, re, lw, le⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have nwe : ¬X.H.Writes e := fun h => Bool.false_ne_true (U.writes.2 h)
  obtain ⟨t, j1, x1, it1, p1, wr1, hc, U1, D, T⟩ := ranked B re.not_init (.inl re) le ho
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := U.one U1
  obtain ⟨h1, s, hj, hs, hr, a, ha⟩ := saved_there B D U.who ⟨rfl, hc⟩ T ho
  refine ⟨rfl, hc, h1, s, hj, hs, ?_⟩
  rw [hr] at T
  obtain ⟨-, -, -, v, j', x', it', p', hv, U', D', T', hr'⟩ := prior_source B ho hrf ⟨rfl, hc⟩ T nwe ha (Nat.lt_succ_self _) fun {v m} h3 h4 T' => by
    have len : (roundOf o).length = 3 := by rw [round_len, ite_eq_left h1]
    cases T' with
    | copy _ _ _ _ _ _ _ st => rw [len] at st; omega
    | unit nw => exact nw ww
    | own _ _ _ _ _ _ _ _ _ st => rw [ite_eq_left h1] at st; omega
  obtain ⟨hl, -⟩ := T'.laned (.inl ⟨h1, by omega⟩)
  obtain ⟨g, el, q, s', hx, hj', -, rfl, hr2, -⟩ := U'.row_leg D' h1 (by omega)
  obtain rfl : s = s' := by omega
  exact ⟨v, j', x', it', hv.1, hv.2, hl, U', ⟨g, el, q, hx⟩, hj'⟩

/-! ## The sums -/

/-- A use of a row's sum: Post's store, or a load of a later warp's. -/
theorem Use.sum_leg (U : W.Use e u j x it p wr) (D : SharedUse (W.who u) x.1 p wr o) (h0 : 225280 ≤ o) (ho : o < 226304) : ∃ s, s < (W.who u).splits ∧
    if wr then p = sumPlace o ∧ (∃ g el q l, x.1 = .postE g el q false l) ∧ j + (W.who u).skip = 7 + (6 * s + 5) ∧ rankOf (j + (W.who u).skip) x.1 p = 2 * s
    else j + (W.who u).skip = 7 + s ∧ rankOf (j + (W.who u).skip) x.1 p = 2 * s + 1 := by
  have hw := U.who; unfold Who.At at hw
  have hL := (W.fits u).l
  cases D with
  | @sum g q n h v el last ht hh hp hw' hv ho' =>
    subst hp hw'
    rw [ht] at hw ⊢
    obtain ⟨h1, h2, h3, -, -, s, hs, hj, -⟩ := hw
    simp only [Rel.at, laneRow] at ho'
    refine ⟨s, hs, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨?_, ⟨_, _, _, _, rfl⟩, by omega, by simp only [rankOf]; omega⟩
    unfold sumPlace; congr 1
    omega
  | drain ht _ hp hw' =>
    subst hp hw'
    rw [ht] at hw ⊢
    obtain ⟨-, -, -, -, -, s, hs, hj, -⟩ := hw
    exact ⟨s, hs, by simp only [Bool.false_eq_true, ite_false, rankOf]; omega⟩
  | lane ht _ hp hw' =>
    subst hp hw'
    rw [ht] at hw ⊢
    obtain ⟨-, -, s, hs, hj, -⟩ := hw
    exact ⟨s, hs, by simp only [Bool.false_eq_true, ite_false, rankOf]; omega⟩
  | residual _ hk _ _ hv ho' => have := put_top hv ho'; change o < _ + 32768 at this; omega
  | newResidual _ hk _ _ hv ho' => have := put_top hv ho'; change o < _ + 32768 at this; omega
  | x _ hk _ _ hv ho' => have := put_top hv ho'; change o < _ + 8192 at this; omega
  | y _ hk _ _ hv ho' => have := put_top hv ho'; change o < _ + 8192 at this; omega
  | fn _ hk _ _ hv ho' => have := put_top hv ho'; change o < _ + 12288 at this; omega
  | @coef b z v a ht hb _ _ hv ho' =>
    have := put_top hv ho'
    have hz : z < 2 := by rcases ht with ⟨-, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ <;> omega
    rcases hb with rfl | rfl | rfl <;> simp only [Buf.slots, Buf.box] at this <;> omega
  | @mul q k h i s m j' _ _ hk _ _ hm' ho' => have := (put_in (b := .fn) (o := 163840 + 24576 * (k % 2) + 12288 * h) (v := 32 * i + 3072 * s + 128 * m + j') (by change _ < 12288; omega)).2; rw [← ho'] at this; change o < _ + 12288 at this; omega
  | @row g q k r h c' v el _ hk _ hv ho' => simp only [Rel.at, laneRow] at ho'; have := xor_lt8 (a := (W.who u).l / 4) (b := 2 * c' + g) (by omega) (by rw [‹x.1 = _›] at hw; omega); omega
  | @rowX g q k h c' v el _ hk _ hv ho' => simp only [Rel.at, laneRow] at ho'; have := xor_lt8 (a := (W.who u).l / 4) (b := 2 * c' + g) (by omega) (by rw [‹x.1 = _›] at hw; omega); omega
  | prePost _ hb _ _ _ hv ho' => simp only [Rel.at, laneRow] at ho'; rcases hb with rfl | rfl <;> simp only [Buf.slots] at ho' <;> omega
  | @comb g q h j' v el _ hh _ _ hv ho' => simp only [Rel.at, laneRow] at ho'; have hx : (W.who u).l / 8 ^^^ j' < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by omega); omega
  | barrier _ h => omega
  | setBase _ _ _ _ h | getBase _ _ _ _ h | setTicket _ _ _ _ h | ticket _ _ _ _ h => omega

/-- Before a row's sum is loaded, Post has stored it in that split. -/
theorem summed_there (B : W.Begun) {s : Nat} (hs : s < (W.who u').splits) (h2 : u'.1 = κ ∧ u'.2.1.val = c) (T : W.Taken κ c o e u' (2 * s + 1)) (h0 : 225280 ≤ o) (ho : o < 226304) : ∃ a, W.Wrote κ c o a (2 * s) := by
  obtain ⟨Q, R⟩ := T.ranks
  rw [round_sum h0] at R
  obtain ⟨a, v, j', y', it', v1, v2, Ua, -, hj', ⟨g, el, q', l, hx⟩, wa, la⟩ := sum_there B h0 ho hs R
  have := Ua.wrote B ⟨v1.trans h2.1, v2.trans h2.2⟩ wa (by obtain ⟨rfl, rfl⟩ := h2; exact la) ho
  rw [hx, hj', show rankOf (7 + (6 * s + 5)) (.postE g el q' false l) (sumPlace o) = 2 * s by simp only [rankOf]; omega] at this
  exact ⟨a, this⟩

/-- **What is loaded of a row's sum, Post stored in that split**: the lane whose word it is, in the split's last leg. -/
theorem sum_source (B : W.Begun) (U : W.Use e u' j x it p false) (h0 : 225280 ≤ o) (ho : o < 226304) (hrf : X.H.rf w (sm ⟨S, κ⟩ c o) e) :
    u'.1 = κ ∧ u'.2.1.val = c ∧ ∃ s, j + (W.who u').skip = 7 + s ∧ s < (W.who u').splits ∧ ∃ (v : Threads S) (j' : Nat) (x' : Tag × Spot) (it' : Item), v.1 = κ ∧ v.2.1.val = c ∧ ((W.who v).w, (W.who v).l) = laneFor o ∧ W.Use w v j' x' it' (sumPlace o) true ∧ (∃ g el q l, x'.1 = .postE g el q false l) ∧ j' + (W.who v).skip = 7 + (6 * s + 5) := by
  obtain ⟨ww, re, lw, le⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have nwe : ¬X.H.Writes e := fun h => Bool.false_ne_true (U.writes.2 h)
  obtain ⟨t, j1, x1, it1, p1, wr1, hc, U1, D, T⟩ := ranked B re.not_init (.inl re) le ho
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := U.one U1
  obtain ⟨s, hs, H⟩ := U.sum_leg D h0 ho
  simp only [Bool.false_eq_true, ite_false] at H
  refine ⟨rfl, hc, s, H.1, hs, ?_⟩
  rw [H.2] at T
  obtain ⟨a, ha⟩ := summed_there B hs ⟨rfl, hc⟩ T h0 ho
  obtain ⟨-, -, -, v, j', x', it', p', hv, U', D', T', hr'⟩ := prior_source B ho hrf ⟨rfl, hc⟩ T nwe ha (Nat.lt_succ_self _) fun {v m} h3 h4 T' => by
    cases T' with
    | copy _ _ _ _ _ _ h => omega
    | unit nw => exact nw ww
    | own _ _ _ _ _ _ _ _ _ st => rw [ite_eq_right (by omega), ite_eq_right (by omega)] at st; have := st.1 ww; omega
  obtain ⟨hl, -⟩ := T'.laned (.inr ⟨h0, ww⟩)
  obtain ⟨s', -, H'⟩ := U'.sum_leg D' h0 ho
  rw [ite_eq_left rfl] at H'
  obtain ⟨rfl, hx, hj', hr2⟩ := H'
  obtain rfl : s = s' := by omega
  exact ⟨v, j', x', it', hv.1, hv.2, hl, U', hx, hj'⟩

/-- The places in the slots, by their kind. -/
theorem _root_.Lachesis.MegaMhc.SharedUse.shape {u : Who} {t : Tag} (D : SharedUse u t p wr o) (ho : o < 226304) :
    (∃ b o' a, p = .save b o' a) ∨ (∃ q n o' y acc, p = .mma q n o' y acc) ∨ (∃ st n o' ρ, p = .sm st n o' ρ ∧ n ≠ 8 ∧ o' ≠ 226588) ∨ (∃ b o' q a, p = .fill b o' q a) ∧ wr = true := by
  cases D with
  | residual _ _ hp hw | x _ _ hp hw | fn _ _ hp hw | coef _ _ hp hw => exact .inr (.inr (.inr ⟨⟨_, _, _, _, hp⟩, hw⟩))
  | newResidual _ _ hp | y _ _ hp => exact .inl ⟨_, _, _, hp⟩
  | mul _ _ hp => exact .inr (.inl ⟨_, _, _, _, _, hp⟩)
  | row _ _ hp hv ho' => exact .inr (.inr (.inl ⟨_, _, _, _, hp, by decide, by omega⟩))
  | rowX _ _ hp hv ho' => exact .inr (.inr (.inl ⟨_, _, _, _, hp, by decide, by omega⟩))
  | prePost _ hb _ hp => exact .inr (.inr (.inl ⟨_, _, _, _, hp, by decide, by rcases hb with rfl | rfl <;> simp only [Buf.slots] <;> omega⟩))
  | comb _ _ hp | sum _ _ hp | drain _ _ hp | lane _ _ hp => exact .inr (.inr (.inl ⟨_, _, _, _, hp, by decide, by omega⟩))
  | barrier _ h => omega
  | setBase _ _ _ _ h | getBase _ _ _ _ h | setTicket _ _ _ _ h | ticket _ _ _ _ h => omega

/-- **An access of a slot is plain data**, and one that writes does not read. -/
theorem slot_data (B : W.Begun) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) (ho : o < 226304) : X.H.Data e ∧ (X.H.Writes e → ¬X.H.Reads e) := by
  obtain ⟨t, j, x, it, p, wr, rfl, U, D, T⟩ := ranked B hi hm hl ho
  have unit : ∀ {i0 : X.E} {b' : Access Loc X.E .unit}, X.H.ev e = .unit i0 b' → ((∃ a v, b'.op = .read .weak (.feed a) v) ∨ (∃ s, b'.op = .copy s) ∨ ∃ V, b'.op = .write .weak V) → X.H.Data e ∧ (X.H.Writes e → ¬X.H.Reads e) := by
    rintro i0 ⟨fp, op⟩ h (⟨a, v, rfl⟩ | ⟨s, rfl⟩ | ⟨V, rfl⟩)
    · exact ⟨.unit_read h, by simp [Exec.Writes, Exec.acc?, h, Op.writes]⟩
    · exact ⟨.copy h, by simp [Exec.Reads, Exec.acc?, h, Op.reads]⟩
    · exact ⟨.unit_write h, by simp [Exec.Reads, Exec.acc?, h, Op.reads]⟩
  rcases D.shape ho with ⟨b, o', a, rfl⟩ | ⟨q, n, o', y, acc, rfl⟩ | ⟨st, n, o', ρ, rfl, h8, h88⟩ | ⟨⟨b, o', q, a, rfl⟩, rfl⟩
  · obtain ⟨_, _, h, -, D'⟩ := U.unit rfl hm hl (np_sm X rfl)
    exact unit h (D'.imp (fun ⟨v, h⟩ => ⟨_, v, h⟩) .inl)
  · obtain ⟨_, _, h, -, D'⟩ := U.unit rfl hm hl (np_sm X rfl)
    exact unit h (by rcases D' with ⟨-, v, h⟩ | ⟨-, v, h⟩ | ⟨-, -, v, h⟩ | ⟨-, h⟩ <;> first | exact .inl ⟨_, v, h⟩ | exact .inr (.inr h))
  · obtain ⟨k', fp, op, h', P⟩ := U.own h8 h88 hm
    rcases P with ⟨-, v, rfl⟩ | ⟨-, V, rfl⟩
    · exact ⟨.read h', by simp [Exec.Writes, Exec.acc?, h', Op.writes]⟩
    · exact ⟨.write h', by simp [Exec.Reads, Exec.acc?, h', Op.reads]⟩
  · cases T with
    | unit nw => exact (nw (U.writes.1 rfl)).elim
    | copy U' F =>
      obtain ⟨i0, b', h1, -, -, -, h5⟩ := F
      exact unit h1 (.inr (h5.imp id fun h => ⟨_, h⟩))
    | own h => obtain ⟨_, _, h', -⟩ := U.unit rfl hm hl (np_sm X rfl); rw [h] at h'; cases h'

/-- **What is read of a slot is a number.** -/
theorem shared_fed (B : W.Begun) (κ : Fin S.launches.length) (c : Nat) {o : Nat} (ho : o < 226304) : X.H.FedAt (sm ⟨S, κ⟩ c o) := by
  intro e w re ie oe le ww lw
  by_cases iw : X.H.IsInit w
  swap
  · exact .inl (slot_num B ww iw lw ho)
  refine .inr (.inr ?_)
  suffices H : ∃ a, X.H.Writes a ∧ ¬X.H.IsInit a ∧ X.H.In a (sm ⟨S, κ⟩ c o) ∧ a ≠ e ∧ X.H.Cause a e by
    obtain ⟨a, wa, ia, la, hne, hc⟩ := H
    exact ⟨a, wa, la, X.ha.wf.co_init _ _ iw wa ⟨_, lw, la⟩ (by rintro rfl; exact ia iw), hne, hc⟩
  obtain ⟨t, j, x, it, p, wr, hc, U, D, T⟩ := ranked B ie (.inl re) le ho
  have wrote : ∀ {a n r'}, W.Wrote κ c o a n → n < r' → W.Taken κ c o e ⟨κ, t⟩ r' → wr = false → ∃ a, X.H.Writes a ∧ ¬X.H.IsInit a ∧ X.H.In a (sm ⟨S, κ⟩ c o) ∧ a ≠ e ∧ X.H.Cause a e := by
    rintro a n r' ⟨wa, ia, la, v, -, -, -, -, hv, -, -, Ta, -⟩ hn Te rfl
    have hne : a ≠ e := by rintro rfl; exact Bool.false_ne_true (U.writes.2 wa)
    exact ⟨a, wa, ia, la, hne, Ta.lt B Te hv ⟨rfl, hc⟩ ho hne (.inl wa) hn⟩
  have hf : wr = false := by
    cases wr with
    | false => rfl
    | true =>
      exact ((slot_data B ie (.inl re) le ho).2 (U.writes.1 rfl) re).elim
  subst hf
  by_cases hp : ∃ b o' y, p = .save b o' y
  · obtain ⟨b, o', y, rfl⟩ := hp
    obtain ⟨-, s, -, -, hr, a, ha⟩ := saved_there B D U.who ⟨rfl, hc⟩ T ho
    rw [hr] at T; exact wrote ha (Nat.lt_succ_self _) T rfl
  by_cases h0 : 225280 ≤ o
  · obtain ⟨s, hs, H⟩ := U.sum_leg D h0 ho
    simp only [Bool.false_eq_true, ite_false] at H
    rw [H.2] at T
    obtain ⟨a, ha⟩ := summed_there B hs ⟨rfl, hc⟩ T h0 ho
    exact wrote ha (Nat.lt_succ_self _) T rfl
  · obtain ⟨r, hr, st, hs⟩ := U.finds D (fun b o' y h => hp ⟨b, o', y, h⟩) (by omega)
    rw [hr] at T
    obtain ⟨a, u, u1, u2, Ta, wa, ia, la, hae, hca⟩ := copy_before B (by omega) st ⟨rfl, hc⟩ hs T
    exact ⟨a, wa, ia, la, hae, hca⟩
end Ways
end Lachesis.MegaMhc
