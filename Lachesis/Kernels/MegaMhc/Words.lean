import Kernels.MegaMhc.Passes
import Kernels.MegaMhc.Caps
import Kernels.MegaMoeEightGpus.Ring.Window

/-! # What a mark's step does, as events of a run -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem marks_plain : (Tag.all.all fun t => t.marks.all fun m => match m.k with | .init n => Nat.blt 0 n && Nat.blt n (2 ^ 20) | .arr n x => Nat.blt 0 n && Nat.blt n (2 ^ 20) && Nat.blt x (2 ^ 32) | _ => true) = true := by decide +kernel
theorem word_at {x : Nat} (h : x ∈ words) : ∃ o, x = 1024 + o ∧ o + 8 ≤ smBytes ∧ o % 8 = 0 ∧ 226304 ≤ o ∧ o + 8 ≤ 226584 := by
  have : ∀ x ∈ words, x = 1024 + (x - 1024) ∧ x - 1024 + 8 ≤ smBytes ∧ (x - 1024) % 8 = 0 ∧ 226304 ≤ x - 1024 ∧ x - 1024 + 8 ≤ 226584 := by decide +kernel
  exact ⟨x - 1024, this x h⟩

theorem Tag.mark_plain {t : Tag} (h : t.ok = true) {m : Mark} (hm : m ∈ t.marks) : (match m.k with | .init n => Nat.blt 0 n && Nat.blt n (2 ^ 20) | .arr n x => Nat.blt 0 n && Nat.blt n (2 ^ 20) && Nat.blt x (2 ^ 32) | _ => true) = true := List.all_eq_true.1 (List.all_eq_true.1 marks_plain t (Tag.mem_all t h)) m hm
theorem Item.mark_o {it : Item} {m : Mark} (h : it.mark = some m) (hw : m.a ∈ words) : m.o = it.o := by
  have h0 : m.a ≠ 0 := by rintro h; rw [h] at hw; exact absurd hw (by decide)
  unfold Item.mark at h
  (repeat' split at h) <;> first | (cases h; rfl) | (cases h; exact (h0 rfl).elim) | cases h

/-- The bytes of the word of an address. -/
noncomputable def wd (k : Job) (c x : Nat) : List Loc := mb k c (x - 1024)

/-- The record of a mark's step. -/
def Mark.Rec (k : Job) (c : Nat) (m : Mark) (r : Rec) : Prop :=
  match m.k with
  | .init n => ∃ hn, r = ⟨[[.acc ⟨wd k c m.a, .fresh ⟨n, hn⟩⟩]], []⟩
  | .arr n x => ∃ v, r = ⟨[[.acc ⟨wd k c m.a, .rmw (.strong (.relaxed, .release) .cta) (.mb n (x : Nat)) (some .ret) v⟩]], []⟩
  | .com => ∃ v, r = ⟨[[.issue .commit]], [[.signal (wd k c m.a) (.mb 1 0) v]]⟩
  | .cp b => ∃ ls ld lf v w, r = tileRec ls ld (wd k c m.a) lf b v w ∧ ∀ c' o, sm k c' o ∈ ld ++ lf → o < 226304
  | .hop b => ∃ v v', r = ⟨[[.acc ⟨wd k c m.a, .read (.strong .relaxed .cta) (.test (.parity b)) v⟩], [.acc ⟨wd k c m.a, .read (.strong .acquire .cta) (.wait (.parity b)) v'⟩]], []⟩

theorem Item.mark_rec {k : Job} (hS : Setup k) {t : Thread k} {s s' : State} {r : Rec} {it : Item} {m : Mark} {ρ : Valuation} (h : it.mark = some m) (hw : m.a ∈ words)
    (hp : (match m.k with | .init n => Nat.blt 0 n && Nat.blt n (2 ^ 20) | .arr n x => Nat.blt 0 n && Nat.blt n (2 ^ 20) && Nat.blt x (2 ^ 32) | _ => true) = true)
    (hd : ∀ a b d c e f g p h i, (lines it.pc).2 = .waitLoop a b d c e f g p h i → d = p) (hc : ∀ b, m.k = .cp b → Copies it.args m.a b = true) (hm : ∀ v n, most v = some n → ρ v ≤ n)
    (A : it.on = none → At (env k t) s (lines it.pc).2 (it.args.map (Term.eval ρ)) r s') : it.on = none ∧ m.Rec k t.1 r := by
  have h0 : m.a ≠ 0 := by rintro h; rw [h] at hw; exact absurd hw (by decide)
  obtain ⟨o, ho, ho1, ho2, ho3, ho4⟩ := word_at hw
  unfold Item.mark at h
  have odd : ∀ {m : Mark}, m.a ≠ 0 → ¬(some ⟨0, 0, .com⟩ : Option Mark) = some m := fun h h' => h (by cases h'; rfl)
  unfold Mark.Rec wd
  split at h
  · rename_i hl
    split at h
    · rename_i h1 h2
      cases h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hp
      simp only at ho; subst ho
      have B := A h1
      rw [hl, h2] at B
      simp only [List.map, Term.eval] at B
      have hn := Nat.mod_eq_of_lt (show _ < 2 ^ 32 from hp.2.trans (by decide))
      refine ⟨h1, ?_⟩
      have := At.mbInit_at hS B (by rw [hn]; exact hp) ho1 ho2
      simp only [hn] at this
      exact ⟨hp, by rw [this, Nat.add_sub_cancel_left]⟩
    · exact (odd h0 h).elim
  · rename_i hl
    split at h
    · rename_i h1 h2
      cases h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hp
      simp only at ho; subst ho
      have B := A h1
      rw [hl, h2] at B
      simp only [List.map, Term.eval] at B
      have hn := Nat.mod_eq_of_lt (show _ < 2 ^ 32 from hp.1.2.trans (by decide))
      have hx := Nat.mod_eq_of_lt hp.2
      refine ⟨h1, ?_⟩
      obtain ⟨u, -, this, -⟩ := At.arrive_at hS B (by rw [hn]; exact hp.1) ho1 ho2
      simp only [hn, hx] at this
      exact ⟨u, by rw [this, Nat.add_sub_cancel_left]⟩
    · exact (odd h0 h).elim
  · exact (odd h0 h).elim
  · rename_i hl
    split at h
    · rename_i h1 h2
      cases h
      simp only at ho; subst ho
      have B := A h1
      rw [hl, h2] at B
      simp only [List.map, Term.eval] at B
      obtain ⟨u, this⟩ := At.commit_at hS B ho1 ho2
      exact ⟨h1, u, by rw [this, Nat.add_sub_cancel_left]⟩
    · exact (odd h0 h).elim
  · exact (odd h0 h).elim
  · rename_i hl
    split at h
    · rename_i h1 h2
      cases h
      simp only at ho; subst ho
      have B := A h1
      rw [hl, h2] at B
      simp only [List.map, Term.eval] at B
      obtain rfl := hd _ _ _ _ _ _ _ _ _ _ hl
      obtain ⟨u, u', this, -⟩ := At.wait_at hS B ho1 ho2
      exact ⟨h1, u, u', by rw [this, Nat.add_sub_cancel_left]⟩
    · exact (odd h0 h).elim
  · exact (odd h0 h).elim
  · rename_i hl
    split at h
    · rename_i h1 h2 h3
      cases h
      simp only at ho; subst ho
      have B := A h1
      rw [hl] at B
      have C := hc _ rfl
      unfold Copies at C
      split at C
      swap
      · cases C
      rename_i d sl rest hargs
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq] at C
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := C
      split at c5
      swap
      · cases c5
      rename_i b hb
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at c5
      obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := c5
      rw [hargs, c4] at B
      generalize rest.dropLast = cs at *
      generalize (sl - paramGeneric) / slotSize - 1 = i at *
      obtain ⟨p, rfl⟩ : ∃ p, d = 1024 + p := ⟨d - 1024, by omega⟩
      rw [Nat.add_sub_cancel_left] at c3 d2
      simp only [List.map_cons, List.map_append, List.map_nil, Term.eval] at B
      rw [c1] at B
      have q0 : (cs.map (Term.eval ρ)).headD 0 % 8 = 0 := by
        cases cs with
        | nil => rfl
        | cons a cs => exact Term.eight_ok (ρ := ρ) a d4
      have q1 : ∀ c ∈ cs.map (Term.eval ρ), c < 2 ^ 31 := by
        intro c hc
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
        have := List.all_eq_true.1 d5 t ht
        split at this
        · rename_i n hn; rw [Nat.blt_eq] at this; exact lt_of_le_of_lt (Term.cap_ok hm t hn) this
        · cases this
      obtain ⟨v, w, this⟩ := At.load (o := p) hS hb B (d2.trans (by decide)) c3 ho1 ho2 (by rw [List.length_map, d3, Buf.rank_eq _ _ (List.mem_of_getElem? hb)]) q0 q1
      refine ⟨h1, ?_⟩
      simp only [d1, Nat.add_sub_cancel_left]
      refine ⟨_, _, _, v, w, this, fun c' o' ho' => ?_⟩
      have key : ∀ u < b.box, put b p u < 226304 := fun u hu => by
        obtain ⟨v, h5, h6⟩ := put_near (b := b) (o := p) (u := u)
        have : b.box % 128 = 0 := by cases b <;> rfl
        omega
      rcases List.mem_append.1 ho' with ho' | ho' <;>
      · obtain ⟨u, h5, h6⟩ := List.mem_map.1 ho'
        have := key u (List.mem_range.1 (List.mem_filter.1 h5).1)
        rw [(sm_inj.1 h6).2.2] at this; exact this
    · exact (odd h0 h).elim
  · exact (odd h0 h).elim
  · cases h

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) (u : Threads S)

theorem low_most {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) (v n : Nat) (hv : most v = some n) : W.val u j v ≤ n := by
  have hs : sure v = true := by
    unfold most at hv
    (repeat' split at hv) <;> first | (subst_vars; rfl) | cases hv
  rw [W.val_low u h hs]
  exact Who.low_most (W.fits u) h hv

/-- **The record of a mark's step**, where the execution has all that comes before it. -/
theorem mark_rec {i : Nat} {m : Mark} (h : W.Marks u i m) {r : Rec} (hr : (X.all u)[i]? = some r) (hh : X.Here u i) : m.Rec ⟨S, u.1⟩ u.2.1 r := by
  obtain ⟨j, x, h1, h2, rfl⟩ := h
  have hok := W.tag_ok u h1
  obtain ⟨it, h3, h4⟩ := (Tag.mark_mem hok).1 h2
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hn := (W.tape u).next hr
  have ho : m.o = it.o := Item.mark_o h4 (Tag.mark_in hok h2).2
  have K := W.leg u h1 (m := m.o) (by omega) (W.paid u _ (by omega) hh)
  rw [ho] at hi hn K
  refine (Item.mark_rec (s := W.st u (W.base u j + it.o)) (s' := W.st u (W.base u j + it.o + 1)) (X.setup u.1) (t := u.2) h4 (Tag.mark_in hok h2).2 (Tag.mark_plain hok h2) (Tag.mark_loop hok h3) (fun b hb => Tag.mark_copy hok h3 h4 hb) (W.low_most u h1) fun hon => ?_).2
  exact (K.item it h3 le_rfl hi).at_ (W.coded u) hn hon

/-! ## A mark's event -/
/-- The names of a run's events, the same for what all lemmas here say. -/
theorem _root_.Lachesis.MegaMhc.Run.named (X : Run S) : ∃ name : X.E → Name (Threads S) Loc, Function.Injective name ∧ ∀ e, S.prog.evAt X.all (name e) = some ((X.H.ev e).mapE name) := by
  obtain ⟨name, h1, -, h2, -⟩ := X.he; exact ⟨name, h1, h2⟩
theorem _root_.Lachesis.MegaMhc.Run.own_pos {e : X.E} {u : Threads S} {i j : Nat} {z : Ev Loc} (h : X.H.ev e = .own u (u, i) j z) : ∃ (r : Rec) (n : Nat), (X.all u)[i]? = some r ∧ (r.own[j]?).bind (·[n]?) = some z := by
  obtain ⟨name, -, h2⟩ := X.named
  obtain ⟨i, n, h3, -, h4⟩ := Prog.own_name h2 h
  cases h3
  obtain ⟨r, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
  exact ⟨r, n, h5, h6⟩
theorem _root_.Lachesis.MegaMhc.Run.own_one {e e' : X.E} {i j : Nat} {z z' y : Ev Loc} {r : Rec} (hr : (X.all u)[i]? = some r) (h1 : r.own[j]? = some [y]) (h : X.H.ev e = .own u (u, i) j z) (h' : X.H.ev e' = .own u (u, i) j z') : e = e' ∧ z = y := by
  obtain ⟨name, hi, h2⟩ := X.named
  obtain ⟨a, n, h3, h4, h5⟩ := Prog.own_name h2 h
  obtain ⟨a', n', h3', h4', h5'⟩ := Prog.own_name h2 h'
  cases h3; cases h3'
  have key : ∀ {n x}, ownAt X.all u i j n = some x → n = 0 ∧ x = y := fun {n x} h => by
    simp only [ownAt, hr, h1, Option.bind_eq_bind, Option.bind_some] at h
    cases n with
    | zero => exact ⟨rfl, (Option.some.inj h).symm⟩
    | succ n => simp at h
  rw [(key h5).1] at h4; rw [(key h5').1] at h4'
  exact ⟨hi (h4.trans h4'.symm), (key h5).2⟩
/-- An event of a unit: its place in the record that issued it. -/
theorem _root_.Lachesis.MegaMhc.Run.unit_pos {e i0 : X.E} {b : Access Loc X.E .unit} (h : X.H.ev e = .unit i0 b) : ∃ (u : Threads S) (i n j : Nat) (r : Rec) (b0 : Access Loc Nat .unit) (z : Ev Loc) (name : X.E → Name (Threads S) Loc), (X.all u)[i]? = some r ∧ (r.unit[n]?).bind (·[j]?) = some b0 ∧ X.H.ev i0 = .own u (u, i) 0 z ∧ (r.own[0]?).bind (·[n]?) = some z ∧ (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit u i n)⟩ ∧ name e = .unit u i n j ∧ Function.Injective name := by
  obtain ⟨name, hi, h2⟩ := X.named
  obtain ⟨u, i, n, j, r, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  have h8 := h2 i0
  rw [h6] at h8
  simp only [Prog.evAt, Option.map_eq_some_iff] at h8
  obtain ⟨z, h9, h10⟩ := h8
  refine ⟨u, i, n, j, r, b0, z, name, h4, h5, ?_, ?_, h7, h3, hi⟩
  · cases h11 : X.H.ev i0 with
    | own t' r' j' x' => rw [h11] at h10; simp only [Event.mapE] at h10; injection h10 with a1 a2 a3 a4; subst a1 a2 a3 a4; rfl
    | init => rw [h11] at h10; cases h10
    | unit => rw [h11] at h10; cases h10
  · simpa [ownAt, h4] using h9

/-- What the event is that a mark's step has at its word. -/
def Does (X : Run S) (u : Threads S) (i : Nat) (m : Mark) (a : X.E) : Prop :=
  let l := wd ⟨S, u.1⟩ u.2.1 m.a
  match m.k with
  | .init n => ∃ hn, X.H.ev a = .own u (u, i) 0 (.acc ⟨l, .fresh ⟨n, hn⟩⟩)
  | .arr n x => ∃ v, X.H.ev a = .own u (u, i) 0 (.acc ⟨l, .rmw (.strong (.relaxed, .release) .cta) (.mb n (x : Nat)) (some .ret) v⟩)
  | .com => ∃ i0 v, X.H.ev i0 = .own u (u, i) 0 (.issue .commit) ∧ X.H.ev a = .unit i0 (.signal l (.mb 1 0) v)
  | .cp b => ∃ i0 v, X.H.ev i0 = .own u (u, i) 0 (.issue .bulkMb) ∧ X.H.ev a = .unit i0 (.signal l (.mb 0 (-(b : Nat))) v)
  | .hop b => ∃ v, X.H.ev a = .own u (u, i) 1 (.acc ⟨l, .read (.strong .acquire .cta) (.wait (.parity b)) v⟩)

/-- The step's own event that its mark's goes back to. -/
theorem Does.root {i : Nat} {m : Mark} {a : X.E} (h : Does X u i m a) : ∃ i0 k z, X.H.ev i0 = .own u (u, i) k z ∧ (i0 = a ∨ X.H.issueOf a = some i0 ∧ ∃ c, z = .issue c) := by
  obtain ⟨o, x, k⟩ := m
  cases k with
  | init => obtain ⟨_, h⟩ := h; exact ⟨a, _, _, h, .inl rfl⟩
  | arr => obtain ⟨_, h⟩ := h; exact ⟨a, _, _, h, .inl rfl⟩
  | hop => obtain ⟨_, h⟩ := h; exact ⟨a, _, _, h, .inl rfl⟩
  | com => obtain ⟨i0, _, h1, h2⟩ := h; exact ⟨i0, _, _, h1, .inr ⟨by simp [Exec.issueOf, h2], _, rfl⟩⟩
  | cp => obtain ⟨i0, _, h1, h2⟩ := h; exact ⟨i0, _, _, h1, .inr ⟨by simp [Exec.issueOf, h2], _, rfl⟩⟩

/-- **A mark's step has its event**, where the execution has the step. -/
theorem does {i : Nat} {m : Mark} (h : W.Marks u i m) (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) : ∃ a, Does X u i m a := by
  have hr := List.getElem?_eq_getElem hi
  have R := W.mark_rec u h hr (hh.mono (Nat.le_succ i))
  have own : ∀ {j : Nat} {z : Ev Loc} {l}, ((X.all u)[i]).own[j]? = some (z :: l) → ∃ e, X.H.ev e = .own u (u, i) j z := fun {j z l} hz => hh i (Nat.lt_succ_self i) j 0 z (by simp [ownAt, hr, hz])
  obtain ⟨o, x, k⟩ := m
  cases k with
  | init => obtain ⟨hn, R⟩ := R; obtain ⟨e, he⟩ := own (j := 0) (by rw [R]; rfl); exact ⟨e, hn, he⟩
  | arr => obtain ⟨v, R⟩ := R; obtain ⟨e, he⟩ := own (j := 0) (by rw [R]; rfl); exact ⟨e, v, he⟩
  | hop => obtain ⟨v, v', R⟩ := R; obtain ⟨e, he⟩ := own (j := 1) (by rw [R]; rfl); exact ⟨e, v', he⟩
  | com =>
    obtain ⟨v, R⟩ := R
    obtain ⟨e, he⟩ := own (j := 0) (by rw [R]; rfl)
    obtain ⟨a, i0, b, h1, h2, name, h3⟩ := X.units he hr (u := 0) (j' := 0) (by rw [R]; rfl) (by simp only [ownAt, hr, R]; rfl)
    rcases b with ⟨fp, op⟩
    injection h3 with h3 h4
    cases op <;> simp [Op.mapR, Access.signal] at h4
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
    cases h3
    exact ⟨a, i0, _, h2, h1⟩
  | cp n =>
    obtain ⟨ls, ld, lf, v, w, R, -⟩ := R
    obtain ⟨e, he⟩ := own (j := 0) (by rw [R]; rfl)
    obtain ⟨a, i0, b, h1, h2, name, h3⟩ := X.units he hr (u := 0) (j' := 2) (by rw [R]; rfl) (by simp only [ownAt, hr, R]; rfl)
    rcases b with ⟨fp, op⟩
    injection h3 with h3 h4
    cases op <;> simp [Op.mapR, Access.signal] at h4
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
    cases h3
    exact ⟨a, i0, _, h2, h1⟩

/-- **It has one.** -/
theorem does_one {i : Nat} {m : Mark} {a b : X.E} (h : W.Marks u i m) (ha : Does X u i m a) (hb : Does X u i m b) : a = b := by
  obtain ⟨i0, k0, z0, h0, -⟩ := ha.root
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h0
  have R := W.mark_rec u h hr (Run.here h0)
  have unit : ∀ {i0 i1 : X.E} {z z' : Ev Loc} {fp fp' q q' v v'}, X.H.ev i0 = .own u (u, i) 0 z → X.H.ev i1 = .own u (u, i) 0 z' → X.H.ev a = .unit i0 (.signal fp q v) → X.H.ev b = .unit i1 (.signal fp' q' v') → (∃ j0, ∀ (n j : Nat) (b0 : Access Loc Nat .unit), (r.unit[n]?).bind (·[j]?) = some b0 → (∃ s q w v, b0.op = .rmw s q w v) → n = 0 ∧ j = j0) → a = b := by
    intro i0 i1 z z' fp fp' q q' v v' g0 g1 ga gb ⟨j0, key⟩
    obtain ⟨name, hi, h2⟩ := X.named
    obtain ⟨t, i', n, j, r', b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 ga
    obtain ⟨t', i'', n', j', r'', b0', h3', h4', h5', h6', h7'⟩ := Prog.unit_name h2 gb
    have nm : ∀ {i0 : X.E} {z : Ev Loc} {t' : Threads S} {m n : Nat}, X.H.ev i0 = .own u (u, i) 0 z → name i0 = .own t' m 0 n → t' = u ∧ m = i := fun {i z t' m n} h9 h10 => by
      obtain ⟨a, c, h11, h12, -⟩ := Prog.own_name h2 h9
      rw [h12] at h10; cases h10; cases h11; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := nm g0 h6
    obtain ⟨rfl, rfl⟩ := nm g1 h6'
    obtain rfl := Option.some.inj (hr.symm.trans h4)
    obtain rfl := Option.some.inj (hr.symm.trans h4')
    have rm : ∀ {fp q v} {b0 : Access Loc Nat .unit} {f : Nat → Name (Threads S) Loc}, (⟨(Access.signal fp q v : Access Loc X.E .unit).fp, (Access.signal fp q v : Access Loc X.E .unit).op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR f⟩ → ∃ s q w v, b0.op = .rmw s q w v := fun {fp q v b0 f} h => by
      injection h with h8 h9
      rcases b0 with ⟨fp0, op0⟩
      cases op0 <;> simp [Op.mapR, Access.signal] at h9 ⊢
    obtain ⟨rfl, rfl⟩ := key _ _ _ h5 (rm h7)
    obtain ⟨rfl, rfl⟩ := key _ _ _ h5' (rm h7')
    exact hi (h3.trans h3'.symm)
  obtain ⟨o, x, k⟩ := m
  cases k with
  | init => obtain ⟨_, R⟩ := R; obtain ⟨_, ha⟩ := ha; obtain ⟨_, hb⟩ := hb; exact (Run.own_one u hr (by rw [R]; rfl) ha hb).1
  | arr => obtain ⟨_, R⟩ := R; obtain ⟨_, ha⟩ := ha; obtain ⟨_, hb⟩ := hb; exact (Run.own_one u hr (by rw [R]; rfl) ha hb).1
  | hop => obtain ⟨_, _, R⟩ := R; obtain ⟨_, ha⟩ := ha; obtain ⟨_, hb⟩ := hb; exact (Run.own_one u hr (by rw [R]; rfl) ha hb).1
  | com =>
    obtain ⟨_, R⟩ := R; obtain ⟨_, _, ga, ha⟩ := ha; obtain ⟨_, _, gb, hb⟩ := hb
    refine unit ga gb ha hb ⟨0, fun n j b0 hb _ => ?_⟩
    rw [R] at hb
    rcases n with _ | n
    · rcases j with _ | j <;> simp at hb ⊢
    · simp at hb
  | cp =>
    obtain ⟨_, _, _, _, _, R, -⟩ := R; obtain ⟨_, _, ga, ha⟩ := ha; obtain ⟨_, _, gb, hb⟩ := hb
    refine unit ga gb ha hb ⟨2, fun n j b0 hb hr => ?_⟩
    rw [R] at hb
    obtain ⟨s, q, w, v, hr⟩ := hr
    unfold tileRec at hb
    rcases n with _ | n
    · refine ⟨rfl, ?_⟩
      split at hb <;> rcases j with _ | _ | _ | _ | j <;> simp at hb ⊢ <;> subst hb <;> cases hr
    · simp at hb
end Ways
end Lachesis.MegaMhc
