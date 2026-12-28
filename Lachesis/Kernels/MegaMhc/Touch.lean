import Kernels.MegaMhc.Places
import Kernels.MegaMhc.Cross

/-! # Only a mark's step touches the words of a block -/

namespace Lachesis.MegaMhc
open Front Flow Exec

section
variable {k : Job} {t : Thread k} (h : Setup k) {rs : List (StepOut Loc)} {st : Nat → State} (T : Tape (env k t) rs st) {i : Nat} {r : StepOut Loc} (hr : rs[i]? = some r)
include h T hr

/-- What a line writes of the array lies where the rows and its own numbers say. -/
theorem writes_at (hp : (st i).pc ≠ 53) {c o : Nat} (hm : Marks k r (sm k c o)) : ∃ R : Nat → Option Nat, (∀ d n, (st i).regs d = some n → R d = some n) ∧ ∃ a n x f, (a, n) ∈ aims (fun a => (srcForm (alive (st i).pc) a).bind Form.fixed) (line (st i).pc).2 ∧ srcForm (alive (st i).pc) a = some f ∧ f.Of R x ∧
    TState.val (env k t) { st i with regs := R } a = some x ∧ x ≤ 1024 + o ∧ 1024 + o < x + n := by
  have hi : i < rs.length := (List.getElem?_eq_some_iff.1 hr).1
  rcases next_did (T.next hr) with ⟨R, q, z, g, i0, hR, hc, ht, h1, h2⟩ | ⟨h1, h2⟩
  swap
  · rcases hm with ⟨us, h3, -⟩ | ⟨st', h3, b, hb, -⟩
    · rw [h1] at h3; cases h3
    · rw [h2 _ h3] at hb; simp at hb
  have hm : Marks k q (sm k c o) := by
    rcases hm with ⟨us, h3, h4⟩ | ⟨st', h3, b, hb, h4⟩
    · exact .inl ⟨us, h1 ▸ h3, h4⟩
    · rcases h2 _ h3 with h5 | h5
      · exact .inr ⟨st', h5, b, hb, h4⟩
      · rw [h5] at hb; simp at hb
  obtain ⟨hl, hf⟩ := h.coded t _ _ hc
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  have H : Holds (alive (st i).pc) R := by
    intro w hw
    obtain ⟨n, h1, h2⟩ := held h T hi.le hlt w hw
    refine ⟨n, hR _ _ h1, ?_⟩
    cases hf : w.f with
    | lin v b m c X => rw [hf] at h2; obtain ⟨y, h3, x, h4, h5, h6⟩ := h2; exact ⟨y, h3, x, h4, hR _ _ h5, h6⟩
    | _ => rw [hf] at h2; exact h2
  have ha := all_aim (p := (st i).pc) (by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega)
  unfold aimOk at ha
  rw [Bool.or_eq_true, Nat.beq_eq, or_iff_right hp, ← hl, Bool.and_eq_true, Bool.and_eq_true] at ha
  obtain ⟨⟨h1, h2⟩, -⟩ := ha
  have fx : ∀ {a : Src Nat} {n : Nat}, (srcForm (alive (st i).pc) a).bind Form.fixed = some n → TState.val (env k t) { st i with regs := R } a = some n := fun {a n} hf => by
    obtain ⟨f, h4, h5⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨x, h6, h7⟩ := src_ok (e := env k t) (s := { st i with regs := R }) (h.window t) H h4
    rw [h6, Form.fixed_ok h5 h7]
  have hM : Mapped (TState.val (env k t) { st i with regs := R }) i0 := by
    unfold Mapped; split
    · simp only [mapOk] at h2
      cases hx : (srcForm (alive (st i).pc) _).bind Form.fixed with
      | none => rw [hx] at h2; cases h2
      | some n =>
        rw [hx] at h2
        obtain ⟨j, h4, h5⟩ := List.any_eq_true.1 h2
        rw [Nat.beq_eq] at h5
        exact ⟨j, List.mem_range.1 h4, h5 ▸ fx hx⟩
    · trivial
  obtain ⟨a, n, x, h4, h5, h6, h7⟩ := marks_aim h hM h1 ht hm
  have e : aims (TState.val (env k t) { st i with regs := R }) i0 = aims (fun a => (srcForm (alive (st i).pc) a).bind Form.fixed) i0 := by
    unfold aims; split <;> try rfl
    simp only [mapOk] at h2
    rename_i a _ _
    cases hx : (srcForm (alive (st i).pc) a).bind Form.fixed with
    | none => rw [hx] at h2; cases h2
    | some n => rw [fx hx]
  rw [e] at h4
  have ha := all_aim (p := (st i).pc) (by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega)
  unfold aimOk at ha
  rw [Bool.or_eq_true, Nat.beq_eq, or_iff_right hp, ← hl, Bool.and_eq_true] at ha
  have h8 := List.all_eq_true.1 ha.2 _ h4
  dsimp only at h8
  cases hx : srcForm (alive (st i).pc) a with
  | none => rw [hx] at h8; cases h8
  | some f =>
    obtain ⟨x', h9, h10⟩ := src_ok (e := env k t) (s := { st i with regs := R }) (h.window t) H hx
    cases h5.symm.trans h9
    exact ⟨R, hR, a, n, x, f, by rw [← hl]; exact h4, hx, h10, h5, h6, h7⟩

omit h T hr in
theorem zip_val {e : Env Nat Loc} {s : State} {ρ : Valuation} : ∀ {l : List (Src Nat)} {as : List Term}, l.mapM (s.val e) = some (as.map (Term.eval ρ)) → ∀ {b t}, (b, t) ∈ l.zip as → s.val e b = some (t.eval ρ)
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | x :: l, a :: as, hs, b, t, hm => by
    obtain ⟨h1, h2⟩ := vals_cons.1 hs
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact h1
    · exact zip_val h2 hm

variable {g : Tag} (hg : g.ok = true) {it : Item} (hit : it ∈ g.log.items) {ρ : Valuation} (I : it.Is (env k t) ρ (lines it.pc) (st i)) (hC : Coded (env k t) lines) (hρ : ∀ v n, most v = some n → ρ v ≤ n)
include hg hit I

include hC hρ in
/-- **Only an item with a mark writes there.** -/
theorem writes_mark {c o : Nat} (ho : 226304 ≤ o ∧ o < 226584) (hm : Marks k r (sm k c o)) : ∃ m, it.mark = some m := by
  obtain ⟨h1, -, h3⟩ := Tag.item_ok hg hit
  by_cases hp : it.pc = 53
  · obtain ⟨h4, h5⟩ := h3 hp
    have A := I.at_ hC (T.next hr) h4
    obtain ⟨_, _, hl⟩ : ∃ a b, (lines it.pc).2 = .alloc a b := by rw [hp]; exact ⟨_, _, rfl⟩
    rw [hl, h5] at A
    obtain ⟨g1, g2⟩ := alloc_far h (A : At (env k t) _ (.alloc _ _) [1024 + 226584, 256] _ _)
    rcases hm with ⟨us, h3, -⟩ | ⟨st', h3, b, hb, -, hb'⟩
    · rw [g1] at h3; cases h3
    · have := g2 _ h3 b hb _ _ hb'; omega
  · obtain ⟨R, hR, a, n, x, f, h4, h5, h6, h7, h8, h9⟩ := writes_at h T hr (by rw [I.pc]; exact hp) hm
    rw [I.pc] at h4 h5
    unfold Item.placed at h1
    have hlt : it.pc < tlen + 2 := by
      obtain ⟨_, hc⟩ := next_line (T.next hr)
      rw [I.pc] at hc
      have := (List.getElem?_eq_some_iff.1 hc).1
      rw [h.length] at this; split at this <;> omega
    have h10 := List.all_eq_true.1 h1 _ h4
    simp only [Bool.or_eq_true, h5, Option.elim_some, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h10
    have arg : ∀ {b u}, (b, u) ∈ (line it.pc).2.srcs.zip it.args → b = a → x = u.eval ρ := fun {b u} hb e => by
      rw [line_lines hlt] at hb
      have := val_fill hR (zip_val I.args hb)
      rw [e, h7] at this
      exact Option.some.inj this
    rcases h10 with (h10 | ⟨⟨b, u⟩, hb, e, h10⟩) | ⟨h10, h11⟩
    · exact (Form.spares_ok h10 h6 h8 h9 ho).elim
    · cases hu : u.cap most with
      | none => rw [hu] at h10; cases h10
      | some c0 =>
        rw [hu] at h10
        have h10 := Nat.le_of_ble_eq_true h10
        have := Term.cap_ok hρ u hu
        rw [← arg hb e] at this; omega
    · cases hk : it.mark with
      | none => rw [hk] at h11; cases h11
      | some m => exact ⟨m, rfl⟩

include hC in
/-- **Only an item with a mark asks there.** -/
theorem asks_mark {c o : Nat} (ho : o < 226584) (hm : Asks r (sm k c o)) : ∃ m, it.mark = some m := by
  obtain ⟨-, h2, h3⟩ := Tag.item_ok hg hit
  by_cases hp : it.pc = 53
  · obtain ⟨h4, h5⟩ := h3 hp
    have A := I.at_ hC (T.next hr) h4
    obtain ⟨_, _, hl⟩ : ∃ a b, (lines it.pc).2 = .alloc a b := by rw [hp]; exact ⟨_, _, rfl⟩
    rw [hl, h5] at A
    obtain ⟨g1, g2⟩ := alloc_far h (A : At (env k t) _ (.alloc _ _) [1024 + 226584, 256] _ _)
    obtain ⟨st', h3, b, hb, -, -, hb'⟩ := hm
    have := g2 _ h3 b hb _ _ hb'; omega
  · rcases next_did (T.next hr) with ⟨R, q, z, g, i0, hR, hc, ht, h4, h5⟩ | ⟨h4, h5⟩
    swap
    · obtain ⟨st', h3, b, hb, -⟩ := hm
      rw [h5 _ h3] at hb; simp at hb
    have hm : Asks q (sm k c o) := by
      obtain ⟨st', h3, b, hb, h6⟩ := hm
      rcases h5 _ h3 with h5 | h5
      · exact ⟨st', h5, b, hb, h6⟩
      · rw [h5] at hb; simp at hb
    obtain ⟨hl, hf⟩ := h.coded t _ _ hc
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    rw [I.pc] at hl hlt
    have hlt : it.pc < tlen + 2 := by rw [h.length] at hlt; split at hlt <;> omega
    have ha := all_aim (p := it.pc) hlt
    unfold aimOk at ha
    rw [Bool.or_eq_true, Nat.beq_eq, or_iff_right hp, ← hl, Bool.and_eq_true, Bool.and_eq_true] at ha
    have hl' : (lines it.pc).2 = i0 := by rw [← line_lines hlt, ← hl]
    unfold Item.askable at h2
    rw [hl'] at h2
    by_cases hw : ∃ a b c d e f g j q p, i0 = .waitLoop a b c d e f g j q p
    · obtain ⟨a, b, c, d, e, f, g, j, q, p, rfl⟩ := hw
      exact Option.isSome_iff_exists.1 h2
    · refine (asks_wait h ha.1.1 ?_ (fun a b c d e f g j q p e' => hw ⟨a, b, c, d, e, f, g, j, q, p, e'⟩) ht hm).elim
      rintro a b c d e f g j rfl
      cases b with
      | sp x => cases x <;> first | rfl | cases h2
      | _ => cases h2
end

theorem mem_wd {k : Job} {c c' x o : Nat} : sm k c' o ∈ wd k c x ↔ c' = c ∧ x - 1024 ≤ o ∧ o < x - 1024 + 8 := by
  unfold wd
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := List.mem_map.1 h
    rw [List.mem_range] at h1
    obtain ⟨-, rfl, rfl⟩ := sm_inj.1 h2
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩
    exact List.mem_map.2 ⟨o - (x - 1024), List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' h1]⟩
theorem word_one {x x' o : Nat} (h : x ∈ words) (h' : x' ∈ words) (h1 : x - 1024 ≤ o ∧ o < x - 1024 + 8) (h2 : x' - 1024 ≤ o ∧ o < x' - 1024 + 8) : x = x' := by
  obtain ⟨a, rfl, -, h3, -⟩ := word_at h
  obtain ⟨b, rfl, -, h4, -⟩ := word_at h'
  omega

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

/-- What an event is at the word of the mark of its step: the mark's own, or the test that a wait returns from. -/
def Uses (X : Run S) (u : Threads S) (i : Nat) (m : Mark) (e : X.E) : Prop :=
  Does X u i m e ∨ ∃ b v, m.k = .hop b ∧ X.H.ev e = .own u (u, i) 0 (.acc ⟨wd ⟨S, u.1⟩ u.2.1 m.a, .read (.strong .relaxed .cta) (.test (.parity b)) v⟩)

/-- **Whatever writes or asks a word of a block is its mark's**, but for the initial values. -/
theorem touch {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.Writes e ∨ X.H.Reads e ∧ (X.H.obj e = true ∨ X.H.blocks e = true)) {κ : Fin S.launches.length} {c o : Nat} (ho : 226304 ≤ o ∧ o < 226584) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) :
    ∃ u i m, u.1 = κ ∧ u.2.1.val = c ∧ W.Marks u i m ∧ m.a - 1024 ≤ o ∧ o < m.a - 1024 + 8 ∧ Uses X u i m e := by
  obtain ⟨t, h1, -, h2⟩ := X.at_sm hi (hm.elim .inr fun h => .inl h.1) hl
  have lone : ∀ {l' : Loc}, (sid S).byte l' = sm ⟨S, κ⟩ c o → l' = sm ⟨S, κ⟩ c o := fun {l'} h => ((Launches.lone nofun : (sid S).Lone (sm ⟨S, κ⟩ c o)).name l').1 h
  -- the mark of a step whose record touches the word
  have mark : ∀ {u : Threads S} {i : Nat} {j : Nat} {z : Ev Loc} {e0 : X.E} {r : Rec}, X.H.ev e0 = .own u (u, i) j z → (X.all u)[i]? = some r → u.1 = κ → MegaMhc.Marks ⟨S, u.1⟩ r (sm ⟨S, κ⟩ c o) ∨ Asks r (sm ⟨S, κ⟩ c o) → ∃ m, W.Marks u i m ∧ m.Rec ⟨S, u.1⟩ u.2.1 r := by
    rintro u i j z e0 r he hr rfl hma
    obtain ⟨jj, x, hx, it, hit, hio, hI⟩ := W.of_event u he
    have hok := W.tag_ok u hx
    obtain ⟨m, hk⟩ : ∃ m, it.mark = some m := by
      rcases hma with h | h
      · exact writes_mark (X.setup u.1) (W.tape u) hr hok hit hI (W.coded u) (W.low_most u hx) ho h
      · exact asks_mark (X.setup u.1) (W.tape u) hr hok hit hI (W.coded u) ho.2 h
    have hmem := (Tag.mark_mem hok).2 ⟨it, hit, hk⟩
    have : W.Marks u i m := ⟨jj, x, hx, hmem, by rw [Item.mark_o hk (Tag.mark_in hok hmem).2]; exact hio⟩
    exact ⟨m, this, W.mark_rec u this hr (Run.here he)⟩
  cases he : X.H.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | own u r j x =>
    obtain rfl : u = ⟨κ, t⟩ := by simpa [thOf, he] using h2
    obtain ⟨i, -, rfl, -⟩ : ∃ i n, r = ((⟨κ, t⟩ : Threads S), i) ∧ True := by
      obtain ⟨name, -, hn⟩ := X.named
      obtain ⟨i, n, h3, -⟩ := Prog.own_name hn he
      exact ⟨i, n, h3, trivial⟩
    obtain ⟨rc, n, hr, h3⟩ := Run.own_pos he
    obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    cases x with
    | acc b =>
      unfold Exec.In at hl
      rw [fp_own he] at hl
      obtain ⟨l', hl', hb⟩ := List.mem_map.1 hl
      obtain rfl := lone hb
      have hq : b.op.writes = true ∨ b.op.writes = false ∧ (b.op.obj = true ∨ b.op.blocks = true) := by
        cases hw : b.op.writes with
        | true => exact .inl rfl
        | false =>
          refine .inr ⟨rfl, ?_⟩
          rcases hm with hm | ⟨-, hm⟩
          · simp [Exec.Writes, Exec.acc?, he, hw] at hm
          · simpa [Exec.obj, Exec.blocks, Exec.acc?, he] using hm
      obtain ⟨m, hM, R⟩ := mark he hr rfl (hq.imp (fun h => .inr ⟨st, List.mem_of_getElem? h4, b, List.mem_of_getElem? h5, h, hl'⟩) fun h => ⟨st, List.mem_of_getElem? h4, b, List.mem_of_getElem? h5, h.1, h.2, hl'⟩)
      have fin : ∀ {fp : List Loc}, fp = wd ⟨S, κ⟩ t.1 m.a → b.fp = fp → m.a - 1024 ≤ o ∧ o < m.a - 1024 + 8 := fun h h' => by have h2 : sm ⟨S, κ⟩ c o ∈ b.fp := hl'; rw [h', h] at h2; exact (mem_wd.1 h2).2
      obtain ⟨o0, x0, k⟩ := m
      have one : ∀ {y : Ev Loc}, rc.own[j]? = some [y] → .acc b = y := fun {y} h => by
        rw [h] at h4; cases h4
        cases n with
        | zero => exact (Option.some.inj h5).symm
        | succ n => simp at h5
      have num : ∀ {y : List (Ev Loc)}, rc.own = [y] → j = 0 := fun {y} h => by
        rw [h] at h4; cases j with
        | zero => rfl
        | succ j => simp at h4
      cases k with
      | init n0 =>
        obtain ⟨hn, R⟩ := R
        obtain rfl := num (congrArg StepOut.own R)
        have := one (by rw [R]; rfl); cases this
        obtain ⟨h6, h7⟩ := fin rfl rfl
        exact ⟨_, _, _, rfl, h1, hM, h6, h7, .inl ⟨hn, he⟩⟩
      | arr n0 tx =>
        obtain ⟨v, R⟩ := R
        obtain rfl := num (congrArg StepOut.own R)
        have := one (by rw [R]; rfl); cases this
        obtain ⟨h6, h7⟩ := fin rfl rfl
        exact ⟨_, _, _, rfl, h1, hM, h6, h7, .inl ⟨v, he⟩⟩
      | com =>
        obtain ⟨v, R⟩ := R
        obtain rfl := num (congrArg StepOut.own R)
        have := one (by rw [R]; rfl); cases this
      | cp n0 =>
        obtain ⟨_, _, _, v, w, R, -⟩ := R
        obtain rfl := num (congrArg StepOut.own R)
        have := one (by rw [R]; rfl); cases this
      | hop b0 =>
        obtain ⟨v, v', R⟩ := R
        rcases j with _ | _ | j
        · have := one (by rw [R]; rfl); cases this
          obtain ⟨h6, h7⟩ := fin rfl rfl
          exact ⟨_, _, _, rfl, h1, hM, h6, h7, .inr ⟨b0, v, rfl, he⟩⟩
        · have := one (by rw [R]; rfl); cases this
          obtain ⟨h6, h7⟩ := fin rfl rfl
          exact ⟨_, _, _, rfl, h1, hM, h6, h7, .inl ⟨v', he⟩⟩
        · rw [R] at h4; simp at h4
    | _ => simp [Exec.Writes, Exec.Reads, Exec.acc?, he] at hm
  | unit i0 b =>
    obtain ⟨u, i, n, j, r, b0, z, name, hr, h3, h4, h5, h6, -, -⟩ := Run.unit_pos he
    obtain rfl : u = ⟨κ, t⟩ := by simpa [thOf, he, h4] using h2
    obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 h3
    injection h6 with h6 h9
    have hw : b0.op.writes = true := by
      have : b.op.writes = true := by
        rcases hm with hm | ⟨-, hm⟩
        · simpa [Exec.Writes, Exec.acc?, he] using hm
        · simp only [Exec.obj, Exec.blocks, Exec.acc?, he, Option.any_some] at hm
          rcases b with ⟨fp, op⟩
          cases op with
          | read s q v => cases q; simp [Op.obj, Op.blocks] at hm
          | write => rfl
          | copy => rfl
          | rmw => rfl
      have h10 := congrArg Op.writes h9
      simpa [this] using h10.symm
    unfold Exec.In at hl
    rw [fp_unit he] at hl
    obtain ⟨l', hl', hb⟩ := List.mem_map.1 hl
    obtain rfl := lone hb
    replace hl' : sm ⟨S, κ⟩ c o ∈ b0.fp := h6 ▸ hl'
    obtain ⟨m, hM, R⟩ := mark h4 hr rfl (.inl (.inl ⟨st, List.mem_of_getElem? h7, b0, List.mem_of_getElem? h8, hw, hl'⟩))
    obtain ⟨o0, x0, k⟩ := m
    rcases b with ⟨fp, op⟩
    cases k with
    | init => obtain ⟨hn, R⟩ := R; rw [R] at h7; simp at h7
    | arr => obtain ⟨hn, R⟩ := R; rw [R] at h7; simp at h7
    | hop => obtain ⟨_, _, R⟩ := R; rw [R] at h7; simp at h7
    | com =>
      obtain ⟨v, R⟩ := R
      subst R
      rcases n with _ | n
      swap
      · simp at h7
      cases h7
      rcases j with _ | j
      swap
      · simp at h8
      cases h8
      obtain ⟨h10, h11⟩ := (mem_wd.1 hl').2
      cases op <;> simp [Op.mapR, Access.signal] at h9
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h9
      cases h5; cases h6
      exact ⟨_, _, _, rfl, h1, hM, h10, h11, .inl ⟨i0, _, h4, he⟩⟩
    | cp n0 =>
      obtain ⟨ls, ld, lf, v, w, R, far⟩ := R
      subst R
      rcases n with _ | n
      swap
      · simp [tileRec] at h7
      cases h7
      have no : sm ⟨S, κ⟩ c o ∉ ld ++ lf := fun h => by have := far _ _ h; omega
      cases h5
      rcases j with _ | _ | _ | j
      · cases h8; cases hw
      · cases h8; exact (no (List.mem_append_left _ hl')).elim
      · cases h8
        obtain ⟨h10, h11⟩ := (mem_wd.1 hl').2
        cases op <;> simp [Op.mapR, Access.signal] at h9
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h9
        cases h6
        exact ⟨_, _, _, rfl, h1, hM, h10, h11, .inl ⟨i0, _, h4, he⟩⟩
      · exfalso
        have : b0 ∈ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩] : List (Access Loc Nat .unit)) := List.mem_of_getElem? (i := j) (by simpa using h8)
        split at this
        · cases this
        · rw [List.mem_singleton] at this; subst this
          exact no (List.mem_append_right _ hl')
end Ways
end Lachesis.MegaMhc
