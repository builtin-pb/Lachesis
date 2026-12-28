import Kernels.MegaMhc.Pulls
import Kernels.MegaMhc.Block
import Kernels.MegaMhc.Aim
import Kernels.MegaMhc.Places

/-! # The named barriers of a block's two groups

Warps 4 to 7 meet twice at barrier 1, warps 8 to 11 at barrier 2, at the ends of their loops: a returned wait has heard each of the group's 128 lanes. -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring Warp

/-! ## Where the lines are -/
/-- The barrier of an item: 0 wherever, 1 and 2 at the ends of the groups' loops, twice. -/
def barOk (t : Tag) (o : Nat) (i : Instr Nat) (as : List Term) (on : Bool) : Bool := match i, as with
  | .bar (.imm b') (.imm n') .sync, [.lit b, .lit n] => on && Nat.beq b' b && Nat.beq n' n && (Nat.beq b 0 && Nat.beq n 0 || Nat.beq n 128 && match t with | .postOut g => Nat.blt g 2 && Nat.beq b (g + 1) && (Nat.beq o 0 || Nat.beq o 2) | _ => false)
  | .bar .., _ => false
  | _, _ => true
set_option maxRecDepth 100000 in
private theorem bars_all : (Tag.all.all fun t => t.log.items.all fun it => barOk t it.o (lines it.pc).2 it.args it.on.isNone) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem bars_two : ([0, 1].all fun g => [0, 1].all fun n => (Tag.postOut g).log.items.any fun it => Nat.beq it.o (2 * n) && isBar (lines it.pc).2 && decide (it.args = [.lit (g + 1), .lit 128])) = true := by decide +kernel

theorem Tag.bar_item {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) (hb : isBar (lines it.pc).2 = true) : ∃ b n, (lines it.pc).2 = .bar (.imm b) (.imm n) .sync ∧ it.args = [.lit b, .lit n] ∧ it.on = none ∧
    (b = 0 ∧ n = 0 ∨ n = 128 ∧ ∃ g < 2, t = .postOut g ∧ b = g + 1 ∧ ∃ m < 2, it.o = 2 * m) := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 bars_all t (Tag.mem_all t h)) it hi
  generalize (lines it.pc).2 = i at hb h1 ⊢
  generalize it.args = as at h1 ⊢
  unfold barOk at h1
  split at h1
  · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Option.isNone_iff_eq_none] at h1
    obtain ⟨⟨⟨h2, rfl⟩, rfl⟩, h3⟩ := h1
    refine ⟨_, _, rfl, rfl, h2, h3.imp id fun ⟨h4, h5⟩ => ⟨h4, ?_⟩⟩
    split at h5
    · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Nat.blt_eq] at h5
      exact ⟨_, h5.1.1, rfl, h5.1.2, h5.2.elim (fun h => ⟨0, by omega, h⟩) fun h => ⟨1, by omega, h⟩⟩
    · cases h5
  · cases h1
  · rename_i h2 _
    cases i <;> first | (cases hb; done) | exact (h2 _ _ _ rfl).elim

theorem Who.post_at (u : Who) {j g : Nat} {y : Tag × Spot} (h : u.sched j = some y) (hf : y.1 = .postOut g) : j = 7 + u.turns ∧ 4 ≤ u.w ∧ u.w < 12 ∧ g = u.w / 4 - 1 := by
  unfold Who.sched at h
  split at h
  · rename_i hj
    exfalso; cases h
    have hg : u.goes ≠ .postOut g := by
      unfold Who.goes
      repeat' split
      all_goals nofun
    interval_cases j <;> first | (cases hf; done) | exact hg hf
  · split at h
    · exfalso; cases h
      unfold Who.turn at hf
      simp only at hf
      (repeat' split at hf) <;> cases hf
    · unfold Who.tail at h
      split at h
      · exfalso; (repeat' split at h) <;> first | (cases h; done) | (cases h; simp only at hf; (repeat' split at hf) <;> cases hf)
      · split at h
        · split at h
          · cases h; cases hf; exact ⟨by omega, by omega, by omega, rfl⟩
          · exfalso; unfold Who.gate Who.round at h
            (repeat' split at h) <;> first | (cases h; done) | (cases h; simp only at hf; (repeat' split at hf) <;> cases hf)
        · exfalso; unfold Who.gate Who.round at h
          (repeat' split at h) <;> first | (cases h; done) | (cases h; simp only at hf; (repeat' split at hf) <;> cases hf)

/-- Barrier `b` of a block. -/
abbrev barOf (κ c : Nat) (b : BarId) : Loc := (some κ, .bar c b)
/-- What a thread does at a barrier of `n`: it arrives, and it waits for the end of the phase that it found. -/
abbrev bArr (κ c : Nat) (b : BarId) (n : Nat) (v : Val) : Ev Loc := .acc ⟨[barOf κ c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 768 else n) 1) none v⟩
abbrev bWait (κ c : Nat) (b : BarId) (v v' : Val) : Ev Loc := .acc ⟨[barOf κ c b], .read (.strong .acquire .cta) (.wait (.past v.phase)) v'⟩

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

/-- The record of a barrier's step. -/
theorem bar_rec {u : Threads S} {j i : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) {it : Item} (hit : it ∈ x.1.log.items) (hb : isBar (lines it.pc).2 = true) (hi : i < (X.all u).length) (I : it.Is (S.prog.env u) (W.val u j) (lines it.pc) (W.st u i)) :
    ∃ (b n : Nat) (h16 : b < 16), (lines it.pc).2 = .bar (.imm b) (.imm n) .sync ∧ Meets ⟨S, u.1⟩ u.2 (W.st u i) (W.st u (i + 1)) b false true (fun _ rest => ∃ v v', rest = [[bArr u.1.val u.2.1.val ⟨b, h16⟩ n v], [bWait u.1.val u.2.1.val ⟨b, h16⟩ v v']]) (X.all u)[i] := by
  obtain ⟨b, n, h1, h2, h3, h4⟩ := Tag.bar_item (W.tag_ok u hx) hit hb
  have A := I.at_ (W.coded u) (W.next u hi) h3
  rw [h1, h2] at A
  have h16 : b < 16 ∧ n < 2 ^ 32 ∧ n % 32 = 0 := by rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, g, h5, -, rfl, -⟩ <;> omega
  exact ⟨b, n, h16.1, h1, At.bar (X.setup u.1) (b := b) (n := n) A h16.1 h16.2.1 h16.2.2⟩

/-- **A barrier's step that the execution has whole.** -/
theorem bar_good {u : Threads S} {j i : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) {it : Item} (hit : it ∈ x.1.log.items) (hb : isBar (lines it.pc).2 = true) (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) (I : it.Is (S.prog.env u) (W.val u j) (lines it.pc) (W.st u i)) :
    ∃ (b n : Nat) (h16 : b < 16), (lines it.pc).2 = .bar (.imm b) (.imm n) .sync ∧ ∃ v v' a q, X.H.ev a = .own u (u, i) 2 (bArr u.1.val u.2.1.val ⟨b, h16⟩ n v) ∧ X.H.ev q = .own u (u, i) 3 (bWait u.1.val u.2.1.val ⟨b, h16⟩ v v') := by
  obtain ⟨b, n, h16, h1, M⟩ := W.bar_rec hx hit hb hi I
  have hP := W.paid u i hi.le (hh.mono (Nat.le_succ i))
  obtain ⟨ins0, h0⟩ := M.first (X.setup u.1)
  have hme : Warp.MeetR (X.all u)[i] (meetOf u (W.st u i).meets) { site := (W.st u i).pc, arg := b } ins0 := ⟨0, 0, h0⟩
  obtain ⟨ins, a0, b0, _, hrec, v, v', rfl⟩ := Guide.goes_well (W := W.toGuide) hi hh hP (fun v _ i' hi' hh _ => W.paid v i' hi'.le hh) M fun _ v m i' hi' hp' he l o ins hm => by
    have hs := (W.one_line m hi hi' hP hp' hme hm he.symm).1
    obtain ⟨j', x', hx', it', hs', rfl, I', -, hsite', -, -⟩ := W.meets_in v hi' hp' hm
    have hpc : it'.pc = it.pc := hsite'.symm.trans (hs.symm.trans I.pc)
    obtain ⟨b', n', _, h2, -, ins', ⟨-, _, _, _, hr, _, _, rfl⟩ | ⟨-, hr⟩⟩ := W.bar_rec hx' (List.mem_filter.1 hs').1 (by rw [hpc]; exact hb) hi' I'
    all_goals
      rw [hpc, h1] at h2
      cases h2
      obtain ⟨k0, j0, hm⟩ := hm
      rw [hr] at hm
      rcases k0 with _ | _ | _ | _ | k0 <;> rcases j0 with _ | _ | j0 <;> simp [met, missed] at hm
      exact hm.2.1 ▸ rfl
  obtain ⟨a, ha⟩ := Guide.own_ev hh (k := 2) (j := 0) (z := bArr u.1.val u.2.1.val ⟨b, h16⟩ n v) (by rw [Guide.own_rec (X := X) hi, hrec]; rfl)
  obtain ⟨q, hq⟩ := Guide.own_ev hh (k := 3) (j := 0) (z := bWait u.1.val u.2.1.val ⟨b, h16⟩ v v') (by rw [Guide.own_rec (X := X) hi, hrec]; rfl)
  exact ⟨b, n, h16, h1, v, v', a, q, ha, hq⟩

/-- Step `i` is thread `u`'s `n`-th at barrier `b`, 1 or 2. -/
def At (u : Threads S) (b : BarId) (i n : Nat) : Prop := ∃ j x, W.tag u j = some x ∧ (∃ g < 2, x.1 = .postOut g ∧ b.val = g + 1) ∧ n < 2 ∧ i = W.base u j + 2 * n

variable {W}
theorem At.warp {u : Threads S} {b : BarId} {i n : Nat} (h : W.At u b i n) : u.2.2.val / 128 = b.val ∧ (b.val = 1 ∨ b.val = 2) := by
  obtain ⟨j, x, h1, ⟨g, h2, h3, h4⟩, -, -⟩ := h
  obtain ⟨-, h5, h6, h7⟩ := (W.who u).post_at h1 h3
  rw [W.isW] at h5 h6 h7
  omega
theorem At.leg {u : Threads S} {b b' : BarId} {i i' n n' : Nat} (h : W.At u b i n) (h' : W.At u b' i' n') : b = b' ∧ ∃ B, i = B + 2 * n ∧ i' = B + 2 * n' := by
  refine ⟨Fin.ext (h.warp.1.symm.trans h'.warp.1), ?_⟩
  obtain ⟨j, x, h1, ⟨g, h2, h3, h4⟩, -, rfl⟩ := h
  obtain ⟨j', x', h1', ⟨g', h2', h3', h4'⟩, -, rfl⟩ := h'
  have := ((W.who u).post_at h1 h3).1
  have := ((W.who u).post_at h1' h3').1
  obtain rfl : j = j' := by omega
  exact ⟨_, rfl, rfl⟩
theorem At.item {u : Threads S} {b : BarId} {i n : Nat} (h : W.At u b i n) : ∃ j x, W.tag u j = some x ∧ ∃ it ∈ x.1.log.items, i = W.base u j + it.o ∧ isBar (lines it.pc).2 = true ∧ it.args = [.lit b.val, .lit 128] := by
  obtain ⟨j, x, h1, ⟨g, h2, h3, h4⟩, hn, rfl⟩ := h
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 bars_two g (by interval_cases g <;> decide)) n (by interval_cases n <;> decide)
  obtain ⟨it, h6, h7⟩ := List.any_eq_true.1 h5
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, ← h4] at h7
  exact ⟨j, x, h1, it, h3 ▸ h6, by rw [h7.1.1], h7.1.2, h7.2⟩
theorem At.before {u : Threads S} {b : BarId} {i n : Nat} (h : W.At u b i (n + 1)) : ∃ i' < i, W.At u b i' n := by
  obtain ⟨j, x, h1, h2, h3, rfl⟩ := h
  exact ⟨W.base u j + 2 * n, by omega, j, x, h1, h2, by omega, rfl⟩
/-- Its two events there. -/
theorem At.events {u : Threads S} {b : BarId} {i n : Nat} (h : W.At u b i n) (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) : ∃ v v' a q, X.H.ev a = .own u (u, i) 2 (bArr u.1.val u.2.1.val b 128 v) ∧ X.H.ev q = .own u (u, i) 3 (bWait u.1.val u.2.1.val b v v') := by
  obtain ⟨j, x, h1, it, h2, rfl, h3, h4⟩ := h.item
  have K := W.leg u h1 (m := it.o) (by omega) (W.paid u _ hi.le (hh.mono (Nat.le_succ _)))
  obtain ⟨b', n', h16, h7, v, v', a, q, ha, hq⟩ := W.bar_good h1 h2 h3 hi hh (K.item it h2 le_rfl hi)
  obtain ⟨b2, n2, h8, h9, -⟩ := Tag.bar_item (W.tag_ok u h1) h2 h3
  cases h7.symm.trans h8
  cases h4.symm.trans h9
  exact ⟨v, v', a, q, ha, hq⟩
variable (W)

/-- A barrier of a block of a launch. -/
structure _root_.Lachesis.MegaMhc.Bw (S : Launches) where
  κ : Fin S.launches.length
  c : Nat
  b : BarId

/-- **The plan of the groups' barriers**: a thread's `n`-th coming there is for the `n`-th phase. -/
noncomputable def barP : Plan (Bw S) X.E where
  mode _ := .bar 128 128
  arr w n p a := ∃ u i v, u.1 = w.κ ∧ u.2.1.val = w.c ∧ W.At u w.b i n ∧ p = u.2.2.val % 128 ∧ X.H.ev a = .own u (u, i) 2 (bArr w.κ w.c w.b 128 v)
  wait w m q := ∃ u i n v v' a, u.1 = w.κ ∧ u.2.1.val = w.c ∧ W.At u w.b i n ∧ m = n + 1 ∧ X.H.ev a = .own u (u, i) 2 (bArr w.κ w.c w.b 128 v) ∧ X.H.ev q = .own u (u, i) 3 (bWait w.κ w.c w.b v v')

/-- Whatever is at a group's barrier is an arrival or a wait of the plan. -/
theorem bar_event {e : X.E} {κ : Fin S.launches.length} {c : Nat} {b : BarId} (hb : b.val ≠ 0) (hl : X.H.In e (barOf κ c b)) (hi : ¬X.H.IsInit e) : (∃ n p, W.barP.arr ⟨κ, c, b⟩ n p e) ∨ ∃ n, W.barP.wait ⟨κ, c, b⟩ n e := by
  have lone : ∀ {l' : Loc}, (sid S).byte l' = barOf κ c b → l' = barOf κ c b := fun {l'} h => ((Launches.lone nofun : (sid S).Lone (barOf κ c b)).name l').1 h
  -- it is an access, of a thread of the block
  have mem : X.H.IsMemOp e := by
    cases he : X.H.ev e with
    | init l v => exact (hi ⟨l, v, he⟩).elim
    | unit i0 a => obtain ⟨fp, op⟩ := a; cases op <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he, Op.reads, Op.writes]
    | own u r j x =>
      cases x with
      | acc a => obtain ⟨fp, op⟩ := a; cases op <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he, Op.reads, Op.writes]
      | meet l o y =>
        exfalso
        unfold Exec.In at hl
        rw [fp_own he] at hl
        obtain ⟨l', hl', hb'⟩ := List.mem_map.1 hl
        obtain rfl := lone hb'
        rw [Ev.fp, List.mem_singleton] at hl'; subst hl'
        obtain ⟨name, -, hn⟩ := X.named
        obtain ⟨i, n, rfl, -⟩ := Prog.own_name hn he
        obtain ⟨rc, n, hr, h3⟩ := Run.own_pos he
        obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hr
        obtain ⟨μ, -, h⟩ := (Warp.next_meets (W.next u hil)).2 _ _ _ ⟨j, n, h3⟩
        have h := h.trans (env_meet (k := ⟨S, u.1⟩) (t := u.2) μ _)
        cases (Prod.mk.inj h).2
      | _ => unfold Exec.In at hl; rw [fp_own he] at hl; simp [Ev.fp] at hl
  obtain ⟨t, rd, hth, -, hT⟩ := X.at_own hi mem hl
  have hc : t.1.val = c := by
    generalize hq : ((some κ.val, .bar c b) : Loc) = l at hT
    cases hT with
    | word h => cases hq; exact h.symm
    | _ => cases hq
  subst hc
  -- a record of no barrier's line
  have quiet : ∀ {i : Nat} (hi : i < (X.all ⟨κ, t⟩).length), isBar (lines (W.st ⟨κ, t⟩ i).pc).2 = false → (∀ us ∈ (X.all ⟨κ, t⟩)[i].unit, ∀ x ∈ us, barOf κ t.1 b ∉ x.fp) ∧ ∀ st ∈ (X.all ⟨κ, t⟩)[i].own, ∀ x, Ev.acc x ∈ st → barOf κ t.1 b ∉ x.fp := by
    intro i hi hq
    rcases next_did (W.next ⟨κ, t⟩ hi) with ⟨R, q, z, g, i0, hR, hc, ht, h1, h2⟩ | ⟨h1, h2⟩
    · have hl := (W.coded ⟨κ, t⟩ _ _ hc).1
      rw [← hl] at hq
      have h3 := free_bar (X.setup κ) hq ht (some κ.val) t.1 b
      refine ⟨by rw [h1]; exact h3.1, fun st hst x hx => ?_⟩
      rcases h2 st hst with h4 | h4
      · exact h3.2 st h4 x hx
      · rw [h4] at hx; simp at hx
    · exact ⟨by rw [h1]; nofun, fun st hst x hx => by rw [h2 st hst] at hx; simp at hx⟩
  cases he : X.H.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | unit i0 a =>
    exfalso
    obtain ⟨u, i, n, j, r, b0, z, name, hr, h3, h4, h5, h6, -, -⟩ := Run.unit_pos he
    obtain rfl : u = ⟨κ, t⟩ := by simpa [thOf, he, h4] using hth
    unfold Exec.In at hl
    rw [fp_unit he] at hl
    obtain ⟨l', hl', hb'⟩ := List.mem_map.1 hl
    obtain rfl := lone hb'
    injection h6 with h6 _
    rw [h6] at hl'
    obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hr
    obtain ⟨us, h7, h8⟩ := Option.bind_eq_some_iff.1 h3
    cases hq : isBar (lines (W.st ⟨κ, t⟩ i).pc).2 with
    | false => exact (quiet hil hq).1 us (List.mem_of_getElem? h7) b0 (List.mem_of_getElem? h8) hl'
    | true =>
      obtain ⟨j', x, hx, it, hit, rfl, I⟩ := W.of_event _ h4
      rw [I.pc] at hq
      obtain ⟨_, _, _, -, -, _, ⟨-, _, _, _, hrec, _⟩ | ⟨-, hrec⟩⟩ := W.bar_rec hx hit hq hil I <;> rw [hrec] at h7 <;> simp [missed] at h7
  | own u r j x =>
    obtain rfl : u = ⟨κ, t⟩ := by simpa [thOf, he] using hth
    obtain ⟨name, -, hn⟩ := X.named
    obtain ⟨i, n, rfl, -⟩ := Prog.own_name hn he
    obtain ⟨rc, n, hr, h3⟩ := Run.own_pos he
    obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hr
    obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 h3
    cases x with
    | acc a =>
      unfold Exec.In at hl
      rw [fp_own he] at hl
      obtain ⟨l', hl', hb'⟩ := List.mem_map.1 hl
      obtain rfl := lone hb'
      have hl' : barOf κ t.1 b ∈ a.fp := hl'
      obtain ⟨j', x, hx, it, hit, hio, I⟩ := W.of_event _ he
      cases hq : isBar (lines it.pc).2 with
      | false => exact ((quiet hil (by rw [I.pc]; exact hq)).2 st (List.mem_of_getElem? h7) a (List.mem_of_getElem? h8) hl').elim
      | true =>
        obtain ⟨b', n', h16, h9, -, ins, ⟨-, a0, b0, _, hrec, v, v', rfl⟩ | ⟨-, hrec⟩⟩ := W.bar_rec hx hit hq hil I
        swap
        · rw [hrec] at h3
          rcases j with _ | _ | j <;> rcases n with _ | n <;> simp [missed] at h3
        have at_ : b = ⟨b', h16⟩ → n' = 128 ∧ ∃ m, W.At ⟨κ, t⟩ b i m := by
          rintro rfl
          obtain ⟨b2, n2, g1, -, -, g2⟩ := Tag.bar_item (W.tag_ok _ hx) hit hq
          cases h9.symm.trans g1
          rcases g2 with ⟨g2, -⟩ | ⟨rfl, g, g3, g4, g5, m, g6, g7⟩
          · exact (hb g2).elim
          · exact ⟨rfl, m, j', x, hx, ⟨g, g3, g4, g5⟩, g6, by rw [hio, g7]⟩
        have hown := hrec ▸ h3
        rcases j with _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at hown
        · subst hown; simp at hl'
        · subst hown; simp at hl'
        · subst hown
          have hbb : b = ⟨b', h16⟩ := by simpa using hl'
          obtain ⟨rfl, m, hA⟩ := at_ hbb
          subst hbb
          exact .inl ⟨m, _, ⟨κ, t⟩, i, v, rfl, rfl, hA, rfl, he⟩
        · subst hown
          have hbb : b = ⟨b', h16⟩ := by simpa using hl'
          obtain ⟨rfl, m, hA⟩ := at_ hbb
          subst hbb
          obtain ⟨a, ha⟩ := X.back he (i' := i) (k'' := 2) (j := 0) (z := bArr κ t.1 ⟨b', h16⟩ 128 v) (.inr ⟨rfl, by decide⟩) (by rw [Guide.own_rec (X := X) hil, hrec]; rfl)
          exact .inr ⟨m + 1, ⟨κ, t⟩, i, m, v, v', a, rfl, rfl, hA, rfl, ha, he⟩
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at mem

theorem bar_word {w : Bw S} (h : W.barP.Active w) : ∃ z, W.barP.Word X.H w z := by
  obtain ⟨κ, c, b⟩ := w
  have hb : b.val ≠ 0 := by
    obtain ⟨e, ⟨n, p, u, i, v, -, -, h, -⟩ | ⟨m, u, i, n, v, v', a, -, -, h, -⟩⟩ := h <;> have := At.warp h <;> simp only at this <;> omega
  obtain ⟨z, hz⟩ := X.inits (barOf κ c b)
  have byte1 : (sid S).byte (barOf κ c b) = barOf κ c b := ((Launches.lone nofun : (sid S).Lone (barOf κ c b)).name _).2 rfl
  have in_z {l : Loc} : X.H.In z l ↔ l = barOf κ c b := by simp [Exec.In, Exec.fp, hz]
  have own {a : X.E} {u r k} {o : Op Empty .thread} (D : X.H.ev a = .own u r k (.acc ⟨[barOf κ c b], o⟩)) : X.H.SameFp a z ∧ ¬X.H.IsInit a ∧ X.H.In a (barOf κ c b) := by
    have key : ∀ l, X.H.In a l ↔ l = barOf κ c b := fun l => by unfold Exec.In; rw [fp_own D]; simp [Ev.fp, byte1]
    exact ⟨fun l => (key l).trans in_z.symm, (by rintro ⟨_, _, h⟩; rw [D] at h; cases h), (key _).2 rfl⟩
  have one {a : X.E} (hi : ¬X.H.IsInit a) (h : X.H.In a (barOf κ c b)) : X.H.SameFp a z ∧ X.H.obj a := by
    rcases W.bar_event hb h hi with ⟨n, p, u, i, v, -, -, -, -, D⟩ | ⟨m, u, i, n, v, v', a, -, -, -, -, -, D⟩ <;> exact ⟨(own D).1, by simp [Exec.obj, Exec.acc?, D, Op.obj, Upd.obj, Cond.obj]⟩
  have arr {a : X.E} (h : W.barP.Arr ⟨κ, c, b⟩ a) : ¬X.H.IsInit a ∧ X.H.In a (barOf κ c b) := by
    obtain ⟨n, p, u, i, v, -, -, -, -, D⟩ := h
    exact (own D).2
  refine ⟨z, ⟨_, in_z.2 rfl⟩, by simp [Exec.Writes, hz], by simp [Exec.Reads, Exec.acc?, hz], ?_, ?_, fun b _ _ _ _ => .inl ⟨_, _, hz⟩, fun a h => (one (arr h).1 (arr h).2).1, ?_, ?_⟩
  · change _ = Val.bar ⟨[], _, _, _⟩
    have h1 : X.H.wv z = S.prog.init (barOf κ c b) := by simp [Exec.wv, hz]
    rw [h1]
    simp [Launches.prog, KLaunch.prog, KLaunch.init, Loc.init]
  · intro a ha ⟨l, h1, h2⟩ _
    rw [in_z] at h2; subst h2
    by_cases hi : X.H.IsInit a
    · obtain ⟨l', v', ha'⟩ := hi
      obtain rfl : l' = barOf κ c b := by simpa [Exec.In, Exec.fp, ha', eq_comm] using h1
      obtain ⟨name, inj, hn⟩ := X.named
      refine .inr (.inl (inj ?_))
      have key {e : X.E} {v : Val} (h : X.H.ev e = .init (barOf κ c b) v) : name e = .init (barOf κ c b) := by
        have h1 := hn e; rw [h] at h1
        cases h2 : name e with
        | init l => rw [h2] at h1; simp [Prog.evAt, Event.mapE] at h1; rw [h1.1]
        | own t i k j => rw [h2] at h1; simp only [Prog.evAt, Option.map_eq_some_iff] at h1; obtain ⟨_, -, h1⟩ := h1; cases h1
        | unit t n u j => rw [h2] at h1; simp [Prog.evAt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Event.mapE] at h1
      rw [key ha', key hz]
    · rcases W.bar_event hb h1 hi with ⟨n, p, h⟩ | ⟨m, u, i, n, v, v', a, -, -, -, -, -, D⟩
      · exact .inr (.inr ⟨n, p, h⟩)
      · simp [Exec.Writes, Exec.acc?, D, Op.writes] at ha
  · rintro q ⟨m, u, i, n, v, v', a, -, -, -, -, -, D⟩
    exact (own D).1
  · intro a h b' hr _ hf hi
    obtain ⟨h1, h2⟩ := one (arr h).1 (arr h).2
    obtain ⟨h3, h4⟩ := one hi ((hf _).2 (in_z.2 rfl))
    exact .inr ⟨h2, h4, fun l => (h1 l).trans (h3 l).symm⟩

/-- Of a group's lanes each has its seat. -/
theorem lane_one {u v : Threads S} {b : BarId} {i i' n n' : Nat} (h1 : u.1 = v.1) (h2 : u.2.1.val = v.2.1.val) (h : W.At u b i n) (h' : W.At v b i' n') (hs : u.2.2.val % 128 = v.2.2.val % 128) : u = v := by
  have g1 := h.warp.1; have g2 := h'.warp.1
  obtain ⟨κ, c, t⟩ := u; obtain ⟨κ', c', t'⟩ := v
  cases h1
  obtain rfl := Fin.ext h2
  simp only at hs g1 g2
  obtain rfl : t = t' := Fin.ext (by omega)
  rfl

theorem bar_rules : W.barP.Rules X.H where
  finite := Prog.ExecutesUpTo.finite_noninitial X.he
  valid _ := by change 0 < 128; decide
  word _ h := W.bar_word h
  bounds {w n p a} h := by
    obtain ⟨u, i, v, -, -, -, rfl, -⟩ := h
    exact Nat.mod_lt _ (by decide)
  unique {w n p a a'} h h' := by
    obtain ⟨u, i, v, h1, h2, h3, h4, D⟩ := h
    obtain ⟨u', i', v', h1', h2', h3', h4', D'⟩ := h'
    obtain rfl := W.lane_one (h1.trans h1'.symm) (h2.trans h2'.symm) h3 h3' (h4.symm.trans h4')
    obtain ⟨-, B, rfl, rfl⟩ := h3.leg h3'
    obtain ⟨r, m, hr, hm⟩ := Run.own_pos D
    obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hr
    obtain ⟨j, x, hx, it, hit, hio, hb, -⟩ := h3.item
    have K := W.leg u hx (m := it.o) (by omega) (hio ▸ W.paid u _ hil.le (Run.here D))
    have I := hio ▸ K.item it hit le_rfl (hio ▸ hil)
    obtain ⟨_, _, _, -, -, _, ⟨-, _, _, _, hrec, v1, v2, rfl⟩ | ⟨-, hrec⟩⟩ := W.bar_rec hx hit hb hil I
    · exact (Run.own_one u hr (by rw [hrec]; rfl) D D').1
    · rw [hrec] at hm; simp [missed] at hm
  seat {w n p n' p' a} h h' := by
    obtain ⟨u, i, v, h1, h2, h3, h4, D⟩ := h
    obtain ⟨u', i', v', h1', h2', h3', h4', D'⟩ := h'
    cases D.symm.trans D'
    obtain ⟨-, B, g1, g2⟩ := h3.leg h3'
    exact ⟨by omega, h4.trans h4'.symm⟩
  update {w n p a} h := by
    obtain ⟨u, i, v, -, -, -, -, D⟩ := h
    exact ⟨.thread, .release, .cta, none, v, by simp [Exec.acc?, D]; rfl, trivial⟩
  test {w m q} h := by
    obtain ⟨u, i, n, v, v', a, h1, h2, h3, rfl, ha, hq⟩ := h
    refine .inr ⟨rfl, n, _, a, rfl, ⟨u, i, v, h1, h2, h3, rfl, ha⟩, ?_, ?_⟩
    · exact X.ha.base_cause (Run.path ha hq (.inr ⟨rfl, by decide⟩) (.inl (by simp [Exec.tcgen05, ha])) (.inl (by simp [Exec.tcgen05, hq]))) (proxy_own ha (by simp)) (proxy_own hq (by simp)) (by rw [address_own ha, address_own hq]; rfl)
    · exact ⟨u, (u, i), 3, [barOf w.κ w.c w.b], .acquire, .cta, v', by rw [hq]; simp [Exec.rv, Exec.acc?, ha, Op.rv?]⟩
  reuse {w n p a} h _ := by
    obtain ⟨u, i, v, h1, h2, h3, h4, D⟩ := h
    obtain ⟨i', hlt, h5⟩ := h3.before
    obtain ⟨r, -, hr, -⟩ := Run.own_pos D
    have hl := (List.getElem?_eq_some_iff.1 hr).1
    obtain ⟨v0, v1, a0, q0, g1, g2⟩ := h5.events (by omega) ((Run.here D).mono hlt)
    obtain ⟨κ, c, b⟩ := w
    cases h1; cases h2
    refine ⟨q0, ⟨u, i', n, v0, v1, a0, rfl, rfl, h5, rfl, g1, g2⟩, ?_⟩
    obtain ⟨name, -, -, -, hro, -⟩ := id X.he
    exact .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, g2, Op.blocks]), Prog.po_own hro g2 D (.inl hlt), .inr ⟨.inl (by simp [Exec.Writes, Exec.acc?, D, Op.writes]), .inr (.inl fun h => h.2 (by simp [Exec.Reads, Exec.acc?, D, Op.reads]))⟩⟩))
  floor {w j q} _ h := by cases h

/-- **What a lane of a group did before its `n`-th coming to the group's barrier is before what any lane of the group does after its own.** -/
theorem bar_cross {u u' : Threads S} (hκ : u'.1 = u.1) (hc : u'.2.1.val = u.2.1.val) {b : BarId} {i i' n : Nat} (h : W.At u b i n) (h' : W.At u' b i' n) {e e' : X.E} {j j' k k' : Nat} {z z' : Ev Loc} (he : X.H.ev e = .own u (u, j) k z) (he' : X.H.ev e' = .own u' (u', j') k' z')
    (hj : j < i) (hj' : i' < j') (c : X.H.Leaves e) (c' : X.H.Enters e') : X.H.BasePath e e' := by
  obtain ⟨r, -, hr, -⟩ := Run.own_pos he'
  have hl := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨v, v', a, q, g1, g2⟩ := h'.events (by omega) ((Run.here he').mono hj')
  have hq : W.barP.wait ⟨u'.1, u'.2.1.val, b⟩ (n + 1) q := ⟨u', i', n, v, v', a, rfl, rfl, h', rfl, g1, g2⟩
  obtain ⟨a1, ⟨u1, i1, v1, f1, f2, f3, f4, D⟩, -, h9⟩ := ((W.bar_rules.good X.ha q).wait hq).reached n (Nat.lt_succ_self n) (u.2.2.val % 128) (Nat.mod_lt _ (by decide))
  obtain rfl := W.lane_one (f1.trans hκ) (f2.trans hc) f3 h f4.symm
  obtain ⟨-, B, g3, g4⟩ := f3.leg h
  obtain rfl : i1 = i := by omega
  have hca : X.H.ctaOf a1 = X.H.ctaOf q := (Run.cta_own D).trans ((Prod.ext (congrArg Fin.val hκ.symm) hc.symm).trans (Run.cta_own g2).symm)
  have hs := (h9 ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, D, Op.scope?, hca], by simp [ScopeIncludes, scope?, acc?, g2, Op.scope?, hca]⟩, by rw [proxy_own D (by simp), proxy_own g2 (by simp)], fun _ _ => ⟨fun l => by rw [Exec.In, Exec.In, fp_own D, fp_own g2]; rfl, .inl (by rw [address_own D, address_own g2]; rfl)⟩⟩).2 (by simp [Exec.rel, Exec.acc?, D, Op.rel]) (by simp [Exec.acq, Exec.acc?, g2, Op.acq])
  exact ((Run.path he D (.inl hj) c (.inl (by simp [Exec.tcgen05, D]))).trans (hs.base (not_restrictedFence_acc D) (not_restrictedFence_acc g2))).trans (Run.path g2 he' (.inl hj') (.inl (by simp [Exec.tcgen05, g2])) c')
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Ways.bar_cross
