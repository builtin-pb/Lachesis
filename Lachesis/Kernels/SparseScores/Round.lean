import Kernels.SparseScores.Evs
import Kernels.SparseScores.Steps
import Kernels.SparseScores.Ring.Window
import Kernels.SparseScores.Ring.Last
import Proofs.Kit.Path
import Proofs.Kit.Cut

/-! # The block's barriers

All threads meet at barrier 0 once, before the loops, and the warps that score at barrier 8, after them.
-/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

/-- Event `e` is `y`, of stage `j` of the `i`-th record of thread `t`, entry `x`'s. -/
structure Do (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (x : Entry) (i j : Nat) (y : Ev Loc) (e : E) : Prop where
  seen : ∃ r, Seen k d runs P ts t i x r
  ev : H.ev e = .own t (t, i) j y

/-- Whether an event is one of Tensor Memory's instructions, which causality does not order with others. -/
def tcEv : Ev Loc → Bool
  | .issue c => c.tcgen05
  | .asyncWait (.tc _) | .fence .tcBefore | .fence .tcAfter => true
  | .acc ⟨_, .rmw _ u _ _⟩ => (u matches .alloc .. | .dealloc .. | .relinquish _)
  | _ => false
theorem Do.tc {k : KLaunch} {d : KDecoded} {runs P : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {t : Thread k} {x : Entry} {i j : Nat} {y : Ev Loc} {e : E} (D : Do k d runs P ts H t x i j y e) : H.tcgen05 e = tcEv y := by
  unfold tcgen05; rw [D.ev]
  cases y with
  | acc a => obtain ⟨fp, op⟩ := a; cases op <;> first | rfl | (rename_i u _ _; cases u <;> rfl)
  | asyncWait w => cases w <;> rfl
  | fence f => cases f <;> rfl
  | _ => rfl

/-- An entry's time in its thread. -/
abbrev Entry.at_ (k : KLaunch) (c : Nat) (x : Entry) : Nat := x.key (past k c)

theorem thr_ext {k : KLaunch} {t u : Thread k} (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) (h3 : ln t = ln u) : t = u := by
  have a : t.2.val / 32 = u.2.val / 32 := h2
  have b : t.2.val % 32 = u.2.val % 32 := h3
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))


/-- The two barriers: which, of how many threads as the text has it, and at which place. -/
def bid (b : Bool) : Fin 16 := if b then 8 else 0
def bnum (b : Bool) : Nat := if b then 384 else 0
def btot (b : Bool) : Nat := if bnum b = 0 then 512 else bnum b
def bkey (K : Nat) (b : Bool) : Nat := if b then 2 * K else 52
theorem btot_eq (b : Bool) : btot b = if b then 384 else 512 := by cases b <;> rfl

abbrev barA (c : Nat) (b : Bool) (u : Val) : Ev Loc := .acc ⟨[.bar c (bid b)], .rmw (.strong (.relaxed, .release) .cta) (.bar (bnum b, none) 0 (btot b) 1) none u⟩
abbrev barW (c : Nat) (b : Bool) (n : Nat) (v : Val) : Ev Loc := .acc ⟨[.bar c (bid b)], .read (.strong .acquire .cta) (.wait (.past n)) v⟩

/-- **The plan of the two barriers**, by block and barrier: one phase each. -/
def gates (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) : Ring.Plan (Nat × Bool) E where
  mode w := .bar (bnum w.2) (btot w.2)
  arr w m p e := m = 0 ∧ ∃ t x i u s, t.1.val = w.1 ∧ p = t.2.val ∧ (w.2 = true → wp t < 12) ∧ x.act = .bar s (bid w.2) (bnum w.2) ∧ Do k d runs P ts H t x i 2 (barA w.1 w.2 u) e
  wait w m q := m = 1 ∧ ∃ t x i n v s, t.1.val = w.1 ∧ (w.2 = true → wp t < 12) ∧ x.act = .bar s (bid w.2) (bnum w.2) ∧ Do k d runs P ts H t x i 3 (barW w.1 w.2 n v) q

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p : Nat} {x x' : Entry} {r r' : Rec} {e e' a q i0 i1 : E} {y y' : Ev Loc} {s : Scope} {b : Bool}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H


/-- A stage with one event has one. -/
theorem only (hs : Seen k d runs P ts t i x r) {y y1 y2 : Ev Loc} {k1 : Nat} (h : r.own[k1]? = some [y]) (h1 : H.ev e = .own t (t, i) k1 y1) (h2 : H.ev e' = .own t (t, i) k1 y2) : e = e' := by
  obtain ⟨name, inj, -, hn, -⟩ := W.he
  obtain ⟨n, j, a, b, c⟩ := Prog.own_name hn h1
  obtain ⟨n', j', a', b', c'⟩ := Prog.own_name hn h2
  cases a; cases a'
  simp only [ownAt, W.in_runs hs.rec_, Option.bind_some, h] at c c'
  rcases j with _ | j <;> rcases j' with _ | j' <;> simp at c c'
  exact inj (b.trans b'.symm)

theorem cta_own (he : H.ev e = .own t (t, i) k' y) : H.ctaOf e = t.1.val := W.he.own_cta he
theorem clu_own (he : H.ev e = .own t (t, i) k' y) : H.cluOf e = t.1.val := by
  obtain ⟨_, _, _, _, _, _, hc, -⟩ := id W.he
  unfold Exec.cluOf
  rw [W.cta_own he, hc]
  exact W.set.clu _
theorem tid_lt (t : Thread k) : t.2.val < 512 := W.set.tid t
theorem thread (c' tid : Nat) (hc : c' < 148) (ht : tid < 512) : ∃ u : Thread k, u.1.val = c' ∧ u.2.val = tid :=
  ⟨(⟨c', by rw [W.set.nctas]; exact hc⟩, ⟨tid, by rw [W.set.nthreads]; exact ht⟩), rfl, rfl⟩

/-- An event that passes its thread's order on: an ordinary one. -/
theorem po_path {i1 k1 : Nat} {y1 : Ev Loc} (h : H.ev e = .own t (t, i) k' y) (h' : H.ev e' = .own t (t, i1) k1 y1) (hlt : i < i1 ∨ i = i1 ∧ k' < k1) (a : H.tcgen05 e = false) (b : H.tcgen05 e' = false) : H.BasePath e e' :=
  (CausalPo.ordinary (W.po h h' hlt) a b).base

/-- What an ordinary event does before another of its thread. -/
theorem path (D : Doo t x i j y e) (D' : Doo t x' i' j' y' e') (h : i < i' ∨ i = i' ∧ j < j') (a : tcEv y = false := by rfl) (b : tcEv y' = false := by rfl) : H.BasePath e e' :=
  W.po_path D.ev D'.ev h (D.tc.trans a) (D'.tc.trans b)

theorem idx (D : Doo t x i j y e) (D' : Doo t x' i' j' y' e') : i < i' ↔ x.at_ k t.1 < x'.at_ k t.1 := by
  obtain ⟨⟨_, h⟩, -⟩ := D; obtain ⟨⟨_, h'⟩, -⟩ := D'; exact W.lt_iff h h'

/-- An entry of the plan before one that has an event has its own, `y` being what its record holds. -/
theorem earlier (D : Doo t x i j y e) (hx : x' ∈ plan t) (hlt : x'.at_ k t.1 < x.at_ k t.1) (h : ∀ r', Is k t x' r' → (r'.own[j']?).bind (·[p]?) = some y') : ∃ i' e', i' < i ∧ Doo t x' i' j' y' e' := by
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨i', r', hi, hs'⟩ := W.past_ hs hx hlt
  obtain ⟨e', he'⟩ := W.there hs' hev (.inl hi) (h r' hs'.is)
  exact ⟨i', e', hi, ⟨_, hs'⟩, he'⟩

theorem fence_ (D : Doo t x i j y e) {f : Fence} (hx : x' ∈ plan t) (ha : x'.act = .fence f) (hlt : x'.at_ k t.1 < x.at_ k t.1) : ∃ i' e', i' < i ∧ Doo t x' i' 0 (.fence f) e' :=
  W.earlier D hx hlt (j' := 0) (p := 0) fun r' h => by unfold Is at h; rw [ha] at h; cases h; rfl


omit W in
theorem lt_at (h : x.ph = 1) (h' : x'.ph = 1) (hn : x.n < x'.n) : x.at_ k c < x'.at_ k c := by unfold Entry.at_ Entry.key; rw [h, h']; omega
theorem off (hs : Seen k d runs P ts t i x r) : Off x := off_ok _ _ _ _ _ (W.wp_lt t) hs.mem
theorem st (hs : Seen k d runs P ts t i x r) : Stands k t.1 (wp t) (ln t) (ln t = Elected k t.1 (wp t)) x := stands _ _ _ _ _ (W.wp_lt t) hs.mem

/-! ## The barriers' words -/

omit W in
theorem bid_inj {b b' : Bool} (h : bid b = bid b') : b = b' := by cases b <;> cases b' <;> first | rfl | (exact absurd h (by decide))

/-- Where a meeting at a barrier stands. -/
theorem bar_entry {q0 : Fin 16} {l n : Nat} (hs : Seen k d runs P ts t i x r) (ha : x.act = .bar l q0 n) : ∃ b, q0 = bid b ∧ n = bnum b ∧ (b = true → wp t < 12) ∧ x.at_ k t.1 = bkey (past k t.1) b := by
  cases W.st hs with
  | start h => unfold BS at h; rw [ha] at h; exact ⟨false, h.2.2.1, h.2.2.2.1, nofun, by unfold Entry.at_ Entry.key bkey; rw [h.1, h.2.2.2.2]; simp⟩
  | fin hw h => unfold BF at h; rw [ha] at h; exact ⟨true, h.2.2.1, h.2.2.2.1, fun _ => hw, by unfold Entry.at_ Entry.key bkey; rw [h.1, h.2.2.2.2]; simp⟩
  | h0 _ _ _ h => unfold H0 at h; rw [ha] at h; exact h.2.elim
  | s0 _ _ _ _ _ h => unfold S0 at h; rw [ha] at h; exact h.2.elim
  | t0 _ _ _ h => unfold T0 at h; rw [ha] at h; exact h.2.elim
  | h12 _ _ _ h => unfold H12 at h; rw [ha] at h; exact h.2.elim
  | s12 _ _ _ _ _ h => unfold S12 at h; rw [ha] at h; exact h.2.elim
  | s13 _ _ _ _ _ h => unfold S13 at h; rw [ha] at h; exact h.2.elim
  | h14 _ _ _ h => unfold H14 at h; rw [ha] at h; exact h.2.elim
  | s14 _ _ _ _ _ h => unfold S14 at h; rw [ha] at h; exact h.2.elim
  | h15 _ _ _ _ h => unfold H15 at h; rw [ha] at h; exact h.2.elim
  | s15 _ _ _ _ _ _ h => unfold S15 at h; rw [ha] at h; exact h.2.elim
  | t15 _ _ _ _ h => unfold T15 at h; rw [ha] at h; exact h.2.elim

omit W in
theorem bar_plan (t : Thread k) (b : Bool) (hw : b = true → wp t < 12) : ∃ y ∈ plan t, (∃ p, y.act = .bar p (bid b) (bnum b)) ∧ y.at_ k t.1 = bkey (past k t.1) b := by
  cases b with
  | false => exact ⟨⟨0, 52, if wp t = 13 ∨ wp t = 14 then 3 else 2, .bar 115 0 0⟩, in_start _ _ _ _ _ (by unfold start; simp), ⟨_, rfl⟩, by simp [Entry.at_, Entry.key, bkey]⟩
  | true =>
    refine ⟨⟨2, 0, 4 + 16 * pre k t.1 (its k t.1), .bar 1840 8 384⟩, ?_, ⟨_, rfl⟩, by simp [Entry.at_, Entry.key, bkey]⟩
    unfold plan prog; rw [ite_eq_left (hw rfl)]; exact List.mem_append_right _ (.head _)

/-- A meeting's record holds an arrival and a wait for the phase that it read. -/
theorem bar_rec {l : Nat} (hs : Seen k d runs P ts t i x r) (ha : x.act = .bar l (bid b) (bnum b)) : ∃ u v, r.own[2]? = some [barA t.1 b u] ∧ r.own[3]? = some [barW t.1 b u.phase v] := by
  have hd := hs.is
  unfold Is at hd; rw [ha] at hd
  cases hd; exact ⟨_, _, rfl, rfl⟩

/-- **What is done at a block's barrier.** -/
theorem gate_at {l : BarId} (hi : ¬H.IsInit e) (hl : H.In e (.bar c l)) : ∃ b, l = bid b ∧ ∃ (t : Thread k) (x : Entry) (i s : Nat), t.1.val = c ∧ (b = true → wp t < 12) ∧ x.act = .bar s (bid b) (bnum b) ∧ ((∃ u, Doo t x i 2 (barA c b u) e) ∨ ∃ n v, Doo t x i 3 (barW c b n v) e) := by
  have nb {c' o n : Nat} (h : Loc.bar c l ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : Loc.bar c l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have hf := ha.word hl' (fun c o h => by rw [sm_eq] at h; cases h) nofun nofun
        obtain ⟨rfl, p, n, hx, h⟩ := ha.at_bar hf
        obtain ⟨b', rfl, rfl, hw, -⟩ := W.bar_entry hs hx
        obtain ⟨fp, op⟩ := b
        simp only at hf; subst hf
        refine ⟨b', rfl, t, x, i, p, rfl, hw, hx, ?_⟩
        rcases h with ⟨rfl, v, ho⟩ | ⟨rfl, q, v, ho⟩ <;> simp only at ho <;> subst ho
        · exact .inl ⟨v, ⟨_, hs⟩, hev⟩
        · exact .inr ⟨q, v, ⟨_, hs⟩, hev⟩
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · subst h; cases List.mem_singleton.1 hl'
    | meet l' o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l' o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl'] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    exfalso
    have hl' : Loc.bar c l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · rw [hw.fp] at hl'
      rcases hw.acc.place hl' with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · rw [sm_eq] at h; cases h
      · cases h
      · cases h
    · rw [h] at hl'; cases List.mem_singleton.1 hl'

/-- The same, at the barrier `b`. -/
theorem gate_at' (hi : ¬H.IsInit e) (hl : H.In e (.bar c (bid b))) : ∃ (t : Thread k) (x : Entry) (i s : Nat), t.1.val = c ∧ (b = true → wp t < 12) ∧ x.act = .bar s (bid b) (bnum b) ∧ ((∃ u, Doo t x i 2 (barA c b u) e) ∨ ∃ n v, Doo t x i 3 (barW c b n v) e) := by
  obtain ⟨b', h, h'⟩ := W.gate_at hi hl
  obtain rfl := bid_inj h; exact h'

theorem gate_init : ∀ e, ¬H.IsInit e → H.In e (.bar c (bid b)) → ∃ z, H.IsInit z ∧ H.In z (.bar c (bid b)) := by
  intro e
  refine Ring.before_induction (G := H) W.ha W.he.finite_noninitial (P := fun e => ¬H.IsInit e → H.In e (.bar c (bid b)) → ∃ z, H.IsInit z ∧ H.In z (.bar c (bid b))) (fun e ih hi hl => ?_) e
  have hr : H.Reads e := by
    obtain ⟨t, x, i, s, -, -, -, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.gate_at' hi hl <;> simp [Exec.Reads, acc?, D.ev, Op.reads]
  obtain ⟨w, hw⟩ := W.ha.wf.rf_total e _ hr hl
  by_cases h : H.IsInit w
  · exact ⟨w, h, (W.ha.wf.rf_wf _ _ _ hw).2.2.1⟩
  · exact ih w (.single (.inr (.inr ⟨_, hw⟩))) h h (W.ha.wf.rf_wf _ _ _ hw).2.2.1

theorem gate_word (hl : H.In e (.bar c (bid b))) (hi : ¬H.IsInit e) : ∃ z, (gates k d runs P ts H).Word H (c, b) z := by
  obtain ⟨z0, ⟨l, v, hz⟩, hzl⟩ := W.gate_init e hi hl
  obtain rfl : l = .bar c (bid b) := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hzl
  have in_z {l : Loc} : H.In z0 l ↔ l = .bar c (bid b) := by simp [Exec.In, Exec.fp, hz]
  have one {a : E} (hi : ¬H.IsInit a) (h : H.In a (.bar c (bid b))) : H.SameFp a z0 ∧ H.obj a := by
    obtain ⟨t, x, i, s, -, -, -, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.gate_at' hi h <;> exact ⟨fun l => by rw [in_z]; simp [Exec.In, Exec.fp, D.ev, Ev.fp], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj, Cond.obj]⟩
  have arr {a : E} (h : (gates k d runs P ts H).Arr (c, b) a) : ¬H.IsInit a ∧ H.In a (.bar c (bid b)) := by
    obtain ⟨m, p, -, t, x, i, u, s, -, -, -, -, D⟩ := h
    exact ⟨not_init_own D.ev, by simp [Exec.In, Exec.fp, D.ev, Ev.fp]⟩
  refine ⟨z0, ⟨_, hzl⟩, by simp [Exec.Writes, hz], by simp [Exec.Reads, acc?, hz], ?_, ?_, fun b _ _ _ => .inl ⟨_, _, hz⟩, fun a h => (one (arr h).1 (arr h).2).1, ?_, ?_⟩
  · change _ = Val.bar ⟨[], _, _, _⟩
    simp [Exec.wv, hz, W.he.initial_value hz, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro a ha ⟨l, h1, h2⟩
    rw [in_z] at h2; subst h2
    by_cases hi : H.IsInit a
    · obtain ⟨l', v', ha'⟩ := hi
      obtain rfl : l' = .bar c (bid b) := by simpa [Exec.In, Exec.fp, ha', eq_comm] using h1
      obtain ⟨name, inj, -, hn, -⟩ := id W.he
      refine .inr (.inl (inj ?_))
      have key {e : E} {v : Val} (h : H.ev e = .init (.bar c (bid b)) v) : name e = .init (.bar c (bid b)) := by
        have h1 := hn e; rw [h] at h1
        cases h2 : name e with
        | init l => rw [h2] at h1; simp [Prog.evAt, Event.mapE] at h1; rw [h1.1]
        | own t i k j => rw [h2] at h1; simp only [Prog.evAt, Option.map_eq_some_iff] at h1; obtain ⟨_, -, h1⟩ := h1; cases h1
        | unit t n u j => rw [h2] at h1; simp [Prog.evAt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Event.mapE] at h1
      rw [key ha', key hz]
    · obtain ⟨t, x, i, s, hc, hw, hx, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.gate_at' hi h1
      · exact .inr (.inr ⟨0, _, rfl, t, x, i, u, s, hc, rfl, hw, hx, D⟩)
      · simp [Exec.Writes, acc?, D.ev, Op.writes] at ha
  · rintro q ⟨m, -, t, x, i, n, v, s, -, -, -, D⟩
    exact (one (not_init_own D.ev) (by simp [Exec.In, Exec.fp, D.ev, Ev.fp])).1
  · intro a h b hr hf hi
    obtain ⟨h1, h2⟩ := one (arr h).1 (arr h).2
    obtain ⟨h3, h4⟩ := one hi ((hf _).2 (in_z.2 rfl))
    exact .inr ⟨h2, h4, fun l => (h1 l).trans (h3 l).symm⟩

theorem gate_once {l l' : Nat} (hs : Seen k d runs P ts t i x r) (ha : x.act = .bar l (bid b) (bnum b)) (hs' : Seen k d runs P ts t i' x' r') (ha' : x'.act = .bar l' (bid b) (bnum b)) : i = i' ∧ x = x' ∧ r = r' := by
  obtain ⟨b1, h1, -, -, h2⟩ := W.bar_entry hs ha
  obtain ⟨b2, h3, -, -, h4⟩ := W.bar_entry hs' ha'
  obtain rfl := bid_inj h1; obtain rfl := bid_inj h3
  exact W.once hs hs' (h2.trans h4.symm)

theorem gate_rules : (gates k d runs P ts H).Rules H where
  finite := W.he.finite_noninitial
  valid w := show 0 < btot w.2 by cases w.2 <;> decide
  word w h := by
    obtain ⟨e, ⟨m, p, -, t, x, i, u, s, -, -, -, -, D⟩ | ⟨m, -, t, x, i, n, v, s, -, -, -, D⟩⟩ := h <;>
      exact W.gate_word (e := e) (by simp [Exec.In, Exec.fp, D.ev, Ev.fp]) (not_init_own D.ev)
  bounds := @fun w m p a h => by
    obtain ⟨-, t, x, i, u, s, -, hp, hw, -, -⟩ := h
    have := W.tid_lt t; have h9 : wp t = t.2.val / 32 := rfl
    change _ < btot w.2; rw [hp, btot_eq]; split
    · have := hw ‹_›; omega
    · omega
  unique h h' := by
    obtain ⟨-, t, x, i, u, s, hc, hp, hw, ha, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨-, t', x', i', u', s', hc', hp', hw', ha', ⟨⟨r', hs'⟩, he'⟩⟩ := h'
    obtain rfl : t = t' := Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext (hp.symm.trans hp'))
    obtain ⟨rfl, rfl, rfl⟩ := W.gate_once hs ha hs' ha'
    obtain ⟨_, _, h3, -⟩ := W.bar_rec hs ha
    exact W.only hs h3 he he'
  seat h h' := by
    obtain ⟨hm, t, x, i, u, s, hc, hp, -, -, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨hm', t', x', i', u', s', hc', hp', -, -, ⟨⟨r', hs'⟩, he'⟩⟩ := h'
    cases he.symm.trans he'
    exact ⟨hm.trans hm'.symm, hp.trans hp'.symm⟩
  update h := by
    obtain ⟨-, t, x, i, u, s, hc, hp, -, -, D⟩ := h
    exact ⟨.thread, .cta, none, u, by simp [acc?, D.ev, Op.mapR]; rfl, trivial⟩
  test := @fun w m q h => by
    obtain ⟨rfl, t, x, i, n, v, s, hc, hw, ha, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨u, v', h2, h3⟩ := W.bar_rec hs ha
    obtain ⟨a, hae⟩ := W.there hs he (.inr ⟨rfl, by decide⟩) (k1 := 2) (j1 := 0) (y1 := barA t.1 w.2 u) (by rw [h2]; rfl)
    have hn : n = u.phase := by
      obtain ⟨r1, j1, hr, hj, -⟩ := W.own he
      rw [W.in_runs hs.rec_] at hr; cases hr
      rw [h3] at hj; rcases j1 with _ | j1 <;> simp at hj; exact hj.2.1.symm
    refine .inr ⟨rfl, 0, _, a, rfl, ⟨rfl, t, x, i, u, s, hc, rfl, hw, ha, ⟨⟨r, hs⟩, by rw [← hc]; exact hae⟩⟩, ?_, ?_⟩
    · exact W.ha.base_cause (W.po_path hae he (.inr ⟨rfl, by decide⟩) (by simp [tcgen05, hae]) (by simp [tcgen05, he])) (proxy_own hae) (proxy_own he)
    · exact ⟨t, (t, i), 3, [.bar w.1 (bid w.2)], .cta, v, by rw [he, hn]; simp [Exec.rv, acc?, hae, Op.rv?]⟩
  reuse h _ := by cases h.1
  floor h := by cases h.1

/-- **Before what a thread does past a barrier, each thread of the barrier has come there**: `a` is its arrival, `q` the thread's wait. -/
theorem gate (D' : Doo u x' i' j' y' e') (b : Bool) (hc : t.1 = u.1) (ht : b = true → wp t < 12) (hu : b = true → wp u < 12) (hx' : bkey (past k u.1) b < x'.at_ k u.1) :
    ∃ x2 i2 u2 a x3 i3 v3 n3 q, x2.at_ k t.1 = bkey (past k t.1) b ∧ Doo t x2 i2 2 (barA u.1 b u2) a ∧ tcEv (barA u.1 b u2) = false ∧ x3.at_ k u.1 = bkey (past k u.1) b ∧ i3 < i' ∧ Doo u x3 i3 3 (barW u.1 b n3 v3) q ∧ H.Before a q ∧ H.BasePath a q := by
  obtain ⟨x0, h0, ⟨l, ha⟩, h1⟩ := bar_plan u b hu
  obtain ⟨⟨r', hs'⟩, hev'⟩ := D'
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs' h0 (by change x0.at_ k u.1 < _; rw [h1]; exact hx')
  obtain ⟨u1, v, h3, h4⟩ := W.bar_rec hsb ha
  obtain ⟨q, hq⟩ := W.there hsb hev' (.inl hlt) (k1 := 3) (j1 := 0) (y1 := barW u.1 b u1.phase v) (by rw [h4]; rfl)
  have hwb : (gates k d runs P ts H).wait (u.1.val, b) 1 q := ⟨rfl, u, x0, ib, _, v, l, rfl, hu, ha, ⟨⟨rb, hsb⟩, hq⟩⟩
  have h9 : wp t = t.2.val / 32 := rfl
  have h8 := W.tid_lt t
  have hlt' : t.2.val < btot b := by
    rw [btot_eq]; split
    · have := ht ‹_›; omega
    · omega
  obtain ⟨a, ⟨-, t', x2, i2, u2, s2, hc2, hp2, hw2, ha2, D2⟩, hbef, hsync⟩ := ((W.gate_rules.good W.ha q).wait hwb).reached 0 Nat.one_pos t.2.val hlt'
  obtain rfl : t = t' := Prod.ext (hc.trans (Fin.ext hc2.symm)) (Fin.ext hp2)
  have hS := (hsync (.of_acc D2.ev hq (.inr ⟨by simp [ScopeIncludes, scope?, acc?, D2.ev, Op.scope?, W.cta_own D2.ev, W.cta_own hq, hc], by simp [ScopeIncludes, scope?, acc?, hq, Op.scope?, W.cta_own D2.ev, W.cta_own hq, hc]⟩))).2
  have hk : x2.at_ k t.1 = bkey (past k t.1) b := by
    obtain ⟨⟨r2, hs2⟩, -⟩ := D2
    obtain ⟨b2, h5, -, -, h6⟩ := W.bar_entry hs2 ha2
    obtain rfl := bid_inj h5; exact h6
  exact ⟨x2, i2, _, a, x0, ib, v, _, q, hk, D2, rfl, h1, hlt, ⟨⟨rb, hsb⟩, hq⟩, hbef, hS.base (not_restrictedFence_acc D2.ev) (not_restrictedFence_acc hq)⟩

/-- **What an ordinary event before a barrier does comes before an ordinary one past it.** -/
theorem gated (D : Doo t x i j y e) (D' : Doo u x' i' j' y' e') (b : Bool) (hc : t.1 = u.1) (ht : b = true → wp t < 12) (hu : b = true → wp u < 12) (hx : x.at_ k t.1 < bkey (past k t.1) b) (hx' : bkey (past k u.1) b < x'.at_ k u.1) (hy : tcEv y = false) (hy' : tcEv y' = false) : H.BasePath e e' := by
  obtain ⟨x2, i2, y2, a, x3, i3, v3, n3, q, h1, D2, h3, h4, h5, D3, -, hp⟩ := W.gate D' b hc ht hu hx'
  exact ((W.path D D2 (.inl ((W.idx D D2).2 (by rw [h1]; exact hx))) hy h3).trans hp).trans (W.path D3 D' (.inl h5) rfl hy')
end Play
end Lachesis.SparseScores.Pf
