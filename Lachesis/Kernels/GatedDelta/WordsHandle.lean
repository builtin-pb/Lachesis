import Kernels.GatedDelta.WordsPool
import Kernels.GatedDelta.HangHead

/-! # Where the Tensor Memory begins is told once

The lane that takes the Tensor Memory writes its first byte into the
shared memory, before it comes to the second barrier. Whoever reads it
has passed that barrier. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded}

theorem handle_mem {c : Nat} {l : Loc} : l ∈ handle c ↔ ∃ j < 4, l = sm c (560 + j) := by simp [handle, eq_comm]

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs bt : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {e e' : H.E} {l : Loc} {c : Fin k.nctas}

/-- The write of the handle, and a reading of it. -/
def Tells (c : Fin k.nctas) (t : Thread k) (i : Nat) (e : H.E) : Prop := t.1 = c ∧ ln t = 0 ∧ (∃ x, L.At t i x ∧ L.Special t i x .take) ∧
  (∃ n, H.X.ev e = .own t (t, i) 4 (.acc ⟨handle c, .write .weak n⟩)) ∧ Protocol.name H e = .own t i 4 0
def Asks (c : Fin k.nctas) (t : Thread k) (i : Nat) (e : H.E) : Prop := t.1 = c ∧ (wp t ≤ 8 ∨ wp t = 10) ∧ (∃ x, L.At t i x) ∧ .bar .alloc ∉ (L.due t i).beats ∧
  ∃ v, H.X.ev e = .own t (t, i) 0 (.acc ⟨handle c, .read .weak .ret v⟩)

theorem handle_use (kept : P.Kept bt) (all : ∀ t i, H.Here t i) (hh : l ∈ handle c) (hl : H.X.In e l) (hi : ¬H.X.IsInit e) :
    ∃ t i, L.Tells c t i e ∨ L.Asks c t i e := by
  obtain ⟨j, hj, rfl⟩ := handle_mem.1 hh
  obtain ⟨t, i, x, hx, K⟩ := L.kind hi
  have mark {op : MbOp} (tk : x.act.tick = some op) : (Halt.journal h kept t.1).markAt t i op := ⟨rfl, _, (hx.mark (all t i)).2.1, tk⟩
  have no {c' : Nat} {w : MbWord} (hw : w ∈ seeds) (h : sm c (560 + j) ∈ mb c' w.off) : False := by
    obtain ⟨n, hn, e⟩ := mb_mem.1 h
    have := seeds_exact.2.2 w hw
    simp [sm] at e; omega
  refine ⟨t, i, ?_⟩
  cases K with
  | own ev is =>
    rename_i y
    rw [Exec.In, Exec.fp, ev] at hl
    cases y with
    | acc => have := (is.2.calm hl nofun).2; omega
    | meet => exact is.elim
    | _ => simp [Ev.fp] at hl
  | unit ev from_ is => rw [Exec.In, Exec.fp, ev] at hl; have := (is.2.calm hl nofun).2; omega
  | meet ev is =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := is <;> simp [Ev.fp, sm] at hl
  | handle who past _ ev =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨_, -, e⟩ := handle_mem.1 hl
    simp [sm] at e
    obtain rfl : t.1 = c := Fin.ext e.1.symm
    exact .inr ⟨rfl, who, ⟨x, hx⟩, past, _, ev⟩
  | seed hw ev => rw [Exec.In, Exec.fp, ev] at hl; exact (no hw hl).elim
  | test tick hn =>
    obtain ⟨_, ev⟩ := (hx.record tick).test hn; rw [Exec.In, Exec.fp, ev] at hl
    exact (no (mem_seeds _ (Protocol.Journal.present.live (J := Halt.journal h kept t.1) (.inr (.inr ⟨_, _, t, i, mark tick, hn⟩))).1) hl).elim
  | @mark op tick hn =>
    rw [Exec.In, fp_mark (hx.record tick) hn] at hl
    refine (no (mem_seeds _ (Protocol.Journal.present.live (J := Halt.journal h kept t.1) ?_).1) hl).elim
    cases op with
    | wait => exact .inr (.inl ⟨_, _, t, i, mark tick, hn⟩)
    | arrive => exact .inl ⟨_, _, _, t, i, mark tick, hn⟩
  | @tail b p y is ev at_ =>
    obtain ⟨j', v, hy, -, hn⟩ := at_
    rw [Exec.In, Exec.fp, ev] at hl
    have mem := staged hy
    cases b with
    | take =>
      simp only [Beat.tail, Tree.allocTail] at mem hy
      split at mem <;> rename_i h0 <;> simp at mem
      · rw [ite_eq_left h0] at hy
        rcases p with _ | _ | _ | _ | _ | p <;> rcases j' with _ | j' <;> simp at hy <;> subst hy
        · simp [Ev.fp, sm] at hl
        · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; cases e
        · obtain ⟨_, -, e⟩ := handle_mem.1 hl
          simp [sm] at e
          obtain rfl : t.1 = c := Fin.ext e.1.symm
          exact .inl ⟨rfl, h0, ⟨x, hx, is⟩, ⟨_, ev⟩, hn⟩
        · simp [Ev.fp, sm] at hl
        · simp [Ev.fp, sm] at hl
      · subst mem; simp [Ev.fp, sm] at hl
    | free =>
      simp only [Beat.tail] at mem
      split at mem <;> simp at mem
      rcases mem with rfl | rfl
      · simp [Ev.fp, sm] at hl
      · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; cases e
    | give => simp only [Beat.tail] at mem; split at mem <;> simp at mem; subst mem; simp [Ev.fp, sm] at hl
    | regs => simp [Beat.tail] at mem; subst mem; simp [Ev.fp, sm] at hl
    | bar z => simp [Beat.tail, barEvs] at mem; rcases mem with rfl | rfl <;> simp [Ev.fp, sm] at hl
    | _ => simp [Beat.tail] at mem

variable {L} {t t' : Thread k} {i i' : Nat}

theorem Tells.once (pools : Pools bs) (T : L.Tells c t i e) (T' : L.Tells c t' i' e') : e = e' := by
  obtain ⟨hc, h0, ⟨x, hx, sp⟩, -, hn⟩ := T
  obtain ⟨hc', h0', ⟨x', hx', sp'⟩, -, hn'⟩ := T'
  obtain ⟨w, r⟩ := sp.step pools hx rfl
  obtain ⟨w', r'⟩ := sp'.step pools hx' rfl
  obtain rfl : t = t' := by
    refine Prod.ext (hc.trans hc'.symm) (Fin.ext ?_)
    unfold wp ln at *; omega
  refine Protocol.name_inj H (hn.trans (Eq.trans ?_ hn'.symm))
  rcases Nat.lt_trichotomy i i' with lt | rfl | lt
  · have := (sp.later sp' hx' (f := Beat.tmem) rfl lt).length_le; rw [r, r'] at this; simp [Beat.after] at this
  · rfl
  · have := (sp'.later sp hx (f := Beat.tmem) rfl lt).length_le; rw [r, r'] at this; simp [Beat.after] at this

/-- Whoever asks has been told. -/
theorem Asks.told (tuned : Tuned bs) (pools : Pools bs) (A : L.Asks c t i e) : ∃ u n w, L.Tells c u n w ∧ H.X.Cause w e := by
  obtain ⟨hc, who, ⟨x, hx⟩, past, v, ev⟩ := A
  have ahead {u : Thread k} (hw : (Bar.alloc.seat (wp u)).isSome) : L.ahead u .alloc 0 = 1 := by
    obtain ⟨pre, rest, e, h1, h2⟩ := tuned.alloc u.1 (wp u) (H.setup.wp_lt u) hw
    rw [Ledger.ahead, L.first, e, List.count_append, List.count_cons_self, List.count_eq_zero.2 h2, List.count_eq_zero.2 fun m => by rcases h1 _ m with h | h <;> cases h]
  have mine : (Bar.alloc.seat (wp t)).isSome := by unfold Bar.seat; split_ifs <;> first | rfl | omega
  have zero : L.ahead t .alloc i = 0 := List.count_eq_zero.2 past
  obtain ⟨j, lt, y, hy, -, sp, one⟩ := L.round (z := .alloc) (n := 0) hx.le zero.le (by rw [ahead mine]; exact Nat.one_pos)
  obtain ⟨_, _, r⟩ := sp.own
  obtain ⟨q, hq⟩ := H.earlier ev (.inl lt) (n := 3) (j := 0) (z := passage .alloc t.1 y) (by rw [ownAt, hy.runs, r]; rfl)
  have W : (L.plan .alloc t.1).wait () 1 q := ⟨t, j, y, ⟨0, rfl, rfl, hy, sp, by rw [one, ahead mine]⟩, hq⟩
  obtain ⟨a, ⟨u, i', x', turn, ⟨s, hs, seat⟩, ha⟩, -, heard⟩ := (((L.bar_rules tuned.fit (z := .alloc) t.1).good H.ok q).wait W).reached 0 Nat.one_pos 128 (by change 128 < Bar.size .alloc; decide)
  have lu : ln u < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨u4, u0⟩ : wp u = 4 ∧ ln u = 0 := by unfold Bar.seat at hs; split_ifs at hs <;> simp at hs <;> omega
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by obtain ⟨_, _, _, _, _, hcta, _⟩ := id H.graph; rw [hcta]; rfl
  -- before its arrival the lane has told
  obtain ⟨A, R, e1, e2⟩ := pools.soon u.1
  have sub := L.suffix (t := u) (Nat.zero_le i') turn.at_.le
  have total : L.ahead u .alloc 0 = 1 := ahead (by rw [u4]; rfl)
  have first : (L.due u 0).beats = A ++ .take :: R := by rw [L.first, u4, e1]
  have cnt := turn.special.ahead
  have rnd := turn.round
  obtain ⟨n, ln', y', hy', -, e3, e4⟩ := L.passed (t := u) (b := .take) (r := R) (i := i') ⟨A, first.symm⟩ turn.at_.le (Nat.le_of_lt_succ (Nat.lt_of_not_le fun le => by
    have := List.suffix_of_suffix_length_le ⟨A, first.symm⟩ sub le
    rw [turn.special.now, List.suffix_cons_iff] at this
    rcases this with e | s
    · cases (List.cons.inj e).1
    · have := List.count_pos_iff.2 (s.subset (.tail _ e2))
      unfold Ledger.ahead at *; omega))
  have sp' : L.Special u n y' .take := by
    rcases hy'.special L (hy'.one (by rw [e3, e4]) rfl) with ⟨b, sp⟩ | ⟨bs', e5, -⟩
    · obtain rfl : b = .take := by have := sp.now; rw [e3] at this; exact (List.cons.inj this).1.symm
      exact sp
    · rw [e3] at e5; cases (List.cons.inj e5).1
  obtain ⟨pc, arg, p, -, r'⟩ := sp'.recd
  obtain ⟨w, hw⟩ := H.earlier ha (.inl ln') (n := 4) (j := 0) (z := .acc ⟨handle u.1, .write .weak (32 * p.num 0)⟩) (by
    rw [ownAt, hy'.runs, r']; simp only [Beat.tail, Tree.allocTail, u0, ite_true]; rfl)
  have uc : u.1 = t.1 := Fin.ext turn.blk
  have name : Protocol.name H w = .own u n 4 0 := by
    obtain ⟨i2, j2, e, hn, hj⟩ := Prog.own_name (Protocol.names H) hw
    obtain rfl := (Prod.mk.inj e).2
    rw [ownAt, hy'.runs, r'] at hj
    simp only [Beat.tail, Tree.allocTail, u0, ite_true] at hj
    cases j2 with
    | zero => exact hn
    | succ => simp [Tree.met] at hj
  refine ⟨u, n, w, ⟨uc.trans hc, u0, ⟨y', hy', sp'⟩, ⟨_, by rw [hw, uc, hc]⟩, name⟩, ?_⟩
  have str : H.X.MorallyStrong a q := .of_acc ha hq (.inr ⟨.of_cta (by simp [Exec.ctaOf, Exec.thOf, ha, hq, cta, uc]) (by simp [Exec.strong, Exec.scope?, Exec.acc?, ha, arrival, Op.scope?]),
    .of_cta (by simp [Exec.ctaOf, Exec.thOf, ha, hq, cta, uc]) (by simp [Exec.strong, Exec.scope?, Exec.acc?, hq, passage, Op.scope?])⟩)
  have nf {t : Thread k} {r j x} {e : H.E} (h : H.X.ev e = .own t r j (.acc x)) : ¬H.X.IsRestrictedFence e := not_restrictedFence_acc h
  have p1 : H.X.CausalPo w a := .ordinary (H.po hw ha (.inl ln')) (by simp [Exec.tcgen05, hw]) (by simp [Exec.tcgen05, ha, arrival])
  have p2 : H.X.CausalPo q e := .ordinary (H.po hq ev (.inl lt)) (by simp [Exec.tcgen05, hq, passage]) (by simp [Exec.tcgen05, ev])
  exact (H.ok.base_cause ((p1.base.trans ((heard str).2.base (nf ha) (nf hq))).trans p2.base) (proxy_own hw) (proxy_own ev))

variable (L) in
include L in
/-- **A byte of the handle is used well.** -/
theorem protect_handle (tuned : Tuned bs) (pools : Pools bs) (kept : P.Kept bt) (all : ∀ t i, H.Here t i) {done : Prop} (hh : l ∈ handle c) : H.X.Protected l done := by
  obtain ⟨_, _, _, _, _, hcta, _, space, home, _⟩ := id H.graph
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by rw [hcta]; rfl
  refine .of_data (T := fun e => ∃ t i, L.Tells c t i e ∨ L.Asks c t i e) H.ok (fun hi _ hl => L.handle_use kept all hh hl hi) (fun _ _ hi hl => ?_) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨l', v, ev⟩ := hi
    obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, ev] using hl
    obtain ⟨_, hz⟩ := H.initial l
    rw [Exec.wv, H.graph.init_unique ev hz, hz]
    obtain ⟨_, _, rfl⟩ := handle_mem.1 hh
    rfl
  · rintro e ⟨t, i, ⟨-, -, -, ⟨_, ev⟩, -⟩ | ⟨-, -, -, -, _, ev⟩⟩
    exacts [.write ev, .read ev]
  · rintro e ⟨t, i, ⟨hc, -, -, ⟨_, ev⟩, -⟩ | ⟨hc, -, -, -, _, ev⟩⟩ - <;>
      · obtain ⟨_, _, rfl⟩ := handle_mem.1 hh
        simp only [Exec.originCta, Exec.ctaOf, Exec.thOf, ev, cta, home, hc]; rfl
  · rintro e ⟨t, i, ⟨-, -, -, ⟨n, ev⟩, -⟩ | ⟨-, -, -, -, _, ev⟩⟩ w
    · exact ⟨n, by simp [Exec.wv, Exec.acc?, ev, Op.mapR]⟩
    · simp [Exec.Writes, Exec.acc?, ev, Op.writes] at w
  · rintro e x ⟨t, i, T | A⟩ ⟨t', i', T' | A'⟩ - - w ne -
    · exact (ne (T.once pools T')).elim
    · obtain ⟨_, _, w, T', cause⟩ := A'.told tuned pools
      exact .inl (T.once pools T' ▸ cause)
    all_goals obtain ⟨-, -, -, -, _, ev⟩ := A; simp [Exec.Writes, Exec.acc?, ev, Op.writes] at w
  · rintro e ⟨t, i, T | A⟩ - rd
    · obtain ⟨-, -, -, ⟨_, ev⟩, -⟩ := T; simp [Exec.Reads, Exec.acc?, ev, Op.reads] at rd
    · obtain ⟨u, n, w, T, cause⟩ := A.told tuned pools
      obtain ⟨-, -, -, ⟨_, ev⟩, -⟩ := id T
      obtain ⟨-, -, -, -, _, ev'⟩ := A
      exact ⟨w, ⟨u, n, .inl T⟩, by simp [Exec.Writes, Exec.acc?, ev, Op.writes], by rw [Exec.In, Exec.fp, ev]; exact hh, by rintro rfl; rw [ev] at ev'; simp at ev', cause⟩

end Ledger
end Paths
end Lachesis.GatedDelta
