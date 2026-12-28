import Kernels.MoeGemmSecond.Next

/-! # The block's two barriers

Four warps meet at barrier 8 twice a round, before and after writing a store buffer. Every thread of the block comes once to barrier 0 before leaving.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

/-- The place in a round of the `N`-th meeting at barrier 8. -/
def eightAt (N : Nat) : Nat := 64 * (N / 2) + 5 + 12 * (N % 2)

def barAt (eight : Bool) (N : Nat) : Nat := if eight then eightAt N else N

abbrev barA (eight : Bool) (c : Nat) (u : Val) : Ev Loc := .acc ⟨[.bar c (barId eight)], .rmw (.strong (.relaxed, .release) .cta) (.bar (barCount eight, none) 0 (barSize eight) 1) none u⟩
abbrev barW (eight : Bool) (c n : Nat) (v : Val) : Ev Loc := .acc ⟨[.bar c (barId eight)], .read (.strong .acquire .cta) (.wait (.past n)) v⟩

/-- Each barrier has one seat per participating lane. -/
def barP (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) (eight : Bool) : GemmListener.Ring.Plan Nat E where
  mode _ := .bar (barCount eight) (barSize eight)
  arr c m p e := ∃ t x i u, t.1.val = c ∧ (eight = true → 3 < wp t) ∧ x.ph = (if eight then 1 else 2) ∧ x.n = barAt eight m ∧ p = t.2.val - barCount eight ∧ (∃ l, x.act = .bar l eight) ∧ Do k d runs P ts H t x i 2 (barA eight c u) e
  wait c m q := ∃ t x i n v j, m = j + 1 ∧ t.1.val = c ∧ (eight = true → 3 < wp t) ∧ x.ph = (if eight then 1 else 2) ∧ x.n = barAt eight j ∧ (∃ l, x.act = .bar l eight) ∧ Do k d runs P ts H t x i 3 (barW eight c n v) q

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p N : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
variable {eight : Bool}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- Where a meeting stands. -/
theorem bar_entry {l : Nat} (hs : Seen k d runs P ts t i x r) (ha : x.act = .bar l eight) : (eight = true → 3 < wp t) ∧ x.ph = (if eight then 1 else 2) ∧ ∃ N, (if eight then N / 2 < 8 * its k t.1 else N = 0) ∧ x.n = barAt eight N := by
  cases stands _ _ _ _ hs.mem with
  | s0 h0 _ _ _ h => unfold B0 at h; rw [ha] at h; exact h.2.elim
  | s1 _ _ _ _ h => unfold B1 at h; rw [ha] at h; exact h.2.elim
  | s2 h0 _ _ h => unfold B2 at h; rw [ha] at h; exact h.2.elim
  | sR _ _ _ _ _ h => unfold BR at h; rw [ha] at h; exact h.2.elim
  | s3 h0 r hr h =>
    unfold B3 at h; rw [ha] at h
    obtain ⟨h1, rfl, h | h⟩ := h
    · exact ⟨fun _ => h0, h1, 2 * r, by simp only [↓reduceIte]; omega, by simp only [barAt, eightAt, ↓reduceIte]; omega⟩
    · exact ⟨fun _ => h0, h1, 2 * r + 1, by simp only [↓reduceIte]; omega, by simp only [barAt, eightAt, ↓reduceIte]; omega⟩
  | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
  | fin h =>
    unfold BF at h; rw [ha] at h
    obtain ⟨h1, rfl, hn⟩ := h
    exact ⟨nofun, h1, 0, rfl, hn⟩
  | elect _ h | eR _ _ h | d0 _ _ _ _ h | d1 _ _ _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha

theorem bar_plan (hw : eight = true → 3 < wp t) (hN : if eight then N / 2 < 8 * its k t.1 else N = 0) : ∃ y ∈ plan t, (∃ l, y.act = .bar l eight) ∧ y.ph = (if eight then 1 else 2) ∧ y.n = barAt eight N := by
  cases eight
  · change N = 0 at hN; subst N
    obtain ⟨m, hm⟩ := has_fin k t.1 (wp t) (ln t = Elected k t.1 (wp t))
    exact ⟨⟨2, 0, m, .bar 1730 false⟩, hm _ (by unfold fin; simp), ⟨_, rfl⟩, rfl, rfl⟩
  have hw := hw rfl
  change N / 2 < 8 * its k t.1 at hN
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · exact ⟨⟨1, 64 * (N / 2) + 5, 5 + (if wp t = 4 then 12 else 11) * (N / 2), .bar (pick [1348, 1393, 1441, 1488, 1536, 1583, 1631, 1679] (N / 2 % 8)) true⟩, in3 k _ _ _ hw hN (by unfold step3; simp), ⟨_, rfl⟩, rfl, by simp only [barAt, eightAt, ↓reduceIte]; omega⟩
  · exact ⟨⟨1, 64 * (N / 2) + 17, 5 + (if wp t = 4 then 12 else 11) * (N / 2) + 9, .bar (pick [1369, 1415, 1463, 1510, 1558, 1605, 1653, 1705] (N / 2 % 8)) true⟩, in3 k _ _ _ hw hN (by unfold step3; simp), ⟨_, rfl⟩, rfl, by simp only [barAt, eightAt, ↓reduceIte]; omega⟩

/-- A meeting's record holds an arrival and a wait for the phase that it read. -/
theorem bar_rec {l : Nat} (hs : Seen k d runs P ts t i x r) (ha : x.act = .bar l eight) : ∃ u v, r.own[2]? = some [barA eight t.1 u] ∧ r.own[3]? = some [barW eight t.1 u.phase v] := by
  have hd := hs.is
  unfold Is at hd; rw [ha] at hd
  cases hd; exact ⟨_, _, rfl, rfl⟩

omit W in
private theorem bar_inj {a b} (h : barId a = barId b) : a = b := by cases a <;> cases b <;> first | rfl | (revert h; decide)

/-- **What is done at a block's barrier.** -/
theorem bar_at (hi : ¬H.IsInit e) (hl : H.In e (.bar c (barId eight))) : ∃ (t : Thread k) (x : Entry) (i : Nat), t.1.val = c ∧ (eight = true → 3 < wp t) ∧ x.ph = (if eight then 1 else 2) ∧ (∃ l, x.act = .bar l eight) ∧ (∃ N, (if eight then N / 2 < 8 * its k c else N = 0) ∧ x.n = barAt eight N) ∧ ((∃ u, Doo t x i 2 (barA eight c u) e) ∨ ∃ n v, Doo t x i 3 (barW eight c n v) e) := by
  have nb {c' o n : Nat} (h : Loc.bar c (barId eight) ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : Loc.bar c (barId eight) ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have hf := ha.word hl' (fun c o h => by rw [sm_eq] at h; cases h) nofun
        generalize hx : x.act = a at ha
        cases ha <;> simp only [List.cons.injEq, and_true, Loc.bar.injEq, reduceCtorEq] at hf
        case barA =>
          obtain ⟨rfl, hId⟩ := hf
          apply bar_inj at hId
          subst eight
          obtain ⟨h1, h2, h3⟩ := W.bar_entry hs hx
          exact ⟨t, x, i, rfl, h1, h2, ⟨_, hx⟩, h3, .inl ⟨_, ⟨_, hs⟩, hev⟩⟩
        case barW =>
          obtain ⟨rfl, hId⟩ := hf
          apply bar_inj at hId
          subst eight
          obtain ⟨h1, h2, h3⟩ := W.bar_entry hs hx
          exact ⟨t, x, i, rfl, h1, h2, ⟨_, hx⟩, h3, .inr ⟨_, _, ⟨_, hs⟩, hev⟩⟩
        case mat hf' => obtain ⟨_, _, _, _, h⟩ := mem_stFps hf'; subst h; exact (nb hl').elim
        case cells =>
          have h (c' : Nat) (h : Loc.bar c (barId eight) ∈ cells c') : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; cases h
          exact ((List.mem_append.1 hl').elim (h _) (h _)).elim
        case freeCells => obtain ⟨_, _, _, _, h⟩ := mem_cells.1 hl'; cases h
        all_goals exact (nb hl').elim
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
    have hl' : Loc.bar c (barId eight) ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · rw [hw.fp] at hl'
      rcases hw.acc.place hl' with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
      · rw [sm_eq] at h; cases h
      · cases h
      · cases h
    · rw [h] at hl'; cases List.mem_singleton.1 hl'

theorem eight_inj (h : eightAt m = eightAt n) : m = n := by unfold eightAt at h; omega

/-- A read of the barrier's word reads from what was there at the start, in the end. -/
theorem bar_init : ∀ e, ¬H.IsInit e → H.In e (.bar c (barId eight)) → ∃ z, H.IsInit z ∧ H.In z (.bar c (barId eight)) := by
  intro e
  refine GemmListener.Ring.before_induction (G := H) W.ha W.he.finite_noninitial (P := fun e => ¬H.IsInit e → H.In e (.bar c (barId eight)) → ∃ z, H.IsInit z ∧ H.In z (.bar c (barId eight))) (fun e ih hi hl => ?_) e
  have hr : H.Reads e := by
    obtain ⟨t, x, i, -, -, -, -, -, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.bar_at hi hl <;> simp [Exec.Reads, acc?, D.ev, Op.reads]
  obtain ⟨w, hw⟩ := W.ha.wf.rf_total e _ hr hl
  by_cases h : H.IsInit w
  · exact ⟨w, h, (W.ha.wf.rf_wf _ _ _ hw).2.2.1⟩
  · exact ih w (.single (.inr (.inr ⟨_, hw⟩))) h h (W.ha.wf.rf_wf _ _ _ hw).2.2.1

theorem bar_word (hl : H.In e (.bar c (barId eight))) (hi : ¬H.IsInit e) : ∃ z, (barP k d runs P ts H eight).Word H c z := by
  obtain ⟨z0, ⟨l, v, hz⟩, hzl⟩ := W.bar_init e hi hl
  obtain rfl : l = .bar c (barId eight) := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hzl
  have in_z {l : Loc} : H.In z0 l ↔ l = .bar c (barId eight) := by simp [Exec.In, Exec.fp, hz]
  have one {a : E} (hi : ¬H.IsInit a) (h : H.In a (.bar c (barId eight))) : H.SameFp a z0 ∧ H.obj a := by
    obtain ⟨t, x, i, -, -, -, -, -, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.bar_at hi h <;> exact ⟨fun l => by rw [in_z]; simp [Exec.In, Exec.fp, D.ev, Ev.fp], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj, Cond.obj]⟩
  have arr {a : E} (h : (barP k d runs P ts H eight).Arr c a) : ¬H.IsInit a ∧ H.In a (.bar c (barId eight)) := by
    obtain ⟨m, p, t, x, i, u, -, -, -, -, -, -, D⟩ := h
    exact ⟨not_init_own D.ev, by simp [Exec.In, Exec.fp, D.ev, Ev.fp]⟩
  refine ⟨z0, ⟨_, hzl⟩, by simp [Exec.Writes, hz], by simp [Exec.Reads, acc?, hz], ?_, ?_, fun b _ _ _ => .inl ⟨_, _, hz⟩, fun a h => (one (arr h).1 (arr h).2).1, ?_, ?_⟩
  · change _ = Val.bar ⟨[], _, _, _⟩
    simp [Exec.wv, hz, W.he.initial_value hz, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro a ha ⟨l, h1, h2⟩
    rw [in_z] at h2; subst h2
    by_cases hi : H.IsInit a
    · obtain ⟨l', v', ha'⟩ := hi
      obtain rfl : l' = .bar c (barId eight) := by simpa [Exec.In, Exec.fp, ha', eq_comm] using h1
      obtain ⟨name, inj, -, hn, -⟩ := id W.he
      refine .inr (.inl (inj ?_))
      have key {e : E} {v : Val} (h : H.ev e = .init (.bar c (barId eight)) v) : name e = .init (.bar c (barId eight)) := by
        have h1 := hn e; rw [h] at h1
        cases h2 : name e with
        | init l => rw [h2] at h1; simp [Prog.evAt, Event.mapE] at h1; rw [h1.1]
        | own t i k j => rw [h2] at h1; simp only [Prog.evAt, Option.map_eq_some_iff] at h1; obtain ⟨_, -, h1⟩ := h1; cases h1
        | unit t n u j => rw [h2] at h1; simp [Prog.evAt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Event.mapE] at h1
      rw [key ha', key hz]
    · obtain ⟨t, x, i, hc, hw, hph, hb8, ⟨N, -, hN⟩, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.bar_at hi h1
      · exact .inr (.inr ⟨N, _, t, x, i, u, hc, hw, hph, hN, rfl, hb8, D⟩)
      · simp [Exec.Writes, acc?, D.ev, Op.writes] at ha
  · rintro q ⟨m, t, x, i, n, v, j, -, -, -, -, -, -, D⟩
    exact (one (not_init_own D.ev) (by simp [Exec.In, Exec.fp, D.ev, Ev.fp])).1
  · intro a h b hr hf hi
    obtain ⟨h1, h2⟩ := one (arr h).1 (arr h).2
    obtain ⟨h3, h4⟩ := one hi ((hf _).2 (in_z.2 rfl))
    exact .inr ⟨h2, h4, fun l => (h1 l).trans (h3 l).symm⟩

theorem bar_rules (eight : Bool) : (barP k d runs P ts H eight).Rules H where
  finite := W.he.finite_noninitial
  valid _ := by change 0 < barSize eight; cases eight <;> decide
  word c h := by
    obtain ⟨e, ⟨m, p, t, x, i, u, -, -, -, -, -, -, D⟩ | ⟨m, t, x, i, n, v, j, -, -, -, -, -, -, D⟩⟩ := h <;>
      exact W.bar_word (e := e) (by simp [Exec.In, Exec.fp, D.ev, Ev.fp]) (not_init_own D.ev)
  bounds h := by
    obtain ⟨t, x, i, u, -, hw, -, -, hp, -, -⟩ := h
    have := W.lt8 t; have : wp t = t.2.val / 32 := rfl
    change _ < barSize eight; rw [hp]; cases eight <;> simp [barCount, barSize] at hw ⊢ <;> omega
  unique h h' := by
    obtain ⟨t, x, i, u, hc, hw, hph, hn, hp, ⟨l, ha⟩, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨t', x', i', u', hc', hw', hph', hn', hp', -, ⟨⟨r', hs'⟩, he'⟩⟩ := h'
    have h1 : wp t = t.2.val / 32 := rfl
    have h2 : wp t' = t'.2.val / 32 := rfl
    obtain rfl : t = t' := Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext (by cases eight <;> simp [barCount] at hp hp' hw hw' <;> omega))
    obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hph, hph', hn, hn'])
    obtain ⟨_, _, h3, -⟩ := W.bar_rec hs ha
    exact W.only hs h3 he he'
  seat h h' := by
    obtain ⟨t, x, i, u, hc, hw, hph, hn, hp, -, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨t', x', i', u', hc', hw', hph', hn', hp', -, ⟨⟨r', hs'⟩, he'⟩⟩ := h'
    cases he.symm.trans he'
    cases hs.tag.symm.trans hs'.tag
    refine ⟨?_, hp.trans hp'.symm⟩
    cases eight
    · exact hn.symm.trans hn'
    · exact W.eight_inj (hn.symm.trans hn')
  update h := by
    obtain ⟨t, x, i, u, hc, hw, hph, hn, hp, -, D⟩ := h
    exact ⟨.thread, .release, .cta, none, u, by simp [acc?, D.ev, Op.mapR]; rfl, trivial⟩
  test h := by
    obtain ⟨t, x, i, n, v, j, rfl, hc, hw, hph, hn, ⟨l, ha⟩, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨u, v', h2, h3⟩ := W.bar_rec hs ha
    obtain ⟨a, hae⟩ := W.there hs he (.inr ⟨rfl, by decide⟩) (k1 := 2) (j1 := 0) (y1 := barA eight t.1 u) (by rw [h2]; rfl)
    have hn : n = u.phase := by
      obtain ⟨r1, j1, hr, hj, -⟩ := W.own he
      rw [W.in_runs hs.rec_] at hr; cases hr
      rw [h3] at hj; rcases j1 with _ | j1 <;> simp at hj; exact hj.2.1.symm
    subst hc
    refine .inr ⟨rfl, j, _, a, rfl, ⟨t, x, i, u, rfl, hw, hph, ‹_›, rfl, ⟨l, ha⟩, ⟨⟨r, hs⟩, hae⟩⟩, ?_, ?_⟩
    · exact W.ha.base_cause (W.po_path hae he (.inr ⟨rfl, by decide⟩) (by simp [tcgen05, hae]) (by simp [tcgen05, he])) (proxy_own hae) (proxy_own he)
    · exact ⟨t, (t, i), 3, [.bar t.1 (barId eight)], .acquire, .cta, v, by rw [he, hn]; simp [Exec.rv, acc?, hae, Op.rv?]⟩
  reuse := @fun c m p a h E1 => by
    obtain ⟨t, x, i, u, rfl, hw, hph, hn, -, ⟨l, ha⟩, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨-, -, N, hN, hn'⟩ := W.bar_entry hs ha
    cases eight
    · change N = 0 at hN; change x.n = N at hn'; change x.n = m + 1 at hn; omega
    change N / 2 < 8 * its k t.1 at hN
    change x.n = eightAt N at hn'
    change x.n = eightAt (m + 1) at hn
    have e := W.eight_inj (hn.symm.trans hn'); subst e
    obtain ⟨y, hy, ⟨l', ha'⟩, h1, h2⟩ := W.bar_plan (eight := true) (N := m) hw (by simp only [↓reduceIte]; omega)
    obtain ⟨i', r', hlt, hs'⟩ := W.past_ hs hy (by unfold Entry.key; rw [h1, h2, hph, hn]; simp only [barAt, eightAt, ↓reduceIte]; omega)
    obtain ⟨u', v', h3, h4⟩ := W.bar_rec hs' ha'
    obtain ⟨q, hq⟩ := W.there hs' he (.inl hlt) (k1 := 3) (j1 := 0) (y1 := barW true t.1 u'.phase v') (by rw [h4]; rfl)
    exact ⟨q, ⟨t, y, i', _, v', m, rfl, rfl, hw, h1, h2, ⟨l', ha'⟩, ⟨⟨r', hs'⟩, hq⟩⟩, .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]), W.po hq he (.inl hlt), .inl (by simp [Exec.acq, Exec.acc?, hq, Op.acq])⟩))⟩
  floor _ h := by cases h

/-- A lane past a meeting has returned from it. -/
theorem bar_waited (D' : Doo u x' i' j' y' e') (hw' : eight = true → 3 < wp u)
    (hx' : x'.at_ k u.1 > (if eight then 1 else 2) * past k u.1 + barAt eight N)
    (hN : if eight then N / 2 < 8 * its k u.1 else N = 0) :
    ∃ x0 ib v b n, ib < i' ∧ x0.ph = (if eight then 1 else 2) ∧ x0.n = barAt eight N ∧ Doo u x0 ib 3 (barW eight u.1 n v) b ∧ (barP k d runs P ts H eight).wait u.1 (N + 1) b := by
  obtain ⟨x0, h0, ⟨l, ha⟩, h1, h2⟩ := W.bar_plan hw' hN
  obtain ⟨⟨r', hs'⟩, hev'⟩ := D'
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs' h0 (by unfold Entry.at_ Entry.key at hx'; unfold Entry.key; rw [h1, h2]; exact hx')
  obtain ⟨u1, v, h3, h4⟩ := W.bar_rec hsb ha
  obtain ⟨b, hb⟩ := W.there hsb hev' (.inl hlt) (k1 := 3) (j1 := 0) (y1 := barW eight u.1 u1.phase v) (by rw [h4]; rfl)
  exact ⟨x0, ib, v, b, _, hlt, h1, h2, ⟨⟨rb, hsb⟩, hb⟩, u, x0, ib, _, v, N, rfl, rfl, hw', h1, h2, ⟨l, ha⟩, ⟨⟨rb, hsb⟩, hb⟩⟩

/-- A return follows each participating lane's arrival. -/
theorem bar_heard {v : Val} (Db : Doo u x' i' 3 (barW eight u.1 n v) b)
    (hwb : (barP k d runs P ts H eight).wait u.1 (N + 1) b)
    (hc : t.1 = u.1) (hw : eight = true → 3 < wp t) :
    ∃ x2 i2 v2 a, x2.ph = (if eight then 1 else 2) ∧ x2.n = barAt eight N ∧ Doo t x2 i2 2 (barA eight u.1 v2) a ∧ H.BasePath a b := by
  have h9 : wp t = t.2.val / 32 := rfl
  have h8 := W.lt8 t
  have hlt : t.2.val - barCount eight < barSize eight := by
    cases eight <;> simp [barCount, barSize] at hw ⊢ <;> omega
  obtain ⟨a, ⟨t', x2, i2, u2, hc2, hw2, hph2, hn2, hp2, -, D2⟩, -, hobs⟩ := (((W.bar_rules eight).good W.ha b).wait hwb).reached N (Nat.lt_succ_self _) _ hlt
  have h9' : wp t' = t'.2.val / 32 := rfl
  obtain rfl : t = t' := Prod.ext (hc.trans (Fin.ext hc2.symm)) (Fin.ext (by cases eight <;> simp [barCount] at hp2 hw hw2 <;> omega))
  have ms : H.MorallyStrong a b := .of_acc D2.ev Db.ev (.inr ⟨by simp [ScopeIncludes, scope?, acc?, D2.ev, Op.scope?, W.cta_own D2.ev, W.cta_own Db.ev, hc], by simp [ScopeIncludes, scope?, acc?, Db.ev, Op.scope?, W.cta_own D2.ev, W.cta_own Db.ev, hc]⟩)
  have hS := Sync.of_obs (hobs ms) (by simp [Exec.rel, acc?, D2.ev, Op.mapR, Op.rel]) (heads_own Db.ev rfl (by simp [Op.query])) (by simp [Exec.acq, acc?, Db.ev, Op.mapR, Op.acq]) ms (fun h => by have := D2.ev; rw [h, Db.ev] at this; cases this)
  exact ⟨x2, i2, _, a, hph2, hn2, D2, hS.base (not_restrictedFence_acc D2.ev) (not_restrictedFence_acc Db.ev)⟩

theorem eight_heard (D' : Doo u x' i' j' y' e') (hc : t.1 = u.1) (hw : 3 < wp t) (hw' : 3 < wp u) (hx' : x'.at_ k u.1 > past k u.1 + eightAt N) (hN : N / 2 < 8 * its k u.1) (hy' : tcEv y' = false) : ∃ x2 i2 y2 a, x2.ph = 1 ∧ x2.n = eightAt N ∧ Doo t x2 i2 2 y2 a ∧ tcEv y2 = false ∧ H.BasePath a e' := by
  obtain ⟨x0, ib, v, b, n, hlt, -, -, Db, hwb⟩ := W.bar_waited D' (eight := true) (N := N) (fun _ => hw') (by simpa [barAt] using hx') hN
  obtain ⟨x2, i2, _, a, hp, hn, Da, ha⟩ := W.bar_heard Db hwb hc (fun _ => hw)
  exact ⟨x2, i2, _, a, hp, hn, Da, rfl, ha.trans (W.path Db D' (.inl hlt) rfl hy')⟩

/-- **What the warps that store did before a meeting comes before what they do after it.** -/
theorem eighth (D : Doo t x i j y e) (D' : Doo u x' i' j' y' e') (hc : t.1 = u.1) (hw : 3 < wp t) (hw' : 3 < wp u) (hx : x.ph = 1 ∧ x.n < eightAt N) (hx' : x'.at_ k u.1 > past k u.1 + eightAt N) (hN : N / 2 < 8 * its k u.1) (hy : tcEv y = false) (hy' : tcEv y' = false) : H.BasePath e e' := by
  obtain ⟨x2, i2, y2, a, h1, h2, D2, h3, hp⟩ := W.eight_heard D' hc hw hw' hx' hN hy'
  exact (W.path D D2 (.inl ((W.idx D D2).2 (lt_at hx.1 h1 (by omega)))) hy h3).trans hp
end Play
end Lachesis.MoeGemmSecond
