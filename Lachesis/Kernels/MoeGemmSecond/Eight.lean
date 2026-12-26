import Kernels.MoeGemmSecond.Next

/-! # The block's barrier of the warps that store

Four warps meet at barrier 8 twice a round: before they write a store buffer and when they have written it.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

/-- The place in a round of the `N`-th meeting at barrier 8. -/
def eightAt (N : Nat) : Nat := 64 * (N / 2) + 4 + 12 * (N % 2)

abbrev barA (c : Nat) (u : Val) : Ev Loc := .acc ⟨[.bar c 8], .rmw (.strong (.relaxed, .release) .cta) (.bar (128, none) 0 128 1) none u⟩
abbrev barW (c n : Nat) (v : Val) : Ev Loc := .acc ⟨[.bar c 8], .read (.strong .acquire .cta) (.wait (.past n)) v⟩

/-- **The plan of barrier 8**, by its block. -/
def eightP (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) : Ring.Plan Nat E where
  mode _ := .bar 128 128
  arr c m p e := ∃ t x i u, t.1.val = c ∧ 3 < wp t ∧ x.ph = 1 ∧ x.n = eightAt m ∧ p = t.2.val - 128 ∧ (∃ l, x.act = .bar8 l) ∧ Do k d runs P ts H t x i 2 (barA c u) e
  wait c m q := ∃ t x i n v j, m = j + 1 ∧ t.1.val = c ∧ 3 < wp t ∧ x.ph = 1 ∧ x.n = eightAt j ∧ (∃ l, x.act = .bar8 l) ∧ Do k d runs P ts H t x i 3 (barW c n v) q

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p N : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- Where a meeting at barrier 8 stands. -/
theorem eight_entry {l : Nat} (hs : Seen k d runs P ts t i x r) (ha : x.act = .bar8 l) : 3 < wp t ∧ x.ph = 1 ∧ ∃ N, N / 2 < 8 * its k t.1 ∧ x.n = eightAt N := by
  cases stands _ _ _ _ hs.mem with
  | s0 h0 _ _ _ h => unfold B0 at h; rw [ha] at h; exact h.2.elim
  | s1 _ _ _ _ h => unfold B1 at h; rw [ha] at h; exact h.2.elim
  | s2 h0 _ _ h => unfold B2 at h; rw [ha] at h; exact h.2.elim
  | s3 h0 r hr h =>
    unfold B3 at h; rw [ha] at h
    refine ⟨h0, h.1, ?_⟩
    rcases h.2 with h | h
    · exact ⟨2 * r, by omega, by unfold eightAt; omega⟩
    · exact ⟨2 * r + 1, by omega, by unfold eightAt; omega⟩
  | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
  | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
  | elect _ h | d0 _ _ _ _ _ h | d1 _ _ _ h | ptr _ h => rw [h] at ha; cases ha

theorem eight_plan (hw : 3 < wp t) (hN : N / 2 < 8 * its k t.1) : ∃ y ∈ plan t, (∃ l, y.act = .bar8 l) ∧ y.ph = 1 ∧ y.n = eightAt N := by
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · exact ⟨⟨1, 64 * (N / 2) + 4, 5 + (if wp t = 4 then 12 else 11) * (N / 2), .bar8 (pick [1146, 1191, 1239, 1286, 1334, 1381, 1429, 1477] (N / 2 % 8))⟩, in3 k _ _ _ hw hN (by unfold step3; simp), ⟨_, rfl⟩, rfl, by unfold eightAt; simp only; omega⟩
  · exact ⟨⟨1, 64 * (N / 2) + 16, 5 + (if wp t = 4 then 12 else 11) * (N / 2) + 9, .bar8 (pick [1167, 1213, 1261, 1308, 1356, 1403, 1451, 1503] (N / 2 % 8))⟩, in3 k _ _ _ hw hN (by unfold step3; simp), ⟨_, rfl⟩, rfl, by unfold eightAt; simp only; omega⟩

/-- A meeting's record holds an arrival and a wait for the phase that it read. -/
theorem eight_rec {l : Nat} (hs : Seen k d runs P ts t i x r) (ha : x.act = .bar8 l) : ∃ u v, r.own[2]? = some [barA t.1 u] ∧ r.own[3]? = some [barW t.1 u.phase v] := by
  have hd := hs.is
  unfold Is at hd; rw [ha] at hd
  cases hd; exact ⟨_, _, rfl, rfl⟩

/-- **What is done at a block's barrier.** -/
theorem eight_at {l : BarId} (hi : ¬H.IsInit e) (hl : H.In e (.bar c l)) : l = 8 ∧ ∃ (t : Thread k) (x : Entry) (i : Nat), t.1.val = c ∧ 3 < wp t ∧ x.ph = 1 ∧ (∃ l, x.act = .bar8 l) ∧ (∃ N, N / 2 < 8 * its k c ∧ x.n = eightAt N) ∧ ((∃ u, Doo t x i 2 (barA c u) e) ∨ ∃ n v, Doo t x i 3 (barW c n v) e) := by
  have nb {c' o n : Nat} (h : Loc.bar c l ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : Loc.bar c l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have hf := ha.word hl' (fun c o h => by rw [sm_eq] at h; cases h) nofun
        have key {l' : Nat} (hx : x.act = .bar8 l') (hc : c = t.1) := W.eight_entry hs hx
        generalize hx : x.act = a at ha
        cases ha <;> simp only [List.cons.injEq, and_true, Loc.bar.injEq, reduceCtorEq] at hf
        case barA =>
          obtain ⟨rfl, rfl⟩ := hf
          obtain ⟨h1, h2, h3⟩ := W.eight_entry hs hx
          exact ⟨rfl, t, x, i, rfl, h1, h2, ⟨_, hx⟩, h3, .inl ⟨_, ⟨_, hs⟩, hev⟩⟩
        case barW =>
          obtain ⟨rfl, rfl⟩ := hf
          obtain ⟨h1, h2, h3⟩ := W.eight_entry hs hx
          exact ⟨rfl, t, x, i, rfl, h1, h2, ⟨_, hx⟩, h3, .inr ⟨_, _, ⟨_, hs⟩, hev⟩⟩
        case mat hf' => obtain ⟨_, _, _, _, h⟩ := mem_stFps hf'; subst h; exact (nb hl').elim
        case cells =>
          have h (c' : Nat) (h : Loc.bar c l ∈ cells c') : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; cases h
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
    have hl' : Loc.bar c l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · rw [hw.fp] at hl'
      rcases hw.acc.place hl' with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
      · rw [sm_eq] at h; cases h
      · cases h
      · cases h
    · rw [h] at hl'; cases List.mem_singleton.1 hl'

theorem eight_inj (h : eightAt m = eightAt n) : m = n := by unfold eightAt at h; omega

/-- A read of the barrier's word reads from what was there at the start, in the end. -/
theorem eight_init : ∀ e, ¬H.IsInit e → H.In e (.bar c 8) → ∃ z, H.IsInit z ∧ H.In z (.bar c 8) := by
  intro e
  refine Ring.before_induction (G := H) W.ha W.he.finite_noninitial (P := fun e => ¬H.IsInit e → H.In e (.bar c 8) → ∃ z, H.IsInit z ∧ H.In z (.bar c 8)) (fun e ih hi hl => ?_) e
  have hr : H.Reads e := by
    obtain ⟨-, t, x, i, -, -, -, -, -, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.eight_at hi hl <;> simp [Exec.Reads, acc?, D.ev, Op.reads]
  obtain ⟨w, hw⟩ := W.ha.wf.rf_total e _ hr hl
  by_cases h : H.IsInit w
  · exact ⟨w, h, (W.ha.wf.rf_wf _ _ _ hw).2.2.1⟩
  · exact ih w (.single (.inr (.inr ⟨_, hw⟩))) h h (W.ha.wf.rf_wf _ _ _ hw).2.2.1

theorem eight_word (hl : H.In e (.bar c 8)) (hi : ¬H.IsInit e) : ∃ z, (eightP k d runs P ts H).Word H c z := by
  obtain ⟨z0, ⟨l, v, hz⟩, hzl⟩ := W.eight_init e hi hl
  obtain rfl : l = .bar c 8 := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hzl
  have in_z {l : Loc} : H.In z0 l ↔ l = .bar c 8 := by simp [Exec.In, Exec.fp, hz]
  have one {a : E} (hi : ¬H.IsInit a) (h : H.In a (.bar c 8)) : H.SameFp a z0 ∧ H.obj a := by
    obtain ⟨-, t, x, i, -, -, -, -, -, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.eight_at hi h <;> exact ⟨fun l => by rw [in_z]; simp [Exec.In, Exec.fp, D.ev, Ev.fp], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj, Cond.obj]⟩
  have arr {a : E} (h : (eightP k d runs P ts H).Arr c a) : ¬H.IsInit a ∧ H.In a (.bar c 8) := by
    obtain ⟨m, p, t, x, i, u, -, -, -, -, -, -, D⟩ := h
    exact ⟨not_init_own D.ev, by simp [Exec.In, Exec.fp, D.ev, Ev.fp]⟩
  refine ⟨z0, ⟨_, hzl⟩, by simp [Exec.Writes, hz], by simp [Exec.Reads, acc?, hz], ?_, ?_, fun b _ _ _ => .inl ⟨_, _, hz⟩, fun a h => (one (arr h).1 (arr h).2).1, ?_, ?_⟩
  · change _ = Val.bar ⟨[], _, _, _⟩
    simp [Exec.wv, hz, W.he.initial_value hz, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro a ha ⟨l, h1, h2⟩
    rw [in_z] at h2; subst h2
    by_cases hi : H.IsInit a
    · obtain ⟨l', v', ha'⟩ := hi
      obtain rfl : l' = .bar c 8 := by simpa [Exec.In, Exec.fp, ha', eq_comm] using h1
      obtain ⟨name, inj, -, hn, -⟩ := id W.he
      refine .inr (.inl (inj ?_))
      have key {e : E} {v : Val} (h : H.ev e = .init (.bar c 8) v) : name e = .init (.bar c 8) := by
        have h1 := hn e; rw [h] at h1
        cases h2 : name e with
        | init l => rw [h2] at h1; simp [Prog.evAt, Event.mapE] at h1; rw [h1.1]
        | own t i k j => rw [h2] at h1; simp only [Prog.evAt, Option.map_eq_some_iff] at h1; obtain ⟨_, -, h1⟩ := h1; cases h1
        | unit t n u j => rw [h2] at h1; simp [Prog.evAt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Event.mapE] at h1
      rw [key ha', key hz]
    · obtain ⟨-, t, x, i, hc, hw, hph, hb8, ⟨N, -, hN⟩, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.eight_at hi h1
      · exact .inr (.inr ⟨N, _, t, x, i, u, hc, hw, hph, hN, rfl, hb8, D⟩)
      · simp [Exec.Writes, acc?, D.ev, Op.writes] at ha
  · rintro q ⟨m, t, x, i, n, v, j, -, -, -, -, -, -, D⟩
    exact (one (not_init_own D.ev) (by simp [Exec.In, Exec.fp, D.ev, Ev.fp])).1
  · intro a h b hr hf hi
    obtain ⟨h1, h2⟩ := one (arr h).1 (arr h).2
    obtain ⟨h3, h4⟩ := one hi ((hf _).2 (in_z.2 rfl))
    exact .inr ⟨h2, h4, fun l => (h1 l).trans (h3 l).symm⟩

theorem eight_rules : (eightP k d runs P ts H).Rules H where
  finite := W.he.finite_noninitial
  valid _ := show 0 < 128 by decide
  word c h := by
    obtain ⟨e, ⟨m, p, t, x, i, u, -, -, -, -, -, -, D⟩ | ⟨m, t, x, i, n, v, j, -, -, -, -, -, -, D⟩⟩ := h <;>
      exact W.eight_word (e := e) (by simp [Exec.In, Exec.fp, D.ev, Ev.fp]) (not_init_own D.ev)
  bounds h := by
    obtain ⟨t, x, i, u, -, hw, -, -, hp, -, -⟩ := h
    have := W.lt8 t; have : wp t = t.2.val / 32 := rfl
    change _ < 128; rw [hp]; omega
  unique h h' := by
    obtain ⟨t, x, i, u, hc, hw, hph, hn, hp, ⟨l, ha⟩, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨t', x', i', u', hc', hw', hph', hn', hp', -, ⟨⟨r', hs'⟩, he'⟩⟩ := h'
    have h1 : wp t = t.2.val / 32 := rfl
    have h2 : wp t' = t'.2.val / 32 := rfl
    obtain rfl : t = t' := Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext (by omega))
    obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hph, hph', hn, hn'])
    obtain ⟨_, _, h3, -⟩ := W.eight_rec hs ha
    exact W.only hs h3 he he'
  seat h h' := by
    obtain ⟨t, x, i, u, hc, hw, hph, hn, hp, -, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨t', x', i', u', hc', hw', hph', hn', hp', -, ⟨⟨r', hs'⟩, he'⟩⟩ := h'
    cases he.symm.trans he'
    cases hs.tag.symm.trans hs'.tag
    exact ⟨W.eight_inj (hn.symm.trans hn'), hp.trans hp'.symm⟩
  update h := by
    obtain ⟨t, x, i, u, hc, hw, hph, hn, hp, -, D⟩ := h
    exact ⟨.thread, .cta, none, u, by simp [acc?, D.ev, Op.mapR]; rfl, trivial⟩
  test h := by
    obtain ⟨t, x, i, n, v, j, rfl, hc, hw, hph, hn, ⟨l, ha⟩, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨u, v', h2, h3⟩ := W.eight_rec hs ha
    obtain ⟨a, hae⟩ := W.there hs he (.inr ⟨rfl, by decide⟩) (k1 := 2) (j1 := 0) (y1 := barA t.1 u) (by rw [h2]; rfl)
    have hn : n = u.phase := by
      obtain ⟨r1, j1, hr, hj, -⟩ := W.own he
      rw [W.in_runs hs.rec_] at hr; cases hr
      rw [h3] at hj; rcases j1 with _ | j1 <;> simp at hj; exact hj.2.1.symm
    subst hc
    refine .inr ⟨rfl, j, _, a, rfl, ⟨t, x, i, u, rfl, hw, hph, ‹_›, rfl, ⟨l, ha⟩, ⟨⟨r, hs⟩, hae⟩⟩, ?_, ?_⟩
    · exact W.ha.base_cause (W.po_path hae he (.inr ⟨rfl, by decide⟩) (by simp [tcgen05, hae]) (by simp [tcgen05, he])) (proxy_own hae) (proxy_own he)
    · exact ⟨t, (t, i), 3, [.bar t.1 8], .cta, v, by rw [he, hn]; simp [Exec.rv, acc?, hae, Op.rv?]⟩
  reuse := @fun c m p a h E1 => by
    obtain ⟨t, x, i, u, rfl, hw, hph, hn, -, ⟨l, ha⟩, ⟨⟨r, hs⟩, he⟩⟩ := h
    obtain ⟨-, -, N, hN, hn'⟩ := W.eight_entry hs ha
    have e := W.eight_inj (hn.symm.trans hn'); subst e
    obtain ⟨y, hy, ⟨l', ha'⟩, h1, h2⟩ := W.eight_plan (N := m) hw (by omega)
    obtain ⟨i', r', hlt, hs'⟩ := W.past_ hs hy (by unfold Entry.key; rw [h1, h2, hph, hn]; unfold eightAt; omega)
    obtain ⟨u', v', h3, h4⟩ := W.eight_rec hs' ha'
    obtain ⟨q, hq⟩ := W.there hs' he (.inl hlt) (k1 := 3) (j1 := 0) (y1 := barW t.1 u'.phase v') (by rw [h4]; rfl)
    exact ⟨q, ⟨t, y, i', _, v', m, rfl, rfl, hw, h1, h2, ⟨l', ha'⟩, ⟨⟨r', hs'⟩, hq⟩⟩, .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]), W.po hq he (.inl hlt), .inl (by simp [Exec.acq, Exec.acc?, hq, Op.acq])⟩))⟩
  floor _ h := by cases h

/-- **Before what a lane does after a meeting, each lane of the four warps has come there.** -/
theorem eight_heard (D' : Doo u x' i' j' y' e') (hc : t.1 = u.1) (hw : 3 < wp t) (hw' : 3 < wp u) (hx' : x'.at_ k u.1 > past k u.1 + eightAt N) (hN : N / 2 < 8 * its k u.1) (hy' : tcEv y' = false) : ∃ x2 i2 y2 a, x2.ph = 1 ∧ x2.n = eightAt N ∧ Doo t x2 i2 2 y2 a ∧ tcEv y2 = false ∧ H.BasePath a e' := by
  obtain ⟨x0, h0, ⟨l, ha⟩, h1, h2⟩ := W.eight_plan hw' hN
  obtain ⟨⟨r', hs'⟩, hev'⟩ := D'
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs' h0 (by unfold Entry.at_ Entry.key at hx'; unfold Entry.key; rw [h1, h2]; omega)
  obtain ⟨u1, v, h3, h4⟩ := W.eight_rec hsb ha
  obtain ⟨b, hb⟩ := W.there hsb hev' (.inl hlt) (k1 := 3) (j1 := 0) (y1 := barW u.1 u1.phase v) (by rw [h4]; rfl)
  have hwb : (eightP k d runs P ts H).wait u.1 (N + 1) b := ⟨u, x0, ib, _, v, N, rfl, rfl, hw', h1, h2, ⟨l, ha⟩, ⟨⟨rb, hsb⟩, hb⟩⟩
  have h9 : wp t = t.2.val / 32 := rfl
  have h8 := W.lt8 t
  obtain ⟨a, ⟨t', x2, i2, u2, hc2, hw2, hph2, hn2, hp2, -, D2⟩, -, hsync⟩ := ((W.eight_rules.good W.ha b).wait hwb).reached N (Nat.lt_succ_self _) (t.2.val - 128) (by change _ < 128; omega)
  have h9' : wp t' = t'.2.val / 32 := rfl
  obtain rfl : t = t' := Prod.ext (hc.trans (Fin.ext hc2.symm)) (Fin.ext (by omega))
  have hS := (hsync (.of_acc D2.ev hb (.inr ⟨by simp [ScopeIncludes, scope?, acc?, D2.ev, Op.scope?, W.cta_own D2.ev, W.cta_own hb, hc], by simp [ScopeIncludes, scope?, acc?, hb, Op.scope?, W.cta_own D2.ev, W.cta_own hb, hc]⟩))).2
  exact ⟨x2, i2, _, a, hph2, hn2, D2, rfl, (hS.base (not_restrictedFence_acc D2.ev) (not_restrictedFence_acc hb)).trans (W.path ⟨⟨rb, hsb⟩, hb⟩ ⟨⟨r', hs'⟩, hev'⟩ (.inl hlt) rfl hy')⟩

/-- **What the warps that store did before a meeting comes before what they do after it.** -/
theorem eighth (D : Doo t x i j y e) (D' : Doo u x' i' j' y' e') (hc : t.1 = u.1) (hw : 3 < wp t) (hw' : 3 < wp u) (hx : x.ph = 1 ∧ x.n < eightAt N) (hx' : x'.at_ k u.1 > past k u.1 + eightAt N) (hN : N / 2 < 8 * its k u.1) (hy : tcEv y = false) (hy' : tcEv y' = false) : H.BasePath e e' := by
  obtain ⟨x2, i2, y2, a, h1, h2, D2, h3, hp⟩ := W.eight_heard D' hc hw hw' hx' hN hy'
  exact (W.path D D2 (.inl ((W.idx D D2).2 (lt_at hx.1 h1 (by omega)))) hy h3).trans hp
end Play
end Lachesis.MoeGemmSecond
