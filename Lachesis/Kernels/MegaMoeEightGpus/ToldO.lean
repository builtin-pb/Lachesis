import Kernels.MegaMoeEightGpus.Told7
import Kernels.MegaMoeEightGpus.OwnRows

/-! # The shared words of the counts are safe, for their use before the last part -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem cnt_lines : ∀ p ∈ (cntUse : List Nat), (∃ m < 12, p = 153 + 3 * m) ∨ p = 312 ∨ p = 460 ∨ (∃ x ∈ turns3, p = x.ld) ∨ ∃ x ∈ turns3, p = x.st := by
  intro p hp
  simp only [cntUse, List.mem_cons, List.not_mem_nil, or_false] at hp
  by_cases h3 : p < 187
  · exact .inl ⟨(p - 153) / 3, by omega, by omega⟩
  · have : p = 312 ∨ p = 460 ∨ p = 327 ∨ p = 365 ∨ p = 402 ∨ p = 333 ∨ p = 369 ∨ p = 406 := by omega
    rcases this with h | h | h | h | h | h | h | h
    exacts [.inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl ⟨_, .head _, h⟩))), .inr (.inr (.inr (.inl ⟨_, .tail _ (.head _), h⟩))), .inr (.inr (.inr (.inl ⟨_, .tail _ (.tail _ (.head _)), h⟩))),
      .inr (.inr (.inr (.inr ⟨_, .head _, h⟩))), .inr (.inr (.inr (.inr ⟨_, .tail _ (.head _), h⟩))), .inr (.inr (.inr (.inr ⟨_, .tail _ (.tail _ (.head _)), h⟩)))]

namespace World
/-- What a use of expert `x`'s count in block `c` is, by record `i` of thread `t`. -/
inductive Use1 (W : World k C) (c x : Nat) (e : W.E) (t : Thread k) (i : Nat) : Prop
  | zero (pc : W.pc t i = 153 + 3 * (x / 32)) (w : wp t = 0) (l : ln t = x % 32) (ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨cword k c x, .write .weak 0⟩))
  | add (pc : W.pc t i = 312 ∨ W.pc t i = 460) (v : Val) (ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨cword k c x, .rmw (.strong (.relaxed, .relaxed) .cta) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩))
  | load (y : Turn3) (hy : y ∈ turns3) (pc : W.pc t i = y.ld) (of : y.of t = x) (v : Val) (ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨cword k c x, .read .weak .ret v⟩))
  | base (y : Turn3) (hy : y ∈ turns3) (pc : W.pc t i = y.st) (of : y.of t = x) (n : Nat) (ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨cword k c x, .write .weak n⟩))

theorem late_not {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i ∈ lastUse) (h0 : cnt (W.st t) 5803 i = 0) : False := by
  have h3 := lastUse_in _ h
  have := (W.way t).dom c5803 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h3) (by change W.pc t i < tlen; unfold tlen; omega)
  omega

/-- **Every use of a count from before the last part.** -/
theorem old_count (TN : ToldAll W) (Kn : Experts W) {e : W.E} {c o : Nat} (hE : Old W e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm k c o)) (ho : o < 1536) : ∃ t i, Use1 W c (o / 4) e t i ∧ t.1.val = c ∧ wp t < 4 := by
  obtain ⟨t1, i1, hof, h0⟩ := hE
  have hi := of_not_init hof
  rcases shut_ TN cntShut (.inr ⟨by decide, by decide⟩) (by unfold smBytes; decide) hl hi hm (Nat.zero_le o) ho with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  · obtain ⟨rfl, rfl⟩ := of_root he0 hroot hof
    rcases List.mem_append.1 hpc with hpc | hpc
    swap
    · exact (late_not hil hpc h0).elim
    rcases cnt_lines _ hpc with ⟨m, hm', h⟩ | h | h | ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · obtain ⟨a1, a2⟩ := at_zero hm' hil hp h
      have a3 := own_event hil hof a2
      obtain ⟨rfl, a4⟩ := in_cword a3 hl
      have := ln_lt t1
      exact ⟨t1, i1, .zero (by rw [h]; omega) a1 (by omega) (by rw [← a4]; exact a3), rfl, by omega⟩
    · obtain ⟨a1, -, -, -, v, a2⟩ := count_at Kn hil hp (.inl h)
      have a3 := own_event hil hof a2
      obtain ⟨rfl, a4⟩ := in_cword a3 hl
      exact ⟨t1, i1, .add (.inl h) v (by rw [← a4]; exact a3), rfl, a1⟩
    · obtain ⟨a1, -, -, -, v, a2⟩ := count_at Kn hil hp (.inr h)
      have a3 := own_event hil hof a2
      obtain ⟨rfl, a4⟩ := in_cword a3 hl
      exact ⟨t1, i1, .add (.inr h) v (by rw [← a4]; exact a3), rfl, a1⟩
    · obtain ⟨v, pk, a2, -⟩ := at_ld hx hil hp h
      have a3 := own_event hil hof a2
      obtain ⟨rfl, a4⟩ := in_cword a3 hl
      exact ⟨t1, i1, .load x hx h a4 v (by rw [← a4]; exact a3), rfl, (lane_low hil hp hx (by rw [h]; simp)).1⟩
    · have a3 := own_event hil hof (at_st hx hil hp h)
      obtain ⟨rfl, a4⟩ := in_cword a3 hl
      exact ⟨t1, i1, .base x hx h a4 _ (by rw [← a4]; exact a3), rfl, (lane_low hil hp hx (by rw [h]; simp)).1⟩
  · exfalso
    obtain ⟨t, i, y, g1, g2, g3, -, g4 | g4⟩ := feeds TN hev hbw ((in_unit hev).1 hl)
    · obtain ⟨-, -, -, ls, r, w, u0, q1, q2, q3, -, q5⟩ := out_events TN g4 g1
      rcases q5 hev with rfl | rfl
      · obtain ⟨o', h4, h5, h6⟩ := q3 _ ((in_unit q1).1 hl)
        obtain ⟨rfl, rfl⟩ := sm_inj h4
        unfold rowAt at h5; omega
      · exact (bufRun_sm ((in_unit q2).1 hl)).elim
    · omega

theorem Use1.facts {c x : Nat} (hx : x < 384) {e : W.E} {t : Thread k} {i : Nat} (h : Use1 W c x e t i) : (∃ op, W.H.ev e = .own t (t, i) 0 (.acc ⟨cword k c x, op⟩)) ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic ∧ W.pc t i < 530 ∧ i < (W.runs t).length := by
  have hp : W.pc t i < 530 := by
    have : ∀ y ∈ turns3, y.ld < 530 ∧ y.st < 530 := by decide
    rcases h with ⟨h, _, _, _⟩ | ⟨h, _, _⟩ | ⟨y, hy, h, _, _, _⟩ | ⟨y, hy, h, _, _, _⟩
    · omega
    · omega
    · rw [h]; exact (this y hy).1
    · rw [h]; exact (this y hy).2
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact ⟨⟨_, h⟩, by simp [Exec.tcgen05, h], proxy_own h (by simp), hp, ev_len h⟩
/-- What stands before what, of two uses in the block. -/
theorem Use1.before {c x : Nat} (hx : x < 384) {a b : W.E} {t u : Thread k} {i j : Nat} (ha : Use1 W c x a t i) (hb : Use1 W c x b u j) (h1 : t.1.val = c) (h2 : u.1.val = c) (w1 : wp t < 4) (w2 : wp u < 4) (h : W.pc t i < W.pc u j) : W.H.AtomicWith a b ∨ W.H.BasePath a b := by
  obtain ⟨⟨oa, ea⟩, ta, -, -, la⟩ := ha.facts hx
  obtain ⟨⟨ob, eb⟩, tb, -, lt, lb⟩ := hb.facts hx
  have hc := h1.trans h2.symm
  have t1 : t.2.val < 128 := by unfold wp at w1; omega
  have t2 : u.2.val < 128 := by unfold wp at w2; omega
  have low : ∀ y ∈ turns3, 319 < y.ld ∧ y.ld < 440 ∧ 319 < y.st ∧ y.st < 440 ∧ y.ld < y.st := by decide
  have h32 : x / 32 < 12 := by omega
  rcases ha with ⟨pa, wa, xa, va⟩ | ⟨pa, na, va⟩ | ⟨y, hy, pa, xa, na, va⟩ | ⟨y, hy, pa, xa, na, va⟩
  · -- the zero stands before all else
    right
    have h279 : 279 ≤ W.pc u j := by
      rcases hb with ⟨h, _, _, _⟩ | ⟨h, _, _⟩ | ⟨y, hy, h, _, _, _⟩ | ⟨y, hy, h, _, _, _⟩
      · omega
      · omega
      · have := low y hy; omega
      · have := low y hy; omega
    obtain ⟨z, u0, iz, z1, z2, z3, z4, z5, z6⟩ := zeroed eb tb ⟨h279, by omega⟩ hx
    obtain rfl := thr_ext (z1.trans hc.symm) (z2.trans wa.symm) (z3.trans xa.symm)
    obtain rfl := once_before z277 (by decide) (zero_once (x / 32) h32) (by omega) (ev_len z5) la z4 pa
    rwa [own_one (List.getElem?_eq_getElem la) (by rw [(at_zero h32 la (past_of ea) pa).2]; rfl) va z5]
  · rcases hb with ⟨pb, -, -, vb⟩ | ⟨pb, nb, vb⟩ | ⟨y, hy, pb, -, nb, vb⟩ | ⟨y, hy, pb, -, nb, vb⟩
    · omega
    · exact .inl (.inl (.of_cta va vb ((cta_own va).trans (by rw [hc]; exact (cta_own vb).symm)) rfl rfl))
    · have := low y hy; exact .inr (bar0_before ea eb ta tb hc w1 w2 (by omega) (.inl (by omega)))
    · have := low y hy; exact .inr (bar0_before ea eb ta tb hc w1 w2 (by omega) (.inl (by omega)))
  · right
    have := low y hy
    rcases hb with ⟨pb, wb, xb, vb⟩ | ⟨pb, nb, vb⟩ | ⟨y', hy', pb, xb, nb, vb⟩ | ⟨y', hy', pb, xb, nb, vb⟩
    · omega
    · exact bar0_before ea eb ta tb hc w1 w2 (by omega) (.inr (by omega))
    · obtain ⟨rfl, -⟩ := turn_ext hy hy' t1 t2 (xa.trans xb.symm); omega
    · obtain ⟨rfl, h6⟩ := turn_ext hy hy' t1 t2 (xa.trans xb.symm)
      obtain rfl : t = u := Prod.ext (Fin.ext hc) (Fin.ext h6)
      obtain ⟨m1, m2, m3, -⟩ := (W.way t).at_ (q := y.ld) lb.le pb (by unfold len; omega) (by have := turn_heads y hy; omega) (by omega)
      have := only_once (turn_once y hy).1 (by omega) m3 la m2 pa
      exact path ea eb (.inl (by omega)) ta tb
  · right
    have := low y hy
    rcases hb with ⟨pb, wb, xb, vb⟩ | ⟨pb, nb, vb⟩ | ⟨y', hy', pb, xb, nb, vb⟩ | ⟨y', hy', pb, xb, nb, vb⟩
    · omega
    · exact bar0_before ea eb ta tb hc w1 w2 (by omega) (.inr (by omega))
    · obtain ⟨rfl, -⟩ := turn_ext hy hy' t1 t2 (xa.trans xb.symm); omega
    · obtain ⟨rfl, -⟩ := turn_ext hy hy' t1 t2 (xa.trans xb.symm); omega
/-- Of two uses at one line both are one, or both are adds. -/
theorem Use1.same {c x : Nat} (hx : x < 384) {a b : W.E} {t u : Thread k} {i j : Nat} (ha : Use1 W c x a t i) (hb : Use1 W c x b u j) (h1 : t.1.val = c) (h2 : u.1.val = c) (w1 : wp t < 4) (w2 : wp u < 4) (h : W.pc t i = W.pc u j) : a = b ∨ W.H.AtomicWith a b := by
  have hc := h1.trans h2.symm
  have t1 : t.2.val < 128 := by unfold wp at w1; omega
  have t2 : u.2.val < 128 := by unfold wp at w2; omega
  have hi := (ha.facts hx).2.2.2.2
  have hr := List.getElem?_eq_getElem hi
  have low : ∀ y ∈ turns3, 319 < y.ld ∧ y.ld < 440 ∧ 319 < y.st ∧ y.st < 440 := by decide
  have apart : ∀ y ∈ turns3, ∀ y' ∈ turns3, y.ld ≠ y'.st := by decide
  have h32 : x / 32 < 12 := by omega
  rcases ha with ⟨pa, wa, xa, va⟩ | ⟨pa, na, va⟩ | ⟨y, hy, pa, xa, na, va⟩ | ⟨y, hy, pa, xa, na, va⟩ <;> rcases hb with ⟨pb, wb, xb, vb⟩ | ⟨pb, nb, vb⟩ | ⟨y', hy', pb, xb, nb, vb⟩ | ⟨y', hy', pb, xb, nb, vb⟩ <;>
    first | (exfalso; omega) | (exfalso; have := low y hy; omega) | (exfalso; have := low y' hy'; omega) | (exfalso; have := apart y hy y' hy'; omega) | (exfalso; have := apart y' hy' y hy; omega) | skip
  · left
    obtain rfl := thr_ext hc (wa.trans wb.symm) (xa.trans xb.symm)
    obtain rfl := once_before z277 (by decide) (zero_once (x / 32) h32) (by omega) (ev_len va) (ev_len vb) pa pb
    exact own_one hr (by rw [(at_zero h32 hi (past_of va) pa).2]; rfl) va vb
  · exact .inr (.inl (.of_cta va vb ((cta_own va).trans (by rw [hc]; exact (cta_own vb).symm)) rfl rfl))
  · left
    obtain ⟨rfl, h6⟩ := turn_ext hy hy' t1 t2 (xa.trans xb.symm)
    obtain rfl : t = u := Prod.ext (Fin.ext hc) (Fin.ext h6)
    obtain rfl := only_once (turn_once y hy).1 (by have := low y hy; omega) hi (ev_len vb) pa pb
    obtain ⟨u, pk, h3, -⟩ := at_ld hy hi (past_of va) pa
    exact own_one hr (by rw [h3]; rfl) va vb
  · left
    obtain ⟨rfl, h6⟩ := turn_ext hy hy' t1 t2 (xa.trans xb.symm)
    obtain rfl : t = u := Prod.ext (Fin.ext hc) (Fin.ext h6)
    obtain rfl := only_once (turn_once y hy).2.2.1 (by have := low y hy; omega) hi (ev_len vb) pa pb
    exact own_one hr (by rw [at_st hy hi (past_of va) pa]; rfl) va vb

theorem bar1_none {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i < 530) : cntL (barLs 1) (W.st t) i = 0 := by
  have : (cntL (barLs 1) (W.st t) i : Int) = 0 := by
    rw [lap_weigh (by decide)]
    refine (W.way t).pot bar1_first hi.le (by change W.pc t i < _; unfold tlen; omega) ?_
    change tab _ (W.pc t i) = _
    simp only [tab]; rw [show (Nat.ble 0 (W.pc t i) && Nat.blt (W.pc t i) 531) = true by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]; rfl
  omega

/-- **The shared words of the counts are safe in their first use.** -/
theorem safe_old_counts (TN : ToldAll W) (Kn : Experts W) : ∀ c o, o < 1536 → SafeOld W c o := by
  intro c o ho
  have hx : o / 4 < 384 := by omega
  have one : ∀ {e t i}, Use1 W c (o / 4) e t i → W.H.address e = some 0 := fun h => by obtain ⟨⟨_, h1⟩, -⟩ := h.facts hx; exact cword_address h1
  refine ⟨fun {e} hE hm hl => ?_, fun {a b} hA hB hne hw hm hla hlb _ => ?_, fun {e} hE hr hl => ?_, fun _ {e} hE hR => ?_, fun {a e t i j y} hA hm hl hc hw hn he ht => ?_⟩
  · obtain ⟨t, i, U, -⟩ := old_count TN Kn hE hm hl ho
    rcases U with ⟨_, _, _, h⟩ | ⟨_, v, h⟩ | ⟨_, _, _, _, v, h⟩ | ⟨_, _, _, _, n, h⟩
    · exact ⟨by simp [Exec.obj, Exec.acc?, h, Op.obj, Op.mapR], fun op hop _ => by simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq] at hop; subst hop; rfl, fun _ _ => ⟨0, by simp [Exec.wv, h, Exec.acc?, Op.mapR]⟩⟩
    · have num : (W.H.Reads e → ∃ n, W.H.rv e = .num n) → ∃ n, v = .num n := fun h1 => by
        obtain ⟨n, hn⟩ := h1 (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        exact ⟨n, by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hn⟩
      refine ⟨by simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj], fun op hop h1 => ?_, fun _ h1 => ?_⟩
      · obtain ⟨n, rfl⟩ := num h1
        simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq] at hop; subst hop; rfl
      · obtain ⟨n, rfl⟩ := num h1
        exact ⟨_, by rw [show W.H.wv e = ((Upd.atom (.alu (.add 32)) [1] 4).eval (.num n)).getD (.num n) by simp [Exec.wv, h, Exec.acc?], add_one]; rfl⟩
    · refine ⟨by simp [Exec.obj, Exec.acc?, h, Op.obj, Op.mapR], fun op hop h1 => ?_, fun hw => ?_⟩
      · obtain ⟨n, hn⟩ := h1 (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR])
        obtain rfl : v = .num n := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hn
        simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq] at hop; subst hop; rfl
      · simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at hw
    · exact ⟨by simp [Exec.obj, Exec.acc?, h, Op.obj, Op.mapR], fun op hop _ => by simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq] at hop; subst hop; rfl, fun _ _ => ⟨n, by simp [Exec.wv, h, Exec.acc?, Op.mapR]⟩⟩
  · obtain ⟨t, i, U, hc, h4⟩ := old_count TN Kn hA (.inr hw) hla ho
    obtain ⟨u, j, V, hd, h5⟩ := old_count TN Kn hB hm hlb ho
    have pa := (U.facts hx).2.2.1
    have pb := (V.facts hx).2.2.1
    rcases Nat.lt_trichotomy (W.pc t i) (W.pc u j) with h | h | h
    · rcases U.before hx V hc hd h4 h5 h with h | h
      · exact .inl h
      · exact .inr (.inl (W.ha.base_cause h pa pb ((one U).trans (one V).symm)))
    · rcases U.same hx V hc hd h4 h5 h with h | h
      · exact absurd h hne
      · exact .inl h
    · rcases V.before hx U hd hc h5 h4 h with h | h
      · exact .inl h.symm
      · exact .inr (.inr (.inl (W.ha.base_cause h pb pa ((one V).trans (one U).symm))))
  · obtain ⟨t, i, U, hc, h4⟩ := old_count TN Kn hE (.inl hr) hl ho
    obtain ⟨⟨op, he⟩, te, pe, h530, -⟩ := U.facts hx
    have h279 : 279 ≤ W.pc t i := by
      have low : ∀ y ∈ turns3, 319 < y.ld := by decide
      rcases U with ⟨_, _, _, h⟩ | ⟨h, _, _⟩ | ⟨y, hy, h, _, _, _⟩ | ⟨_, _, _, _, n, h⟩
      · simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR] at hr
      · omega
      · have := low y hy; omega
      · simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR] at hr
    obtain ⟨z, u0, iz, z1, z2, z3, z4, z5, z6⟩ := zeroed he te ⟨h279, by omega⟩ hx
    refine ⟨z, ⟨u0, iz, ⟨z, _, _, z5, .inl rfl⟩, ?_⟩, by simp [Exec.Writes, Exec.acc?, z5, Op.writes, Op.mapR], not_init_own z5, ?_, fun h => ?_, W.ha.base_cause z6 (proxy_own z5 (by simp)) pe ((cword_address z5).trans (one U).symm)⟩
    · have := bar1_none (ev_len z5) (by omega)
      have := cnt_le_cntL (L := barLs 1) (K := 5803) (st := W.st u0) (by decide) iz
      omega
    · rw [← hc]; exact in_wd (fp_cword z5) rfl
    · rw [h, he] at z5
      obtain ⟨e1, e2, -⟩ := Event.own.inj z5
      obtain rfl := k.th_inj e1
      obtain rfl : i = iz := congrArg Prod.snd e2
      omega
  · obtain ⟨hm, hl, -, h3⟩ := hR
    obtain ⟨t, i, U, hc, -⟩ := old_count TN Kn hE hm hl ho
    obtain ⟨⟨op, he⟩, -⟩ := U.facts hx
    refine absurd ?_ h3
    rw [(home_sm W c o).1, show W.H.originCta e = W.H.ctaOf e by simp only [Exec.originCta, he], cta_own he, hc]
  · obtain ⟨u, i', U, hd, h4⟩ := old_count TN Kn hA hm hl ho
    obtain ⟨⟨op, ha⟩, ta, -, h5, h6⟩ := U.facts hx
    have h7 := bar1_none h6 h5
    have h8 := cnt_le_cntL (L := barLs 1) (K := 5803) (st := W.st t) (by decide) i
    have mem : ∀ {v : Thread k}, wp v < 4 ∨ 8 ≤ wp v → wp v ∈ barW (1 : Fin 16).val := fun {v} h => by
      have := W.wp_lt v
      change wp v ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    exact (bar_cross (b := 1) ha he (hd.trans hc.symm) (mem (.inl h4)) (mem (.inr hw)) (by change W.pc u i' ∉ [530, 784, 3278, 5803]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by change cntL (barLs 1) _ _ < cntL (barLs 1) _ _; omega) ta ht).reach
end World
end Lachesis.MegaMoeEightGpus
