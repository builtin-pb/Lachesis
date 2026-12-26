import Kernels.MegaMoe.Places
import Kernels.MegaMoe.OwnShut
import Kernels.MegaMoe.OwnFoot

/-! # The shared words of the counts are safe, for their first use -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- That a line's loads of shared memory lie past its first 64 bytes. -/
def loadFar (p : Nat) : Bool := [287, 5632].any (Nat.beq p) || Nat.ble 24 p && (taps (line p).2).all (fun x => Nat.ble x.n 1024) && (oddB (outside 0 64) p || (taps (line p).2).all (fun x => farR p x.src x.n) || (taps (line p).2).all (awayFrom 0 64 p))
theorem loads_far : ((List.range len).all fun p => match (line p).2 with | .waitLoop .. | .ld _ .cluster .. | .ld _ (.sp .shared) .. => loadFar p | _ => true) = true := by decide +kernel
theorem dom_end : domOk 5430 [(5431, 5873)] = true := by decide +kernel
/-- The copies of rows out of shared memory read behind the warps' first 1024 bytes. -/
theorem outs_far : (rowOuts.all fun p => match line p with
  | (none, .cpBulk (.sp .global) (.sp .shared) _ src (.bytes _) _ none false) => Nat.ble 24 p && (rd (bankAt p) src).any fun t => tryAt p t fun _ r _ _ v => Nat.ble (r * 2 ^ 24 + 2048) v
  | _ => false) = true := by decide +kernel

namespace World
/-- **Who only reads the first 64 bytes of a block's shared array**: line 287 of the block; and long after, a load for the output. -/
theorem low_read (W : World k d C) {e : W.E} {c o : Nat} (hl : W.H.In e (sm c o)) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (hnw : ¬W.H.Writes e) (ho : o < 64) :
    ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ (W.pc t i = 287 ∨ W.pc t i = 5632) := by
  have TN := told_all_right W
  have hos : o < smBytes := by unfold smBytes; omega
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | unit i0 b =>
    exfalso
    have hl' : sm c o ∈ b.fp := by simpa only [Exec.In, Exec.fp, hev] using hl
    have hbw : b.op.writes = false := by
      rcases b with ⟨f, op⟩
      unfold Exec.Writes at hnw
      cases op <;> simp [Exec.acc?, hev, Op.writes] at hnw ⊢
    obtain ⟨t, i, y, h1, h2, h3, h4, h5 | h5⟩ := feeds TN hev hbw hl'
    · obtain ⟨t', n, u, j, rc, b0, x, hr, q2, q3, -, q4, -, -, q5, -⟩ := unit_pos hev
      rw [h1] at q3; cases q3
      have Nx := W.nx hr
      have hk := List.all_eq_true.1 outs_far _ h5
      split at hk
      swap
      · cases hk
      rename_i dst src n0 mb hln
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hk
      have hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) := by
        rcases Nx.next with hv | hf
        · exact hv
        · rw [(Nx.fails rfl hf).1] at q2; simp at q2
      obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, -, hvs, -, hps, hls, -, -, hsg, hrc⟩ := Nx.rec_bulk hln hv (.inl ⟨_, rfl⟩)
      have hw0 : b0.op.writes = false := by rw [← q5]; exact hbw
      rw [q4] at hl'
      rcases mem_copy hrc q2 with q9 | q9 | ⟨q9, -⟩ | ⟨q9, -⟩
      · obtain ⟨u2, rfl⟩ := q9
        obtain ⟨v, g1, g2⟩ := mapM_mem hls _ hl'
        obtain ⟨p, g3, g4⟩ := List.mem_filterMap.1 g1
        obtain ⟨g3, -⟩ := List.mem_filter.1 g3
        unfold Env.copies at hps
        replace hps := bind_iff.1 hps
        obtain ⟨kv, -, hps⟩ := hps
        replace hps := bind_iff.1 hps
        obtain ⟨_, -, hps⟩ := hps
        cases hps
        obtain ⟨j', -, rfl⟩ := List.mem_map.1 g3
        cases g4
        obtain ⟨o', g5, g6, g7⟩ := W.set.own_inv t g2
        obtain ⟨-, rfl⟩ := sm_inj g7
        obtain ⟨tm, g8, g9⟩ := (Option.any_eq_true _ _).1 hk.2
        obtain ⟨σ, g10, -⟩ := tried h2 h3 hk.1 g9
        rw [rd_ok Nx.win Nx.lt32 Nx.on.2 g8] at hvs
        rw [Option.some.inj hvs, ble_dec, decide_eq_true_eq] at g10
        rw [adr_def] at g6
        have : rk t = t.1.val % 2 := rfl
        omega
      · cases hsg' : sg with
        | none => rw [hsg'] at q9; cases q9
        | some z =>
          rw [hsg'] at q9; cases Option.mem_toList.1 q9
          rw [hsg'] at hsg
          cases vm with
          | none => cases hsg
          | some m =>
            simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hsg
            obtain ⟨_, ⟨l1, -, rfl⟩, h⟩ := hsg
            cases h; cases hw0
      · rw [q9] at hw0; cases hw0
      · rw [q9] at hw0; cases hw0
    · omega
  | own t r j y =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    refine ⟨t, i, j, y, rfl, ?_⟩
    cases y with
    | acc b =>
      have hv := valid_of_ev hev (by simp) hr
      have hil := (List.getElem?_eq_some_iff.1 hr).1
      have hp := past_of hev
      have N := W.nx hr
      have hlen : W.pc t i < len := N.lt
      obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
      obtain ⟨st, h8, h9⟩ := Option.bind_eq_some_iff.1 hx
      have h8 := List.mem_of_getElem? h8
      have h9 := List.mem_of_getElem? h9
      have hg := bare N hv hln h8
      subst hg
      have hbw : b.op.writes = false := by
        rcases b with ⟨f, op⟩
        unfold Exec.Writes at hnw
        cases op <;> simp [Exec.acc?, hev, Op.writes, Op.mapR] at hnw ⊢
      have hbl : sm c o ∈ b.fp := by simpa only [Exec.In, Exec.fp, hev, Ev.fp] using hl
      have hh : Holds rc b.fp false := .inl ⟨st, h8, b, h9, rfl, by simp [hbw]⟩
      have key : loadFar (W.pc t i) = true → special i' = false → W.pc t i = 287 ∨ W.pc t i = 5632 := fun h1 h2 => by
        obtain ⟨x, hx, -, v, j', hval, hj, he, -⟩ := tap_ok W.set N hln h2 hh hbl
        have hx : x ∈ taps (line (W.pc t i)).2 := by rw [hln]; exact hx
        unfold loadFar at h1
        simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
        rcases h1 with h1 | ⟨⟨h24, h1⟩, h3⟩
        · simpa [Nat.beq_eq] using h1
        exfalso
        have h1 := List.all_eq_true.1 h1 x hx
        have h1 : x.n ≤ 1024 := by simpa [ble_dec] using h1
        have h4 : outside 0 64 x.n v = true := by
          rcases h3 with (h3 | h3) | h3
          · exact odd_addr TN hil hp h3 hx hval
          · exact (far_out hil hp (List.all_eq_true.1 h3 x hx) hval).1
          · exact apart hil hp h24 (List.all_eq_true.1 h3 x hx) hval
        exact outside_no h4 h1 hj he (Nat.zero_le _) ho hos
      have hk := List.all_eq_true.1 loads_far _ (List.mem_range.2 hlen)
      rw [hln] at hk
      rcases own_reads W.set N hv hln h8 h9 hbw hbl with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, w0, _, _, _, rfl⟩ | ⟨a, n1, v, j1, rfl, h10, h11, h12⟩
      · exact key hk rfl
      · cases w0 with
        | cluster => exact key hk rfl
        | generic =>
          have := List.all_eq_true.1 special_kinds _ (List.mem_range.2 hlen)
          rw [hln] at this; cases this
        | sp s =>
          cases s with
          | shared => exact key hk rfl
          | global | param => obtain ⟨x, hx, -⟩ := tap_ok W.set N hln rfl hh hbl; cases hx
          | _ =>
            have := List.all_eq_true.1 special_kinds _ (List.mem_range.2 hlen)
            rw [hln] at this; cases this
      · exfalso
        have h4 := List.all_eq_true.1 alloc_lines.1 _ (List.mem_range.2 hlen)
        rw [hln, Nat.beq_eq] at h4
        have h8 : (W.st t i).val (env k d t) (.disp 116 32 0) = some (adr t.1 205936) := by
          have := val hil hp h4 (by decide) _ _ line2735.2.2.1 (fun _ => rfl)
          rw [this, adr_def]; rfl
        have h9 : a = .disp 116 32 0 := by
          have h10 := hln
          rw [h4] at h10
          have h11 : line 146 = (none, .alloc (.disp 116 32 0) (.reg 117)) := by decide +kernel
          rw [h11] at h10; injection h10 with _ h10; injection h10 with h10 _; exact h10.symm
        rw [h9] at h10
        cases h10.symm.trans h8
        obtain ⟨o', h13, h14, h15⟩ := W.set.own_inv t h12
        obtain ⟨-, rfl⟩ := sm_inj h15
        rw [adr_def, adr_def] at h14; omega
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm

/-- What a use of a count is. -/
inductive Use1 (W : World k d C) (c x : Nat) (e : W.E) (t : Thread k) (i : Nat) : Prop
  | zero (pc : W.pc t i = 153) (w : wp t = 0) (l : ln t = x) (ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨cword c x, .write .weak 0⟩))
  | add (pc : W.pc t i = 273 ∨ W.pc t i = 326) (v : Val) (ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨cword c x, .rmw (.strong (.relaxed, .relaxed) .cta) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩))
  | load (pc : W.pc t i = 287) (w : wp t = 0) (l : ln t = x) (v : Val) (ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨cword c x, .read .weak .ret v⟩))
  | base (pc : W.pc t i = 293) (w : wp t = 0) (l : ln t = x) (n : Nat) (ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨cword c x, .write .weak n⟩))

theorem old_own {e : W.E} (h : Old W e) {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) : cnt (W.st t) 5430 i = 0 := by
  obtain ⟨t', i', ⟨i0, j', y', h1, h2⟩, h3⟩ := h
  rcases h2 with rfl | h2
  · rw [he] at h1; cases h1; exact h3
  · obtain ⟨b, hb⟩ := unitOf_some h2; rw [he] at hb; cases hb

/-- **Every use of a count from before the last barrier.** -/
theorem old_use (W : World k d C) {e : W.E} {c o : Nat} (hE : Old W e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm c o)) (ho : o < 64) : ∃ t i, Use1 W c (o / 4) e t i ∧ t.1.val = c ∧ wp t < 4 := by
  have late : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → 5431 ≤ W.pc t i ∧ W.pc t i < 5873 → 0 < cnt (W.st t) 5430 i := fun {t i} h1 h2 =>
    (W.way t).dom dom_end h1.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h2) ((W.way t).pc_lt h1)
  have hi : ¬W.H.IsInit e := by
    obtain ⟨t', i', ⟨i0, j', y', h1, h2⟩, -⟩ := hE
    rintro ⟨l, v, h⟩
    rcases h2 with rfl | h2
    · rw [h] at h1; cases h1
    · obtain ⟨b, hb⟩ := unitOf_some h2; rw [h] at hb; cases hb
  by_cases hw : W.H.Writes e
  · obtain ⟨u, j, rc, hr, hv, hp, ⟨e0, j0, y0, he0, h4⟩, rfl, h1⟩ := low_write hl hi hw ho
    have hj := (List.getElem?_eq_some_iff.1 hr).1
    obtain rfl : (W.runs u)[j] = rc := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hr)
    rcases h1 with h1 | h1
    swap
    · -- the copies for the output come later
      exfalso
      have hz : cnt (W.st u) 5430 j = 0 := by
        rcases h4 with rfl | h4
        · exact old_own hE he0
        · obtain ⟨t', i', ⟨i0, j', y', h5, h6⟩, h7⟩ := hE
          rcases h6 with rfl | h6
          · obtain ⟨b, hb⟩ := unitOf_some h4; rw [h5] at hb; cases hb
          · rw [h4] at h6; cases h6; rw [he0] at h5; cases h5; exact h7
      have h2 : W.pc u j = 5507 ∨ W.pc u j = 5613 := by simpa [lateB, Nat.beq_eq] using h1
      have := late hj (by omega)
      omega
    have own : ∀ {b : Access Loc Empty .thread}, (W.runs u)[j] = ⟨[[.acc b]], []⟩ → W.H.ev e = .own u (u, j) 0 (.acc b) := fun {b} hrc => by
      rcases h4 with rfl | h4
      · obtain ⟨rfl, rfl⟩ := rec_one he0 hr (by rw [hrc]); exact he0
      · exfalso
        obtain ⟨b', hb⟩ := unitOf_some h4
        obtain ⟨t', n, u', j', rc', b0, x', q1, q2, q3, -⟩ := unit_pos hb
        rw [he0] at q3; cases q3
        obtain rfl := Option.some.inj (hr.symm.trans q1)
        rw [hrc] at q2; simp at q2
    have hin : ∀ {b : Access Loc Empty .thread} {x : Nat}, W.H.ev e = .own u (u, j) 0 (.acc b) → b.fp = cword u.1 x → x = o / 4 := fun {b x} h5 h6 => by
      simp only [Exec.In, Exec.fp, h5, Ev.fp] at hl
      rw [h6] at hl; exact (mem_wd.1 hl).2.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h | h
    · obtain ⟨a1, a2, a3⟩ := at153 hj hp h
      have a4 := own a3
      have a5 := hin a4 rfl
      exact ⟨u, j, .zero h a1 a5 (by rw [← a5]; exact a4), rfl, by omega⟩
    · obtain ⟨a1, a2, a3, v, a4⟩ := count_at hj hp (.inl h)
      have a5 := hin (own a4) rfl
      exact ⟨u, j, .add (.inl h) v (by rw [← a5]; exact own a4), rfl, a1⟩
    · obtain ⟨a1, a2, a3⟩ := at293 hj hp h
      have a4 := own a3
      have a5 := hin a4 rfl
      exact ⟨u, j, .base h a1 a5 _ (by rw [← a5]; exact a4), rfl, by omega⟩
    · obtain ⟨a1, a2, a3, v, a4⟩ := count_at hj hp (.inr h)
      have a5 := hin (own a4) rfl
      exact ⟨u, j, .add (.inr h) v (by rw [← a5]; exact own a4), rfl, a1⟩
  · obtain ⟨t, i, j, y, h1, h2⟩ := low_read W hl hi hm hw ho
    have hil := ev_len h1
    have hp := past_of h1
    rcases h2 with h2 | h2
    · obtain ⟨a1, a2, u, pk, a3, -⟩ := at287 hil hp h2
      obtain ⟨rfl, rfl⟩ := rec_one h1 (List.getElem?_eq_getElem hil) (by rw [a3])
      simp only [Exec.In, Exec.fp, h1, Ev.fp] at hl
      obtain ⟨rfl, h3⟩ := mem_wd.1 hl
      exact ⟨t, i, .load h2 a1 h3.symm u (by rw [h3]; exact h1), rfl, by omega⟩
    · have := late hil (by rw [h2]; decide)
      have := old_own hE h1; omega

theorem Use1.facts {c x : Nat} {e : W.E} {t : Thread k} {i : Nat} (h : Use1 W c x e t i) : (∃ op, W.H.ev e = .own t (t, i) 0 (.acc ⟨cword c x, op⟩)) ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic ∧ W.pc t i < 364 ∧ i < (W.runs t).length := by
  have hp : W.pc t i < 364 := by rcases h with ⟨h, _, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩ <;> omega
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact ⟨⟨_, h⟩, by simp [Exec.tcgen05, h], proxy_own h (by simp), hp, ev_len h⟩
/-- What stands before what, of two uses in the block. -/
theorem Use1.before {c x : Nat} (hx : x < 16) {a b : W.E} {t u : Thread k} {i j : Nat} (ha : Use1 W c x a t i) (hb : Use1 W c x b u j) (h1 : t.1.val = c) (h2 : u.1.val = c) (w1 : wp t < 4) (w2 : wp u < 4) (h : W.pc t i < W.pc u j) : W.H.AtomicWith a b ∨ W.H.BasePath a b := by
  obtain ⟨⟨oa, ea⟩, ta, -, -, la⟩ := ha.facts
  obtain ⟨⟨ob, eb⟩, tb, -, lt, lb⟩ := hb.facts
  have hc := h1.trans h2.symm
  rcases ha with ⟨pa, wa, xa, va⟩ | ⟨pa, na, va⟩ | ⟨pa, wa, xa, na, va⟩ | ⟨pa, wa, xa, na, va⟩
  · -- the zero stands before all else
    right
    obtain ⟨z, u0, iz, z1, z2, z3, z4, z5, z6⟩ := zeroed eb tb (by rcases hb with ⟨h, _, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩ <;> omega) hx
    obtain rfl := thr_ext (z1.trans hc.symm) (z2.trans wa.symm) (z3.trans xa.symm)
    obtain rfl := only_once once287.2 (ev_len z5) la z4 pa
    rwa [own_one (List.getElem?_eq_getElem la) (by rw [(at153 la (past_of ea) pa).2.2]; rfl) va z5]
  · rcases hb with ⟨pb, -, -, vb⟩ | ⟨pb, nb, vb⟩ | ⟨pb, -, -, nb, vb⟩ | ⟨pb, -, -, nb, vb⟩
    · omega
    · exact .inl (.inl (.of_cta va vb ((cta_own va).trans (hc.trans (cta_own vb).symm)) rfl rfl))
    · exact .inr (bar0_before ea eb ta tb hc w1 w2 (by omega) (.inl (by omega)))
    · exact .inr (bar0_before ea eb ta tb hc w1 w2 (by omega) (.inl (by omega)))
  · right
    rcases hb with ⟨pb, wb, xb, vb⟩ | ⟨pb, nb, vb⟩ | ⟨pb, wb, xb, nb, vb⟩ | ⟨pb, wb, xb, nb, vb⟩
    · omega
    · exact bar0_before ea eb ta tb hc w1 w2 (by omega) (.inr (by omega))
    · omega
    · obtain rfl := thr_ext hc (wa.trans wb.symm) (xa.trans xb.symm)
      obtain ⟨m1, m2, m3, -⟩ := (W.way t).at_ (q := 287) lb.le pb (by decide) (by decide +kernel) (by decide)
      have := only_once once287.1 m3 la m2 pa
      exact path ea eb (.inl (by omega)) ta tb
  · right
    rcases hb with ⟨pb, wb, xb, vb⟩ | ⟨pb, nb, vb⟩ | ⟨pb, wb, xb, nb, vb⟩ | ⟨pb, wb, xb, nb, vb⟩
    · omega
    · exact bar0_before ea eb ta tb hc w1 w2 (by omega) (.inr (by omega))
    · omega
    · omega
theorem once293 : onceOk len [293] [(294, len)] = true := by decide +kernel
/-- Of two uses at one line both are one, or both are adds. -/
theorem Use1.same {c x : Nat} {a b : W.E} {t u : Thread k} {i j : Nat} (ha : Use1 W c x a t i) (hb : Use1 W c x b u j) (h1 : t.1.val = c) (h2 : u.1.val = c) (h : W.pc t i = W.pc u j) : a = b ∨ W.H.AtomicWith a b := by
  have hc := h1.trans h2.symm
  have lone : ∀ {p : Nat} {oa ob : Op Empty .thread}, onceOk len [p] [(p + 1, len)] = true → W.pc t i = p → (wp t = 0 ∧ ln t = x) → (wp u = 0 ∧ ln u = x) → W.H.ev a = .own t (t, i) 0 (.acc ⟨cword c x, oa⟩) → W.H.ev b = .own u (u, j) 0 (.acc ⟨cword c x, ob⟩) → (∃ y, (W.runs t)[i]?.bind (·.own[0]?) = some [y]) → a = b := fun {p oa ob} ho hp ⟨g1, g2⟩ ⟨g3, g4⟩ ea eb ⟨y, hy⟩ => by
    obtain rfl := thr_ext hc (g1.trans g3.symm) (g2.trans g4.symm)
    obtain rfl := only_once ho (ev_len ea) (ev_len eb) hp (h ▸ hp)
    obtain ⟨rc, h3, h4⟩ := Option.bind_eq_some_iff.1 hy
    exact own_one h3 h4 ea eb
  have hi := ha.facts.2.2.2.2
  have hr := List.getElem?_eq_getElem hi
  rcases ha with ⟨pa, wa, xa, va⟩ | ⟨pa, na, va⟩ | ⟨pa, wa, xa, na, va⟩ | ⟨pa, wa, xa, na, va⟩ <;> rcases hb with ⟨pb, wb, xb, vb⟩ | ⟨pb, nb, vb⟩ | ⟨pb, wb, xb, nb, vb⟩ | ⟨pb, wb, xb, nb, vb⟩ <;> first | omega | skip
  · exact .inl (lone once287.2 pa ⟨wa, xa⟩ ⟨wb, xb⟩ va vb ⟨_, by rw [hr, (at153 hi (past_of va) pa).2.2]; rfl⟩)
  · exact .inr (.inl (.of_cta va vb ((cta_own va).trans (hc.trans (cta_own vb).symm)) rfl rfl))
  · obtain ⟨-, -, u, pk, h3, -⟩ := at287 hi (past_of va) pa
    exact .inl (lone once287.1 pa ⟨wa, xa⟩ ⟨wb, xb⟩ va vb ⟨_, by rw [hr, h3]; rfl⟩)
  · exact .inl (lone once293 pa ⟨wa, xa⟩ ⟨wb, xb⟩ va vb ⟨_, by rw [hr, (at293 hi (past_of va) pa).2.2]; rfl⟩)

/-- **The shared words of the counts are safe in their first use.** -/
theorem safe_old_counts (W : World k d C) : ∀ c o, o < 64 → SafeOld W c o := by
  intro c o ho
  have hx : o / 4 < 16 := by omega
  have hbar : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.pc t i < 364 → cntL (barLs 1) (W.st t) i = 0 := fun {t i} h1 h2 => by
    have := lap_at ct1 (by decide) h1 (a := 0) (by simp only [tab]; rw [show (Nat.ble 0 (W.pc t i) && Nat.blt (W.pc t i) 365) = true by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]; rfl)
    omega
  refine ⟨fun {e} hE hm hl => ?_, fun {a b} hA hB hne hw hm hla hlb _ => ?_, fun {e} hE hr hl => ?_, fun _ {e} hE hR => ?_, fun {a e t i j y} hA hm hl hc hw hn he ht => ?_⟩
  · obtain ⟨t, i, U, -⟩ := old_use W hE hm hl ho
    rcases U with ⟨_, _, _, h⟩ | ⟨_, v, h⟩ | ⟨_, _, _, v, h⟩ | ⟨_, _, _, n, h⟩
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
  · obtain ⟨t, i, U, hc, h4⟩ := old_use W hA (.inr hw) hla ho
    obtain ⟨u, j, V, hd, h5⟩ := old_use W hB hm hlb ho
    have pa := U.facts.2.2.1
    have pb := V.facts.2.2.1
    rcases Nat.lt_trichotomy (W.pc t i) (W.pc u j) with h | h | h
    · rcases U.before hx V hc hd h4 h5 h with h | h
      · exact .inl h
      · exact .inr (.inl (W.ha.base_cause h pa pb))
    · rcases U.same V hc hd h with h | h
      · exact absurd h hne
      · exact .inl h
    · rcases V.before hx U hd hc h5 h4 h with h | h
      · exact .inl h.symm
      · exact .inr (.inr (.inl (W.ha.base_cause h pb pa)))
  · obtain ⟨t, i, U, hc, h4⟩ := old_use W hE (.inl hr) hl ho
    obtain ⟨⟨op, he⟩, te, pe, -, -⟩ := U.facts
    have h242 : 242 ≤ W.pc t i := by
      rcases U with ⟨_, _, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨_, _, _, n, h⟩
      · simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR] at hr
      · omega
      · omega
      · simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR] at hr
    obtain ⟨z, u0, iz, z1, z2, z3, z4, z5, z6⟩ := zeroed he te h242 hx
    refine ⟨z, ⟨u0, iz, ⟨z, _, _, z5, .inl rfl⟩, ?_⟩, by simp [Exec.Writes, Exec.acc?, z5, Op.writes, Op.mapR], not_init_own z5, ?_, fun h => ?_, W.ha.base_cause z6 (proxy_own z5 (by simp)) pe⟩
    · have := hbar (ev_len z5) (by omega)
      have := cnt_le_cntL (L := barLs 1) (K := 5430) (st := W.st u0) (by decide) iz
      omega
    · simp only [Exec.In, Exec.fp, z5, Ev.fp]; exact mem_wd.2 ⟨hc.symm, rfl⟩
    · rw [h, he] at z5
      obtain rfl := (Event.own.inj z5).1
      obtain rfl : i = iz := congrArg Prod.snd (Event.own.inj z5).2.1
      omega
  · obtain ⟨hm, hl, -, h3⟩ := hR
    obtain ⟨t, i, U, hc, -⟩ := old_use W hE hm hl ho
    obtain ⟨⟨op, he⟩, -⟩ := U.facts
    refine absurd ?_ h3
    rw [(home_sm W c o).1, show W.H.originCta e = W.H.ctaOf e by simp only [Exec.originCta, he], cta_own he, hc]
  · obtain ⟨u, i', U, hd, h4⟩ := old_use W hA hm hl ho
    obtain ⟨⟨op, ha⟩, ta, -, h5, h6⟩ := U.facts
    have h7 := hbar h6 h5
    have h8 := cnt_le_cntL (L := barLs 1) (K := 5430) (st := W.st t) (by decide) i
    have mem : ∀ {v : Thread k}, wp v < 4 ∨ 8 ≤ wp v → wp v ∈ barW (1 : Fin 16).val := fun {v} h => by
      have := W.wp_lt v
      change wp v ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    exact (bar_cross (b := 1) ha he (hd.trans hc.symm) (mem (.inl h4)) (mem (.inr hw)) (by change W.pc u i' ∉ [364, 577, 2758, 5430]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by change cntL (barLs 1) _ _ < cntL (barLs 1) _ _; omega) ta ht).reach
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_old_counts
