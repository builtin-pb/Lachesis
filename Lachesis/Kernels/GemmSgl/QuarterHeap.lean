import Kernels.GemmSgl.QuarterBuffers
import Kernels.GemmSgl.QuarterSquares

/-! # The host's memory and the parameter

Nobody writes what the host gave. The result is written by the copies of the store buffers alone; two of them that meet at a byte are of one quarter of one square, by lanes of one warp, so they write the same bytes with the same numbers.
-/

namespace Lachesis.GemmSgl.Quarter
open Front Exec

attribute [local irreducible] outPairs

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i j : Nat} {x x' : Entry} {y : Ev Loc} {e a b s s' w : E} {l : Loc} {c p v v' q q' n : Nat}

/-! ## A byte of the result -/

/-- Where a byte of the result lies in it. -/
theorem out_at {X Y Z q1 q0 z : Nat} (h : Arr.out.at k X Y Z q1 q0 z = some l) : X + q0 < N k ∧ Y + q1 < M k ∧ k.allocLoc 1 (Arr.out.addr k + (2 * (N k * (Y + q1) + (X + q0)) + z)) = some l := by
  unfold Arr.at at h; split at h
  · rename_i h1; exact ⟨h1.1, h1.2.1, h⟩
  · cases h

theorem out_given {X Y Z q1 q0 z : Nat} (h : Arr.out.at k X Y Z q1 q0 z = some l) (hz : z < 2) : ¬Given k d l := by
  obtain ⟨h1, h2, h3⟩ := out_at h
  intro hg
  refine hg.2.2 _ ?_ h3
  have := Nat.mul_le_mul_left (N k) (show Y + q1 + 1 ≤ M k from h2)
  rw [Nat.mul_add, Nat.mul_one] at this
  change _ < 2 * (M k * N k)
  rw [Nat.mul_comm (M k)]; omega

theorem out_inj {X Y Z X' Y' Z' u u' : Nat} (hX : X % 32 = 0) (hX' : X' % 32 = 0) (hY : Y % 128 = 0) (hY' : Y' % 128 = 0) (hu : u < 8192) (hu' : u' < 8192)
    (h : Arr.out.at k X Y Z (u / 64) (u / 2 % 32) (u % 2) = some l) (h' : Arr.out.at k X' Y' Z' (u' / 64) (u' / 2 % 32) (u' % 2) = some l) : X = X' ∧ Y = Y' := by
  obtain ⟨h1, h2, h3⟩ := out_at h; obtain ⟨h1', h2', h3'⟩ := out_at h'
  have e := KLaunch.allocLoc_inj h3 h3'
  have e1 : N k * (Y + u / 64) + (X + u / 2 % 32) = N k * (Y' + u' / 64) + (X' + u' / 2 % 32) := by omega
  have e2 : Y + u / 64 = Y' + u' / 64 := by
    have := congrArg (· / N k) e1
    simpa [Nat.mul_add_div (by omega : 0 < N k), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h1'] using this
  rw [e2] at e1; omega

/-! ## A copy of the result -/

/-- Event `a` is, for quarter `q` of square `v`, thread `t`'s copy, whose source its unit read at `s`. -/
structure Out (W : World k d E) (t : Thread k) (v q : Nat) (a s : E) : Prop where
  wp : wp t = 4
  lt : q < 4 ∧ v < W.sq (World.clu t)
  from_ : ∀ {p}, sm t.1 p ∈ W.H.fp s → Buf W t.1 p v q 1 s
  do_ : ∃ i x i0, W.Do t i x 0 (.issue .bulkGroup) i0 ∧ On v (cpL q) x
  fp : ∃ L : List (Loc × Loc), L = outPairs k t.1 (bufAt q) ((firstCol k t.1 (W.ans (World.clu t)) v + 32 * q) % 2 ^ 32) (ownRow k t.1 (W.ans (World.clu t)) v) (slice k t.1 (W.ans (World.clu t)) v) ∧ W.H.fp a = L.map (·.2) ∧ W.H.fp s = L.map (·.1)
  copy : ∃ i0 f, W.H.ev a = .unit i0 ⟨f, .copy s⟩
  read : ∃ i0 f v, W.H.ev s = .unit i0 ⟨f, .read .weak (.feed .src) v⟩

theorem out_of (R : W.Right) {X Y Z : Nat} {i0 : E} {v0 : Val} (D : W.Do t i x 0 (.issue .bulkGroup) i0) (ha : x.act = .store q X Y Z)
    (he : W.H.ev a = .unit i0 ⟨(outPairs k t.1 (bufAt q) X Y Z).map (·.2), .copy s⟩) (hs : W.H.ev s = .unit i0 ⟨(outPairs k t.1 (bufAt q) X Y Z).map (·.1), .read .weak (.feed .src) v0⟩) : ∃ v, Out W t v q a s := by
  have S := stands (R.mem D).1
  unfold Stands at S; rw [ha] at S
  obtain ⟨hw, -, hq, v, hv, h1, h2, h3, rfl, rfl, rfl⟩ := S
  exact ⟨v, hw, ⟨hq, hv⟩, fun hl => .copy D ha hs rfl hw hv ⟨h1, h2, h3⟩ (by simpa only [Exec.fp, hs] using hl), ⟨i, x, i0, D, h1, h2, h3⟩, ⟨_, rfl, by simp only [Exec.fp, he], by simp only [Exec.fp, hs]⟩, ⟨_, _, he⟩, ⟨_, _, _, hs⟩⟩

theorem Out.bytes (h : Out W t v q a s) (hl : W.H.In a l) : ∃ u < 8192, Arr.out.at k ((firstCol k t.1 (W.ans (World.clu t)) v + 32 * q) % 2 ^ 32) (ownRow k t.1 (W.ans (World.clu t)) v) (slice k t.1 (W.ans (World.clu t)) v) (u / 64) (u / 2 % 32) (u % 2) = some l := by
  obtain ⟨L, hL, h1, -⟩ := h.fp
  rw [Exec.In, h1, hL] at hl; exact pairs_snd hl
theorem Out.shared (h : Out W t v q a s) (hl : l ∈ W.H.fp s) : ∃ p, l = sm t.1 p := by
  obtain ⟨L, hL, -, h2⟩ := h.fp
  rw [h2, hL] at hl; obtain ⟨p, h, -⟩ := pairs_fst hl; exact ⟨p, h⟩

/-- **A copy reads what was stored for its quarter in its square.** -/
theorem read_from (R : W.Right) (hq : q < 4) (h : Buf W c p v q 1 s) (hr : W.H.rf w (sm c p) s) : Buf W c p v q 0 w := by
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hr
  obtain ⟨P, hP⟩ := h.source R hq
  have hPl := hP.data.2.2.2.1
  have hPw : W.H.Writes P := by cases hP with | put D => simp [Exec.Writes, acc?, D.ev, Op.writes]
  have hPi : ¬W.H.IsInit P := by cases hP with | put D => exact not_init_own D.ev
  have hPs : P ≠ s := by rintro rfl; cases hP with | put D => cases h with | copy _ _ he => rw [D.ev] at he; cases he
  have hc := hP.lt R hq hq rfl h hPs (.inr ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩) (.inl rfl)
  by_cases hi : W.H.IsInit w
  · exact (W.ha.no_read_init hr hi hPw hPl hPi hPs hc).elim
  have hb := h.quarter
  obtain ⟨v', q', κ, hq', h'⟩ := buf_of R (by unfold bufAt at hb; omega) hi hwl
  obtain rfl := (h'.data.2.1 hw).1
  have hb' := h'.quarter
  have he : q' % 2 = q % 2 := by unfold bufAt at hb hb'; omega
  rcases (by omega : (v < v' ∨ v = v' ∧ q < q') ∨ v = v' ∧ q = q' ∨ v' < v ∨ v' = v ∧ q' < q) with hlt | ⟨rfl, rfl⟩ | hlt
  · exact (W.ha.not_cause_rf hr (h.lt R hq hq' he.symm h' (by rintro rfl; cases h' with | put D => cases h with | copy _ _ he => rw [D.ev] at he; cases he) (hlt.imp_right fun h => ⟨h.1, .inl h.2⟩) (.inr rfl))).elim
  · exact h'
  · have ne : w ≠ P := by
      rintro rfl
      cases h' with | put D _ _ _ _ _ _ hp => cases hP with | put D' _ _ _ _ _ _ hp' =>
        have h1 := D.ev.symm.trans D'.ev
        simp only [Event.own.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := h1
        cases D.tag.symm.trans D'.tag
        have := hp.1.symm.trans hp'.1; have := hp.2.2.symm.trans hp'.2.2; have := later q' hq' q hq; omega
    have hco := W.ha.co_of_cause hw hPw ⟨_, hwl, hPl⟩ ne (h'.lt R hq' hq he hP ne (hlt.imp_right fun h => ⟨h.1, .inl h.2⟩) (.inl rfl))
    exact (W.ha.no_read_overwritten hr hPw hPl ne.symm hPs hc hco).elim

theorem Out.source (R : W.Right) (h : Out W t v q a s) (hr : W.H.rf w l s) : ∃ p, l = sm t.1 p ∧ Buf W t.1 p v q 0 w := by
  have hl := (W.ha.wf.rf_wf _ _ _ hr).2.2.2
  obtain ⟨p, rfl⟩ := h.shared hl
  exact ⟨p, rfl, read_from R h.lt.1 (h.from_ hl) hr⟩

theorem Out.reads (h : Out W t v q a s) : W.H.Reads s := by obtain ⟨_, _, _, h⟩ := h.read; simp [Exec.Reads, acc?, h, Op.reads]

theorem Out.num (R : W.Right) (h : Out W t v q a s) : ∃ n, W.H.rv s = .num n :=
  (W.ha.wf.rv_wf s h.reads).number fun w l hw => by
    obtain ⟨p, -, hb⟩ := h.source R hw
    cases hb with | put D => simp [Exec.wv, acc?, D.ev, Val.obj]

theorem Out.wv (h : Out W t v q a s) : W.H.wv a = W.H.rv s := by obtain ⟨_, _, h⟩ := h.copy; simp [Exec.wv, h, acc?]

/-- **The lanes that copy a quarter write the same.** -/
theorem Out.same (R : W.Right) (h : Out W t v q a s) (h' : Out W u v q b s') (hc : t.1 = u.1) : W.H.SameWrite a b := by
  have hclu : World.clu t = World.clu u := by unfold World.clu; rw [hc]
  have only {t : Thread k} {a s : E} (h : Out W t v q a s) : W.H.WriteOnly a := by obtain ⟨_, _, h⟩ := h.copy; exact ⟨by simp [Exec.Writes, acc?, h, Op.writes], by simp [Exec.Reads, acc?, h, Op.reads]⟩
  obtain ⟨L, hL, f1, f2⟩ := h.fp
  obtain ⟨L', hL', f1', f2'⟩ := h'.fp
  obtain rfl : L = L' := by rw [hL, hL', hc, hclu]
  obtain ⟨m, hm⟩ := h.num R
  obtain ⟨m', hm'⟩ := h'.num R
  have hfp : W.H.fp s = W.H.fp s' := f2.trans f2'.symm
  have h8 : ∀ l ∈ W.H.fp s, (W.H.space l).bits = 8 := fun l hl => by
    obtain ⟨p, rfl⟩ := h.shared hl; rw [(W.sp_sm _ _).1]; rfl
  -- both lanes read each byte from the one store of it
  have ret {t : Thread k} {a s : E} {m : Nat} (h : Out W t v q a s) (hm : W.H.rv s = .num m) := (W.ha.wf.rv_wf s h.reads).resolve_left (by rw [hm]; rintro ⟨h, -⟩; cases h)
  have hmm : m = m' := by
    have b1 := W.ha.rv_num_lt h.reads hm
    have b2 := W.ha.rv_num_lt h'.reads hm'
    rw [← hfp] at b2
    rw [width_sum h8] at b1 b2
    refine num_eq_of_parts b1 b2 fun i hi => ?_
    have hl : (W.H.fp s)[i]? = some (W.H.fp s)[i] := List.getElem?_eq_getElem hi
    have hin := List.getElem_mem hi
    obtain ⟨w, hw⟩ := W.ha.wf.rf_total s _ h.reads hin
    obtain ⟨w', hw'⟩ := W.ha.wf.rf_total s' _ h'.reads (show (W.H.fp s)[i] ∈ W.H.fp s' by rw [← hfp]; exact hin)
    obtain ⟨p, e, B⟩ := h.source R hw
    obtain ⟨p', e', B'⟩ := h'.source R hw'
    obtain ⟨-, rfl⟩ := sm_inj (e.symm.trans e')
    obtain rfl := B.inj R (by rw [hc]; exact B')
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 (W.ha.wf.rf_wf _ _ _ hw).2.2.1
    obtain ⟨z, hz⟩ : ∃ z, W.H.wv w = .num z := by cases B with | put D => exact ⟨_, by simp [Exec.wv, acc?, D.ev]; rfl⟩
    have p1 := ((ret h hm).2 w _ hw).2 i g _ hl hg (by rw [hz, h8 _ hin]; rfl)
    have p2 := ((ret h' hm').2 w _ hw').2 i g _ (by rw [← hfp]; exact hl) hg (by rw [hz, h8 _ hin]; rfl)
    rw [hm, h8 _ hin] at p1; rw [hm', h8 _ hin] at p2
    exact Option.some.inj (p1.trans p2.symm)
  exact ⟨only h, only h', f1.trans f1'.symm, by rw [h.wv, h'.wv, hm, hm', hmm], by rw [h.wv, hm]⟩

/-- **Two copies that write one byte of the result are of one quarter of one square, in one block.** -/
theorem Out.meet (R : W.Right) (h : Out W t v q a s) (h' : Out W u v' q' b s') (hl : W.H.In a l) (hl' : W.H.In b l) : v = v' ∧ q = q' ∧ t.1 = u.1 := by
  obtain ⟨g, hg, h1⟩ := h.bytes hl; obtain ⟨g', hg', h1'⟩ := h'.bytes hl'
  have mod32 {c z : Nat} {a : Nat → Nat} (q : Nat) : (firstCol k c a z + 32 * q) % 2 ^ 32 % 32 = 0 := by unfold firstCol; omega
  have mod128 {c z : Nat} {a : Nat → Nat} : ownRow k c a z % 128 = 0 := by unfold ownRow; omega
  obtain ⟨eX, eY⟩ := out_inj (mod32 q) (mod32 q') mod128 mod128 hg hg' h1 h1'
  obtain ⟨i, x, i0, D, hx⟩ := h.do_; obtain ⟨i', x', i0', D', hx'⟩ := h'.do_
  obtain ⟨r, hr, c1, c2, c3, c4, c5⟩ := square W.set t.1.isLt (R.real D hx.1 h.lt.2)
  obtain ⟨r', hr', c1', c2', c3', c4', c5'⟩ := square W.set u.1.isLt (R.real D' hx'.1 h'.lt.2)
  obtain ⟨rfl, g1, g2, rfl⟩ := square_inj W.set hr hr' c1 c1' ⟨c2, c3⟩ ⟨c2', c3'⟩ h.lt.1 h'.lt.1 eY eX
  obtain ⟨hclu, hv⟩ := square_once R D D' (by rw [h.wp]) (by rw [h'.wp]) hx.1 hx'.1 h.lt.2 h'.lt.2 c4 c4' c5 c5'
  refine ⟨hv, rfl, Fin.ext (block_ext W.set t.1.isLt u.1.isLt hclu ?_)⟩
  rw [(W.set.place t.1.isLt).2.2.2, (W.set.place u.1.isLt).2.2.2, g1, g2]

/-! ## The host's memory -/

/-- What touches the host's memory or the parameter: a copy that writes the result, or a read of what nobody writes. -/
theorem host_use (R : W.Right) (hm : (∃ i o, l = .heap i o) ∨ ∃ j, l = .byte par.name none j) (hi : ¬W.H.IsInit e) (hl : W.H.In e l) :
    (∃ t v q s, Out W t v q e s) ∨ W.H.Data e ∧ ¬W.H.Writes e ∧ ((∃ j, l = .byte par.name none j) ∨ Given k d l) := by
  have far {c o n : Nat} (h : l ∈ by_ c o n) : False := by
    obtain ⟨_, rfl, -⟩ := mem_by.1 h
    rcases hm with ⟨_, _, h⟩ | ⟨_, h⟩
    · rw [sm_eq] at h; cases h
    · exact par_ne h.symm
  have fpo {r j fp op} {t : Thread k} (h : W.H.ev e = .own t r j (.acc ⟨fp, op⟩)) : l ∈ fp := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl
  cases use R (.inr hm) hi hl with
  | put D => exact (far (fpo D.ev)).elim
  | stage D => exact (far (fpo D.ev)).elim
  | cols D => exact (far (fpo D.ev)).elim
  | read h h' => exact .inr ⟨.read h, by simp [Exec.Writes, acc?, h, Op.writes], h'⟩
  | src h h' => exact .inr ⟨.unit_read h, by simp [Exec.Writes, acc?, h, Op.writes], .inr h'⟩
  | buf D ha he =>
    obtain ⟨p, h, h1⟩ := pairs_fst (show l ∈ _ by simpa only [Exec.In, Exec.fp, he] using hl)
    exact (far (mem_by.2 ⟨p, h, h1⟩)).elim
  | out D ha he hs => obtain ⟨v, h⟩ := out_of R D ha he hs; exact .inl ⟨_, v, _, _, h⟩

theorem Out.not_given (h : Out W t v q a s) (hl : W.H.In a l) : ¬((∃ j, l = .byte par.name none j) ∨ Given k d l) := by
  obtain ⟨g, -, h1⟩ := h.bytes hl
  rintro (⟨j, rfl⟩ | hg)
  · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte (out_at h1).2.2; cases h
  · exact out_given h1 (Nat.mod_lt _ (by decide)) hg

theorem held_host (R : W.Right) (hm : (∃ i o, l = .heap i o) ∨ ∃ j, l = .byte par.name none j) : Held W.H l W.Done := by
  refine held_plain (T := fun e => W.H.In e l ∧ ¬W.H.IsInit e) W.ha (fun hi _ hl => ⟨hl, hi⟩) (fun hi hl => ?_) (fun ⟨hl, hi⟩ => ?_) (fun ⟨hl, hi⟩ hw => ?_) ?_ ?_
  · rw [W.init_val hi hl]
    rcases hm with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · simp only [KLaunch.init, Loc.init]; split <;> rfl
    · rw [W.set.parInit]; rfl
  · rcases host_use R hm hi hl with ⟨_, _, _, _, h⟩ | h
    · obtain ⟨_, _, h⟩ := h.copy; exact .copy h
    · exact h.1
  · rcases host_use R hm hi hl with ⟨_, _, _, _, h⟩ | h
    · rw [h.wv]; exact h.num R
    · exact (h.2.1 hw).elim
  · rintro a b ⟨hl, hi⟩ ⟨hl', hi'⟩ hw - -
    rcases host_use R hm hi hl with ⟨_, _, _, _, h⟩ | h
    swap; · exact (h.2.1 hw).elim
    rcases host_use R hm hi' hl' with ⟨_, _, _, _, h'⟩ | h'
    · obtain ⟨rfl, rfl, hc⟩ := h.meet R h' hl hl'
      exact .inr (.inr (h.same R h' hc))
    · exact (h.not_given hl h'.2.2).elim
  · rintro e ⟨hl, hi⟩ hr
    refine .inl fun w hw hwl => ?_
    rcases host_use R hm hi hl with ⟨_, _, _, _, h⟩ | h
    · obtain ⟨_, _, h⟩ := h.copy; simp [Exec.Reads, acc?, h, Op.reads] at hr
    by_cases hwi : W.H.IsInit w
    · rw [W.init_val hwi hwl]
      rcases h.2.2 with ⟨_, rfl⟩ | h
      · exact ⟨_, W.set.parInit _⟩
      · exact h.2.1
    · rcases host_use R hm hwi hwl with ⟨_, _, _, _, h'⟩ | h'
      · exact (h'.not_given hwl h.2.2).elim
      · exact (h'.2.1 hw).elim

theorem _root_.Lachesis.GemmSgl.held_heap (R : W.Right) {i o : Nat} : Held W.H (.heap i o) W.Done := held_host R (.inl ⟨i, o, rfl⟩)
theorem _root_.Lachesis.GemmSgl.held_param (R : W.Right) {j : Nat} : Held W.H (.byte par.name none j) W.Done := held_host R (.inr ⟨j, rfl⟩)

end Lachesis.GemmSgl.Quarter
