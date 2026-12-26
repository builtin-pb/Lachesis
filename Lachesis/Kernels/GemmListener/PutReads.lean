import Kernels.GemmListener.PutTold
import Kernels.GemmListener.QuarterHeap
import Kernels.GemmListener.QuarterScales

/-! # What a load of a scale returns -/

namespace Lachesis.GemmListener.Put
open Front Exec Quarter

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i j : Nat} {x : Entry} {y : Ev Loc} {e a b w : E} {l : Loc} {c p v s n : Nat}

/-- A read of four bytes returns the number whose bytes its sources leave. -/
theorem read_four (W : World k d E) {r : Thread k × Nat} {j : Nat} {fp : Fp} {z : Val} (he : W.H.ev e = .own t r j (.acc ⟨fp, .read .weak .ret z⟩)) (h4 : fp.length = 4) (h8 : ∀ l ∈ fp, (W.H.space l).bits = 8) {n : Nat} (hn : n < 2 ^ 32)
    (hs : ∀ (b : Nat) l w, fp[b]? = some l → W.H.rf w l e → ∃ (m g : Nat), W.H.wv w = .num m ∧ (W.H.fp w)[g]? = some l ∧ bits m (8 * g) 8 = bits n (8 * b) 8) : z = .num n := by
  have hrd : W.H.Reads e := by simp [Exec.Reads, acc?, he, Op.reads]
  have hfp : W.H.fp e = fp := by simp [Exec.fp, he, Ev.fp]
  have hrv : W.H.rv e = z := by simp [Exec.rv, acc?, he, Op.mapR, Op.rv?]
  obtain ⟨m, hm⟩ := (W.ha.wf.rv_wf e hrd).number fun w l hw => by
    have hl := (W.ha.wf.rf_wf _ _ _ hw).2.2.2
    rw [Exec.In, hfp] at hl
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hl
    obtain ⟨m, g, h, -⟩ := hs b l w hb hw
    rw [h]; rfl
  have hR := (W.ha.wf.rv_wf e hrd).resolve_left (by rw [hm]; rintro ⟨h, -⟩; cases h)
  have hlt := W.ha.rv_num_lt hrd hm
  rw [hfp, width_sum h8, h4] at hlt
  rw [← hrv, hm]
  refine congrArg Val.num (num_eq_of_parts (k := 8) (len := 4) hlt hn fun b hb => ?_)
  have hl : fp[b]? = some fp[b] := List.getElem?_eq_getElem (by omega)
  have hin := List.getElem_mem (show b < fp.length by omega)
  obtain ⟨w, hw⟩ := W.ha.wf.rf_total e _ hrd (show W.H.In e fp[b] by rw [Exec.In, hfp]; exact hin)
  obtain ⟨m', g, h1, h2, h3⟩ := hs b _ w hl hw
  have := (hR.2 w _ hw).2 b g _ (by rw [hfp]; exact hl) h2 (by rw [h1, h8 _ hin]; rfl)
  rw [hm, h8 _ hin] at this
  exact (Option.some.inj this).trans h3

/-! ## The host's -/

theorem byte_init {k : KLaunch} {d : KDecoded} {a n : Nat} {l : Loc} (hl : k.allocLoc 1 a = some l) (hi : k.init d l = .num n) : byte k d a = n ∧ n < 256 := by
  refine ⟨by unfold byte; rw [hl, Option.map_some, hi], ?_⟩
  obtain ⟨_, A, hA, -, -, rfl⟩ := allocLoc_byte hl
  simp only [KLaunch.init, Loc.init, hA, Option.bind_some] at hi
  cases hv : A.init (a - A.base) with
  | none => rw [hv] at hi; cases hi
  | some v => rw [hv] at hi; cases hi; exact v.isLt

theorem byte_lt (k : KLaunch) (d : KDecoded) (a : Nat) : byte k d a < 256 := by
  cases hl : k.allocLoc 1 a with
  | none => simp [byte, hl]
  | some l =>
    cases hi : k.init d l with
    | num n => obtain ⟨h1, h2⟩ := byte_init hl hi; rwa [h1]
    | _ => simp [byte, hl, hi]

theorem gl_at {a n : Nat} (h : gl k a n ≠ []) : (gl k a n).length = n ∧ ∀ (j : Nat) l, (gl k a n)[j]? = some l → k.allocLoc 1 (a + j) = some l := by
  unfold gl at h ⊢
  cases hm : (List.range n).mapM fun j => k.allocLoc 1 (a + j) with
  | none => rw [hm] at h; exact (h rfl).elim
  | some ls =>
    obtain ⟨h1, h2⟩ := Front.mapM_getElem? hm
    rw [List.length_range] at h1
    refine ⟨h1, fun j l hl => ?_⟩
    have hj : j < n := h1 ▸ (List.getElem?_eq_some_iff.1 hl).1
    have := h2 j
    rw [List.getElem?_range hj, Option.bind_some] at this
    exact this.trans hl

theorem single_bits (k : KLaunch) (d : KDecoded) (a : Nat) : single k d a < 2 ^ 32 ∧ ∀ b < 4, bits (single k d a) (8 * b) 8 = byte k d (a + b) := by
  have h0 := byte_lt k d (a + 0); have h1 := byte_lt k d (a + 1); have h2 := byte_lt k d (a + 2); have h3 := byte_lt k d (a + 3)
  simp only [single, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  refine ⟨by omega, fun b hb => ?_⟩
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  all_goals unfold bits; omega

/-- **A scale of the host's**: a load returns the number that the host wrote. -/
theorem host_scale (R : W.Right) {r : Thread k × Nat} {a : Nat} {z : Val} (he : W.H.ev e = .own t r j (.acc ⟨gl k a 4, .read .weak .ret z⟩)) (hg : gl k a 4 ≠ [] ∧ ∀ l ∈ gl k a 4, Given k d l) : z = .num (single k d a) := by
  obtain ⟨h4, hat⟩ := gl_at hg.1
  obtain ⟨hlt, hbits⟩ := single_bits k d a
  refine read_four W he h4 (fun l hl => ?_) hlt fun b l w hl hw => ?_
  · obtain ⟨⟨_, _, rfl⟩, -⟩ := hg.2 l hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    rw [hsp]; rfl
  · have hb : b < 4 := h4 ▸ (List.getElem?_eq_some_iff.1 hl).1
    obtain ⟨hwr, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hw
    have hG := hg.2 l (List.mem_of_getElem? hl)
    have hi : W.H.IsInit w := by
      by_contra hi
      rcases host_use R (.inl hG.1) hi hwl with ⟨_, _, _, _, h⟩ | h
      · exact h.not_given hwl (.inr hG)
      · exact h.2.1 hwr
    obtain ⟨n, hn⟩ := hG.2.1
    obtain ⟨h1, h2⟩ := byte_init (hat _ _ hl) hn
    refine ⟨n, 0, (W.init_val hi hwl).trans hn, ?_, ?_⟩
    · obtain ⟨z, v, hz⟩ := hi
      have : l = z := by simpa [Exec.In, Exec.fp, hz] using hwl
      simp [Exec.fp, hz, this]
    · rw [hbits b hb, h1]; unfold bits; simpa using Nat.mod_eq_of_lt h2

/-- What the load of a scale leaves the thread. -/
theorem row_loaded (R : W.Right) {r : Rec} (o : W.Over t i x r) (hx : x.act = .row n) : (W.told t (i + 1)).row = single k d (Arr.tokenScale.addr k + 4 * n) := by
  obtain ⟨_, hd⟩ := o.did
  have h0 := o.ptr
  rw [hx] at hd
  generalize W.told t i = q at hd h0; generalize W.told t (i + 1) = q' at hd ⊢
  cases hd with
  | bad hs => cases hs
  | loose hp => exact (hp h0).elim
  | row hf _ hv => obtain ⟨e, he⟩ := o.all (j := 0) (n := 0) rfl; rw [hv _ (host_scale R he hf)]; exact Nat.mod_eq_of_lt (single_bits ..).1
theorem col_loaded (R : W.Right) {r : Rec} (o : W.Over t i x r) (hx : x.act = .colOne n) : (W.told t (i + 1)).scale = single k d (Arr.weightScale.addr k + 4 * n) ∧ (W.told t (i + 1)).col = fun _ => (W.told t (i + 1)).scale := by
  obtain ⟨_, hd⟩ := o.did
  have h0 := o.ptr
  rw [hx] at hd
  generalize W.told t i = q at hd h0; generalize W.told t (i + 1) = q' at hd ⊢
  cases hd with
  | bad hs => cases hs
  | loose hp => exact (hp h0).elim
  | colOne hf hq hv => obtain ⟨e, he⟩ := o.all (j := 0) (n := 0) rfl; exact ⟨by rw [hv _ (host_scale R he hf)]; exact Nat.mod_eq_of_lt (single_bits ..).1, by rw [hq]⟩

/-! ## A column's, through the block's staging words -/

/-- **What is loaded was staged in the same square.** -/
theorem staged_from (R : W.Right) (hf : field k 1304 1 = 1) (h : Scale W c p v 1 e) (hr : W.H.rf w (sm c p) e) : Scale W c p v 0 w := by
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hr
  obtain ⟨P, hP⟩ := h.source R hf
  have hPw : W.H.Writes P := by cases hP with | stage D => simp [Exec.Writes, acc?, D.ev, Op.writes]
  have hPi : ¬W.H.IsInit P := by cases hP with | stage D => exact not_init_own D.ev
  have hPl := hP.data.2.2.2.1
  have hPs : P ≠ e := by rintro rfl; have := h.data.2.1 hPw; omega
  have hc := hP.lt R hf h (.inr ⟨rfl, rfl, rfl⟩) (.inl rfl)
  by_cases hi : W.H.IsInit w
  · exact (W.ha.no_read_init hr hi hPw hPl hPi hPs hc).elim
  have hb : 33280 ≤ p ∧ p < 33792 := by cases h with | load D hs _ _ _ _ _ _ hb => unfold scaleAt at hb; omega
  obtain ⟨-, v', κ, h'⟩ := scale_of R hb hi hwl
  obtain rfl := (h'.data.2.1 hw).1
  rcases Nat.lt_trichotomy v v' with hlt | rfl | hlt
  · exact (W.ha.not_cause_rf hr (h.lt R hf h' (.inl hlt) (.inr rfl))).elim
  · exact h'
  · by_cases ne : w = P
    · subst ne
      cases h' with | stage D _ _ _ _ hp => cases hP with | stage D' _ _ _ _ hp' =>
        have h1 := D.ev.symm.trans D'.ev
        simp only [Event.own.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := h1
        cases D.tag.symm.trans D'.tag; have := hp.1.symm.trans hp'.1; omega
    · have hco := W.ha.co_of_cause hw hPw ⟨_, hwl, hPl⟩ ne (h'.lt R hf hP (.inl hlt) (.inl rfl))
      exact (W.ha.no_read_overwritten hr hPw hPl (Ne.symm ne) hPs hc hco).elim

/-- **A column's scale loaded is the one that its thread had at its staging.** -/
theorem staged (R : W.Right) (hf : field k 1304 1 = 1) {q m : Nat} {z : Val} (D : W.Do u i x 0 (.acc ⟨by_ u.1 (scaleAt s) 4, .read .weak .ret z⟩) e) (hs : s < 128) (hw : 4 ≤ wp u) (hv : v < W.sq (World.clu u)) (hq : q < 4) (hm : m < 8) (hp : On v (scL q + m) x)
    (hin : InCol k u.1 (W.ans (World.clu u)) v s) : ∃ (t : Thread k) (i' : Nat) (x' : Entry) (y : Ev Loc) (e' : E), t.1 = u.1 ∧ seat t = s ∧ 4 ≤ wp t ∧ W.Do t i' x' 0 y e' ∧ On v 1321 x' ∧ z = .num ((W.told t i').scale % 2 ^ 32) := by
  have by_at {o b : Nat} {l : Loc} (h : (by_ u.1 o 4)[b]? = some l) : b < 4 ∧ l = sm u.1 (o + b) := by
    unfold by_ at h
    rw [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨b', h1, rfl⟩ := h
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h1
    rw [List.getElem_range] at h3; subst h3; exact ⟨by simpa using h2, rfl⟩
  have at_by {o b : Nat} (hb : b < 4) : (by_ u.1 o 4)[b]? = some (sm u.1 (o + b)) := by unfold by_; rw [List.getElem?_map, List.getElem?_range hb]; rfl
  have use {b : Nat} (hb : b < 4) : Scale W u.1 (scaleAt s + b) v 1 e := .load D hs rfl hw hv hq hm hp (by omega)
  have hrd : W.H.Reads e := by simp [Exec.Reads, acc?, D.ev, Op.reads]
  obtain ⟨a, ha⟩ := W.ha.wf.rf_total e (sm u.1 (scaleAt s + 0)) hrd (use (b := 0) (by decide)).data.2.2.2.1
  have h := staged_from R hf (use (by decide)) ha
  -- the one event that stages all four bytes
  cases h with
  | @stage t i' x' own n _ D' hx' hc hw' hv' hp' hb =>
    have hct : t.1 = u.1 := Fin.ext hc
    have hclu : World.clu t = World.clu u := by unfold World.clu; rw [hct]
    obtain rfl : seat t = s := by unfold scaleAt at hb; omega
    have hown : own = true := by
      have T := tells (R.mem D').1
      unfold Tells at T; rw [hx'] at T
      obtain ⟨v', -, h1, h2⟩ := T
      obtain rfl : v = v' := by have := hp'.1; omega
      exact h2 (by change InCol k t.1 (W.ans (World.clu t)) v _; rw [hct, hclu]; exact hin)
    have hn : n = (W.told t i').scale % 2 ^ 32 := by
      obtain ⟨r, n', hr, h1⟩ := D'.rcd R fun _ => by_meet
      obtain ⟨_, hd⟩ := hr.did
      rw [hx'] at hd
      generalize W.told t i' = q at hd ⊢; generalize W.told t (i' + 1) = q' at hd
      cases hd with
      | bad hs => cases hs
      | loose _ ha => simp at ha
      | stage hn => rw [← hn hown]; rcases n' with _ | n' <;> simp at h1; exact h1.symm
    refine ⟨t, i', x', _, _, hct, rfl, hw', D', hp', ?_⟩
    rw [← hn]
    refine read_four W D.ev (by simp [by_]) (fun l hl => by obtain ⟨p, rfl, -⟩ := mem_by.1 hl; rw [(W.sp_sm _ _).1]; rfl) (by rw [hn]; exact Nat.mod_lt _ (by decide)) fun b l w hl hw => ?_
    obtain ⟨hb', rfl⟩ := by_at hl
    obtain rfl : w = a := (staged_from R hf (use hb') hw).inj R (.stage D' hx' hc hw' hv' hp' (by omega))
    exact ⟨n, b, by simp [Exec.wv, acc?, D'.ev, Op.mapR], by simp only [Exec.fp, D'.ev, Ev.fp, hct]; exact at_by hb', rfl⟩

end Lachesis.GemmListener.Put
