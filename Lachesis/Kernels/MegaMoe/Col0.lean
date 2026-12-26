import Proofs.Kit.Cut
import Kernels.MegaMoe.Ring.Induction
import Kernels.MegaMoe.OthersB
import Kernels.MegaMoe.GTap
import Kernels.MegaMoe.Hpsp

/-! # The allocation gives column 0

All 512 columns are asked for, so the even block's allocation has room at unit 0 alone, and the odd one's hears of it by the pair's byte. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t : Thread k} {i j c : Nat}

theorem cmp_ne (x : Nat) : (Cond.cmp .ne 8 false 0 false).eval (.num x) = some (decide (x % 256 ≠ 0)) := by
  have h : (Cond.cmp .ne 8 false 0 false).eval (.num x) = some ((AluOp.apply (.setp .ne 8 false) [x, 0] != 0) != false) := rfl
  rw [h, op_ne]
  by_cases hx : x % 256 = 0
  · simp [hx]
  · simp [hx]
theorem fits_zero {T : TmemState} {Ts : List TmemState} {b : Nat} (h : (Val.tmem (T :: Ts)).fits b 16 = true) : b = 0 := by
  simp only [Val.fits, List.all_cons, TmemState.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have : allocUnits = 16 := by decide
  omega
/-- An update of allocators leaves as many. -/
theorem Upd.tmem_length {u : Upd} {ts : List TmemState} {v : Val} (h : u.eval (.tmem ts) = some v) : ∃ ts', v = .tmem ts' ∧ ts'.length = ts.length := by
  cases u <;> simp only [Upd.eval, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq, and_false] at h
  case alloc => exact ⟨_, h.2.symm, List.length_map ..⟩
  case dealloc => exact ⟨_, h.2.symm, List.length_modify ..⟩
  case relinquish => exact ⟨_, h.symm, List.length_modify ..⟩
  all_goals (exfalso; revert h; simp [Upd.mbStep])

namespace World
/-- Who writes the byte of a pair's hand-over: the allocation. -/
theorem hand_write (W : World k d C) {e : W.E} {c : Nat} (hl : W.H.In e (.hand c)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ W.pc t i = 146 := by
  have other : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.pc t i ≠ 146 → grants (line (W.st t i).pc).2 = false := fun {t i} hi hpc => by
    have := List.all_eq_true.1 alloc_lines.1 _ (List.mem_range.2 ((W.way t).pc_lt hi))
    cases h : (line (W.st t i).pc).2 <;> first | rfl | (exfalso; rw [h, Nat.beq_eq] at this; exact hpc this)
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j x =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    cases x with
    | acc b =>
      refine ⟨t, i, j, b, rfl, ?_⟩
      by_contra hpc
      have hin : Loc.hand c ∈ b.fp := by simp only [Exec.In, Exec.fp, hev] at hl; exact hl
      obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 hx
      rcases (Hd.footB W.set rfl (other (List.getElem?_eq_some_iff.1 hr).1 hpc) (valid_of_ev hev (by simp) hr)).2 st (List.mem_of_getElem? h5) b (List.mem_of_getElem? h6) with h | h
      · rw [h] at hin; cases List.mem_singleton.1 hin
      · exact h _ hin c rfl
    | _ => simp [Exec.Writes, Exec.acc?, hev] at hw
  | unit i0 b =>
    exfalso
    obtain ⟨t, i, u, j, rc, b0, x, hr, h3, h4, h5, h6, h7, h8, h9, -⟩ := unit_pos hev
    obtain ⟨un, h10, h11⟩ := Option.bind_eq_some_iff.1 h3
    have N := W.nx hr
    have hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h10; simp at h10
    have hin : Loc.hand c ∈ b0.fp := by simp only [Exec.In, Exec.fp, hev] at hl; rw [← h6]; exact hl
    by_cases hpc : W.pc t i = 146
    · obtain ⟨g1, g2⟩ := at146 hr hpc
      obtain ⟨_, _, _, _, _, h, -⟩ := alloc_rest W.set N hv g1 g2
      rw [meet_unit h] at h10; simp at h10
    · exact (Hd.footB W.set rfl (other (List.getElem?_eq_some_iff.1 hr).1 hpc) hv).1 un (List.mem_of_getElem? h10) b0 (List.mem_of_getElem? h11) _ hin c rfl

theorem hand_bits (W : World k d C) (c : Nat) : (W.H.space (.hand c)).bits = 8 := by
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  rw [hsp]; rfl

/-- **Who writes the byte of the hand-over**: the pair's second block puts 0 there, the first the place and one. -/
theorem hand_giver {e : W.E} {c : Nat} (hl : W.H.In e (.hand c)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) :
    ∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i = 146 ∧ ln t = 0 ∧ c = ld t.1 ∧ (rk t = 1 ∧ W.H.ev e = .own t (t, i) 4 (.acc (giveA c 0)) ∨ rk t = 0 ∧ ∃ b, W.H.ev e = .own t (t, i) 5 (.acc (giveA c (b + 1)))) := by
  obtain ⟨t, i, j, b, he, hpc⟩ := hand_write W hl hi hw
  have hin : Loc.hand c ∈ b.fp := by simp only [Exec.In, Exec.fp, he] at hl; exact hl
  have hbw : b.op.writes = true := by obtain ⟨fp, op⟩ := b; simp only [Exec.Writes, Exec.acc?, he] at hw; cases op <;> simp [Op.writes, Op.mapR] at hw ⊢
  obtain ⟨rest, j', h1, rfl, h2, -⟩ := alloc_ev he hpc fun _ _ _ _ h => by rw [h] at hin; cases List.mem_singleton.1 hin
  have hlt : i < (W.runs t).length := by obtain ⟨_, _, _, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  refine ⟨t, i, hlt, past_of he, hpc, ?_⟩
  cases h1 with
  | lane v hn =>
    exfalso
    match j', h2 with
    | 0, h2 => simp at h2; subst h2; cases hbw
    | q + 1, h2 => simp at h2
  | odd v0 v1 v2 fp h0 hr hfp =>
    rcases odd_at h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hbw
    · exact absurd hin (hfp c 0).1
    · obtain rfl : c = ld t.1 := by simpa using hin
      exact ⟨h0, rfl, .inl ⟨hr, he⟩⟩
    · simp at hin
    · simp at hin
  | even b' v0 v2 v3 v4 v5 fp cs m h0 hr hfp hcs hb hm =>
    rcases even_at hm h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨-, rfl | ⟨-, rfl, -⟩⟩
    · simp at hin
    · exact absurd hin (hcs c 0).1
    · cases hbw
    · obtain rfl : c = ld t.1 := by simpa using hin
      exact ⟨h0, rfl, .inr ⟨hr, b', he⟩⟩
    · exact absurd hin (hfp c 0).1
    · cases hbw
    · simp at hin
    · simp at hin


/-- What the word of a pair's allocators is read as. -/
theorem word_read {g x : W.E} {ts : List TmemState} (hrd : W.H.Reads g) (hfp : W.H.fp g = [.alloc c 2]) (hrf : W.H.rf x (.alloc c 2) g) (h : W.H.wv x = .tmem ts) : W.H.rv g = .tmem ts := by
  rw [← h]
  exact W.ha.rv_obj hrd (fun l hl => by unfold Exec.In at hl; rw [hfp] at hl; rw [List.mem_singleton.1 hl]; exact hrf) ((W.ha.wf.rv_wf g hrd).obj_of hrf (by rw [h]; rfl))

/-- Every value of the word is that of two allocators. -/
theorem word_two (W : World k d C) {w : W.E} : W.H.Writes w → W.H.In w (.alloc c 2) → ∃ ts, W.H.wv w = .tmem ts ∧ ts.length = 2 := by
  have init : ∀ {w : W.E}, W.H.IsInit w → W.H.In w (.alloc c 2) → ∃ ts, W.H.wv w = .tmem ts ∧ ts.length = 2 := fun {w} ⟨l', z, hz⟩ hl => by
    obtain rfl : l' = .alloc c 2 := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl
    exact ⟨List.replicate 2 TmemState.init, by simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]; rfl, rfl⟩
  refine Ring.before_induction (G := W.H) W.ha W.he.finite_noninitial (P := fun w => W.H.Writes w → W.H.In w (.alloc c 2) → ∃ ts, W.H.wv w = .tmem ts ∧ ts.length = 2) (fun w ih hw hl => ?_) w
  by_cases hi : W.H.IsInit w
  · exact init hi hl
  obtain ⟨u, bk, v, t, r, j, hev⟩ : ∃ u bk v, ∃ (t : Thread k) (r : Thread k × Nat) (j : Nat), W.H.ev w = .own t r j (.acc ⟨[.alloc c 2], .rmw .weak u bk v⟩) := by
    obtain ⟨t, i, j, b, h1, -, -, -, -, -, ⟨-, -, _, _, rfl⟩ | ⟨-, _, rfl⟩⟩ := alloc_giver hl hi hw <;> exact ⟨_, _, _, _, _, _, h1⟩
  have hrd : W.H.Reads w := by simp [Exec.Reads, Exec.acc?, hev, Op.reads, Op.mapR]
  obtain ⟨x, hrf⟩ := W.ha.wf.rf_total w _ hrd hl
  obtain ⟨hwx, -, hlx, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨ts, h1, h2⟩ : ∃ ts, W.H.wv x = .tmem ts ∧ ts.length = 2 := by
    by_cases hix : W.H.IsInit x
    · exact init hix hlx
    · exact ih x (.single (.inr (.inr ⟨_, hrf⟩))) hix hwx hlx
  obtain rfl : v = .tmem ts := by simpa [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR] using word_read hrd (by simp [Exec.fp, hev, Ev.fp]) hrf h1
  rw [show W.H.wv w = (u.eval (.tmem ts)).getD (.tmem ts) by simp only [Exec.wv, hev, Exec.acc?, Op.rmw_mapR]]
  cases h3 : u.eval (.tmem ts) with
  | none => exact ⟨ts, rfl, h2⟩
  | some v' =>
    obtain ⟨ts', rfl, h4⟩ := Upd.tmem_length h3
    exact ⟨ts', rfl, h4.trans h2⟩

/-- **Room is at unit 0 alone.** -/
theorem room_zero {g : W.E} {r : Thread k × Nat} {b : Nat} {v : Val} (hg : W.H.ev g = .own t r j (.acc (grantA c b v))) (hb : (Cond.room 16).eval v = some true → v.fits b 16) : b = 0 := by
  have hrd : W.H.Reads g := by simp [Exec.Reads, Exec.acc?, hg, Op.reads, Op.mapR]
  have hfp : W.H.fp g = [.alloc c 2] := by simp [Exec.fp, hg, Ev.fp]
  obtain ⟨x, hrf⟩ := W.ha.wf.rf_total g (.alloc c 2) hrd (by unfold Exec.In; rw [hfp]; exact List.mem_singleton_self _)
  obtain ⟨hwx, -, hlx, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨ts, h1, h2⟩ := word_two W hwx hlx
  obtain rfl : v = .tmem ts := by simpa [Exec.rv, Exec.acc?, hg, Op.rv?, Op.mapR] using word_read hrd hfp hrf h1
  have hf := hb (by simpa [Op.answers] using W.ha.blocks_answers hg rfl)
  match ts, h2 with
  | T :: Ts, _ => exact fits_zero hf

/-- **The allocation gives column 0**: what it writes in shared memory is 0. -/
theorem col_zero {e : W.E} {b : Access Loc Empty .thread} (hev : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 146) (hw : b.op.writes = true) {o : Nat} (hl : sm c o ∈ b.fp) : ∃ s, b.op = .write s 0 := by
  have far : ∀ {l : Loc}, sm c o ∈ [l] → (∀ c o, l ≠ sm c o) → False := fun h h' => h' _ _ (List.mem_singleton.1 h).symm
  obtain ⟨rest, j', h1, rfl, h2, before⟩ := alloc_ev hev hpc fun c' w μ m h => far (h ▸ hl) fun _ _ h => by rw [sm_def] at h; cases h
  cases h1 with
  | lane v hn =>
    exfalso
    match j', h2 with
    | 0, h2 => simp at h2; subst h2; cases hw
    | q + 1, h2 => simp at h2
  | odd v0 v1 v2 fp h0 hr hfp =>
    rcases odd_at h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hw
    · -- the byte that it waited for is 1
      obtain ⟨r, hrv⟩ := before (q := 0) Nat.zero_lt_one rfl
      have hc : (Cond.cmp .ne 8 false 0 false).eval v0 = some true := by simpa [Op.answers] using W.ha.blocks_answers hrv rfl
      obtain ⟨x, rfl⟩ : ∃ x, v0 = .num x := by cases v0 <;> first | exact ⟨_, rfl⟩ | (exfalso; revert hc; simp [Cond.cmp, Cond.eval])
      rw [cmp_ne, Option.some.injEq, decide_eq_true_eq] at hc
      have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
      have hfp : W.H.fp r = [.hand (ld t.1)] := by simp only [Exec.fp, hrv, Ev.fp]
      have hrr : W.H.rv r = .num x := by simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
      obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r (.hand (ld t.1)) hrd (by unfold Exec.In; rw [hfp]; exact List.mem_singleton_self _)
      obtain ⟨hww, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
      have is : ∀ y, W.H.fp w = [.hand (ld t.1)] → W.H.wv w = .num y → x % 256 = y % 256 := fun y h7 h8 => by
        rcases W.ha.wf.rv_wf r hrd with ⟨ho, -⟩ | ⟨-, hp⟩
        · rw [hrr] at ho; cases ho
        · have := (hp w _ hrf).2 0 0 (y % 256) (by rw [hfp]; rfl) (by rw [h7]; rfl) (by rw [hand_bits, h8]; simp [Val.part, bits])
          rw [hrr, hand_bits, Val.part, Option.some.injEq] at this
          simpa [bits] using this
      by_cases hiw : W.H.IsInit w
      · obtain ⟨l', z, hz⟩ := hiw
        obtain rfl : l' = .hand (ld t.1) := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hwl
        exact absurd (is 0 (by simp [Exec.fp, hz]) (by simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]; rfl)) hc
      have give : ∀ {t' : Thread k} {r j y}, W.H.ev w = .own t' r j (.acc (giveA (ld t.1) y)) → x % 256 = y % 256 := fun h => is _ (by simp [Exec.fp, h, Ev.fp]) (by simp [Exec.wv, h, Exec.acc?, Op.mapR])
      obtain ⟨t', i', -, -, hpc', -, -, ⟨-, h⟩ | ⟨-, b, h⟩⟩ := hand_giver hwl hiw hww
      · exact absurd (give h) hc
      · -- the grant of the pair's first block stands before its byte
        obtain ⟨rest', j1, h3, hj1, h4, before'⟩ := alloc_ev h hpc' fun _ _ _ _ h => by cases h
        obtain rfl : j1 = 3 := by omega
        cases h3 with
        | lane v hn => simp at h4
        | odd => rcases odd_at h4 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
        | even b' v0 v2 v3 v4 v5 fp cs m _ _ _ _ hb hm =>
          obtain ⟨g, hg⟩ := before' (q := 0) (by decide) rfl
          obtain rfl := room_zero hg hb
          have h5 : b = 0 := by rcases even_at hm h4 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | cases h; done | (simp at h; omega) | omega
          subst h5
          refine ⟨.weak, ?_⟩
          simp only [Val.loaded]
          rw [show (2 : Nat) ^ (8 * 1) = 256 from rfl, give h]
    · exact (far hl fun _ _ h => by rw [sm_def] at h; cases h).elim
    · exact (far hl fun _ _ h => by rw [sm_def] at h; cases h).elim
    · cases hw
  | even b' v0 v2 v3 v4 v5 fp cs m h0 hr hfp hcs hb hm =>
    rcases even_at hm h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨-, rfl | ⟨-, rfl, -⟩⟩
    · exact (far hl fun _ _ h => by rw [sm_def] at h; cases h).elim
    · exact absurd hl (hcs c o).2.2
    · cases hw
    · exact (far hl fun _ _ h => by rw [sm_def] at h; cases h).elim
    · obtain ⟨g, hg⟩ := before (q := 0) (by decide) rfl
      obtain rfl := room_zero hg hb
      exact ⟨_, rfl⟩
    · cases hw
    · exact (far hl fun _ _ h => by rw [sm_def] at h; cases h).elim
    · cases hw
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.col_zero
