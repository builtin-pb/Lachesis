import Kernels.GemmListener.TmemHand
import Proofs.Kit.Loops

/-! # The grant of Tensor Memory comes before all that a pair does with it -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n c : Nat} {x x' : Entry} {y : Ev Loc} {e a b q : E}

/-- The allocation's entry. -/
def grantAt : Entry := op 818 (m0 0) .alloc

theorem alloc_at (R : W.Right) (D : W.Do t i x j y e) (hx : x.act = .alloc) : wp t = 0 ∧ x = grantAt := by
  obtain ⟨hw, hx⟩ := at_alloc (R.mem D).1 hx; exact ⟨hw, by rw [hx, hw]; rfl⟩

/-- A step of the grant to block `c` and its mate, by a lane of the pair's first block. -/
structure Grant (W : World k d E) (c : Nat) (a : E) : Prop where
  ev : ∃ t i j fp b u v, W.Do t i grantAt j (.acc ⟨fp, .rmw .weak (.alloc b 16) u v⟩) a ∧ t.1.val = fst k c ∧ wp t = 0 ∧ ln t = 0 ∧ j < 5

/-- **The other block's lane reads the address that the first put.** -/
theorem got (R : W.Right) {v : Val} (D : W.Do t i x 2 (.acc ⟨[.hand (fst k t.1)], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩) e) (hx : x.act = .alloc) (h0 : ln t = 0) (hr : rk k t.1 % 2 = 1) :
    ∃ u i' n w, W.Do u i' grantAt 5 (.acc ⟨[.hand (fst k t.1)], .write (.strong .relaxed .cluster) (n + 1)⟩) w ∧ u.1.val = fst k t.1 ∧ wp u = 0 ∧ ln u = 0 ∧ W.H.Hop w e := by
  have hin : W.H.In e (.hand (fst k t.1)) := by simp [Exec.In, Exec.fp, D.ev, Ev.fp]
  have hfp : W.H.fp e = [.hand (fst k t.1)] := by simp [Exec.fp, D.ev, Ev.fp]
  have hrd : W.H.Reads e := by simp [Exec.Reads, acc?, D.ev, Op.reads]
  have hbits : (W.H.space (.hand (fst k t.1))).bits = 8 := by rw [(W.place_space _).1]; rfl
  obtain ⟨n1, rfl, hans⟩ : ∃ n, v = .num n ∧ Cmp.on .ne 8 false n 0 = true := by
    have h := W.ha.waitsSatisfied e ⟨.thread, .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩ (by simp [acc?, D.ev, Op.mapR]) rfl
    cases v with
    | num n => exact ⟨n, rfl, by simpa [Op.answers, Cond.eval_cmp] using h⟩
    | _ => simp [Op.answers, Cond.cmp, Cond.eval] at h
  have hn0 : n1 % 256 ≠ 0 := by simp [Cmp.on, Cmp.test] at hans; omega
  have hrv : W.H.rv e = .num n1 := by simp [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?]
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e _ hrd hin
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hret := W.ha.wf.rv_wf e hrd
  rw [hrv, hfp] at hret
  have hpart (h1 : (W.H.fp w)[0]? = some (.hand (fst k t.1))) (h2 : W.H.wv w = .num 0) : False := by
    rcases hret with ⟨h, -⟩ | ⟨-, hpart⟩
    · cases h
    have := (hpart w _ hrf).2 0 0 0 rfl h1 (by rw [h2, hbits]; simp [Val.part, bits])
    rw [hbits] at this
    simp [Val.part, bits] at this
    exact hn0 this
  by_cases hi : W.H.IsInit w
  · refine (hpart ?_ (by rw [W.init_val hi hwl]; rfl)).elim
    obtain ⟨z, vz, hz⟩ := hi
    simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hwl
    simp [Exec.fp, hz, hwl]
  have hop : W.H.Hop w e := ⟨.of_lone hrf fun l hl => by simpa [Exec.In, hfp] using hl, (hand_at R hi hwl).moral (hand_at R (not_init_own D.ev) hin)⟩
  cases hand_at R hi hwl with
  | wait D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
  | get D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
  | clear D' => exact (hpart (by simp [Exec.fp, D'.ev, Ev.fp]) (by simp [Exec.wv, acc?, D'.ev])).elim
  | put D' hx' h0' hr' hc' =>
    obtain ⟨hw', rfl⟩ := alloc_at R D' hx'
    exact ⟨_, _, _, w, D', hc', hw', h0', hop⟩

/-- **A grant comes before all that its block's first lane does behind it.** -/
theorem Grant.own (R : W.Right) (hG : W.Grant c a) (D : W.Do t i x j (.acc b0) e) (hc : t.1.val = c) (hw : wp t = 0) (h0 : ln t = 0) (hx : grantAt.lt x) : W.H.BaseCause a e := by
  subst hc
  obtain ⟨g, ig, jg, fp, n, us, v, G, h1, h2, h3, h4⟩ := hG
  rcases Nat.mod_two_eq_zero_or_one (rk k t.1) with hr | hr
  · obtain rfl : g = t := thread_ext (h1.trans (fst_even W.set t.1.isLt hr)) (h2.trans hw.symm) (h3.trans h0.symm)
    exact .of_po_acc (do_po R G D (.inl hx)) G.ev D.ev
  · obtain ⟨i1, q, _, ⟨vq, rfl⟩, Q⟩ := D.earlier R (x' := grantAt) (j' := 2) (S := fun y => ∃ v, y = .acc ⟨[.hand (fst k t.1)], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩) (in_before (by unfold before; rw [ite_eq_left hw, hw]; exact .head _)) (fun h => by cases h) hx fun hp hf h => by
      change Did k d t.1 (wp t) (ln t) 818 (m0 0) .alloc _ _ _ _ at h
      cases h with
      | allocLane hl => exact (hl h0).elim
      | allocEven _ hc => omega
      | allocOdd => exact ⟨0, _, rfl, _, by unfold fst lead; rw [hr]⟩
      | bad => simp [StepOut.fails] at hf
      | loose hp' => exact (hp' hp).elim
    obtain ⟨g', i2, n', w, P, h1', h2', h3', hop⟩ := got R Q rfl h0 hr
    obtain rfl : g = g' := thread_ext (h1.trans h1'.symm) (h2.trans h2'.symm) (h3.trans h3'.symm)
    obtain rfl := R.same G P
    exact Joins.reach ⟨by simp [upd?, acc?, G.ev, Op.mapR], q, do_po R Q D (.inl hx), w, hop, _, _, _, _, _, _, G.ev, P.ev, h4⟩

/-- One event stands in each stage of an allocation's record behind the meeting. -/
theorem alloc_one (R : W.Right) {y' : Ev Loc} (D : W.Do t i grantAt j y a) (D' : W.Do t i' grantAt j y' b) (hj : 2 ≤ j) (hy : y.fp ≠ [.meet t.1 (wp t) full (m0 0)]) : a = b := by
  obtain rfl := R.same D D'
  obtain ⟨r, n, hr, hn⟩ := D.rcd R fun _ => hy
  obtain ⟨n1, n2, h1, h2, h3⟩ := W.number hr.rec_ D.ev D'.ev
  obtain ⟨_, _, _, hp, hd⟩ := hr.said
  change Did k d t.1 (wp t) (ln t) 818 (m0 0) .alloc _ _ _ _ at hd
  have one {n : Nat} {y : Ev Loc} (h : (r.own[j]?).bind (·[n]?) = some y) : n = 0 := by
    clear hn h1 h2 h3
    rcases n with _ | n
    · rfl
    exfalso
    cases hd with
    | allocLane => rcases j with _ | _ | _ | j <;> simp [met, allocLast] at h hj
    | allocEven => rename_i blk _ _ _ _; cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [met, handWait, handPut, ptrPut, allocAgain, allocLast] at h hj
    | allocOdd => rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [met, handWait, handPut, ptrPut, allocAgain, allocLast] at h hj
    | bad => rcases j with _ | _ | j <;> simp at h hj
    | loose hp' => exact hp' hp
  exact h3 ((one h1).trans (one h2).symm)

/-- The grant of a pair has been made. -/
structure Made (W : World k d E) (c : Nat) : Prop where
  ex : ∃ g i b v u a a', g.1.val = fst k c ∧ wp g = 0 ∧ ln g = 0 ∧ W.Do g i grantAt 2 (.acc ⟨[pool k c], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩) a ∧
    W.Do g i grantAt 3 (.acc ⟨cells (fst k c) ++ cells (oth k (fst k c)), .rmw .weak (.alloc b 16) none u⟩) a'

theorem made_put (R : W.Right) (hc : c < k.nctas) {b0 : Access Loc Empty .thread} (D : W.Do t i grantAt j (.acc b0) e) (hf : b0.fp ≠ [.meet t.1 (wp t) full (m0 0)]) (hj : 3 < j) (h1 : t.1.val = fst k c) (hw : wp t = 0) (h0 : ln t = 0) : W.Made c := by
  obtain ⟨r, n, hr, hn⟩ := D.rcd R fun _ => hf
  obtain ⟨_, _, _, hp, hd⟩ := hr.said
  change Did k d t.1 (wp t) (ln t) 818 (m0 0) .alloc _ _ _ _ at hd
  have he : rk k t.1 % 2 = 0 := by rw [h1]; exact even_fst W.set hc
  have ho : bl k t.1 (rk k t.1 + 1) = oth k (fst k c) := by rw [← h1]; exact (oth_even W.set t.1.isLt he).symm
  cases hd with
  | allocLane hl => exact (hl h0).elim
  | allocOdd _ h => omega
  | bad => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hn
  | loose hp' => exact (hp' hp).elim
  | allocEven =>
    obtain ⟨a0, A0⟩ := D.there hr (j' := 2) (p := 0) rfl (by omega)
    obtain ⟨a1, A1⟩ := D.there hr (j' := 3) (p := 0) rfl (by omega)
    rw [ho, h1] at A1; rw [pool_fst, fst_even W.set t.1.isLt he, h1] at A0
    exact ⟨t, i, _, _, _, a0, a1, h1, hw, h0, A0, A1⟩

/-- It is made when a block's first lane is past its allocation. -/
theorem made (R : W.Right) (D : W.Do t i x j y e) (hw : wp t = 0) (h0 : ln t = 0) (hx : grantAt.lt x) : W.Made t.1 := by
  have mem : grantAt ∈ W.prog t := in_before (by unfold before; rw [ite_eq_left hw, hw]; exact .head _)
  rcases Nat.mod_two_eq_zero_or_one (rk k t.1) with hr | hr
  · obtain ⟨i1, q, _, ⟨n, rfl⟩, Q⟩ := D.earlier R (x' := grantAt) (j' := 5) (S := fun y => ∃ n, y = .acc ⟨[.hand t.1], .write (.strong .relaxed .cluster) n⟩) mem (fun h => by cases h) hx fun hp hf h => by
      change Did k d t.1 (wp t) (ln t) 818 (m0 0) .alloc _ _ _ _ at h
      cases h with
      | allocLane hl => exact (hl h0).elim
      | allocEven => exact ⟨0, _, rfl, _, rfl⟩
      | allocOdd _ h => omega
      | bad => simp [StepOut.fails] at hf
      | loose hp' => exact (hp' hp).elim
    exact made_put R t.1.isLt Q (fun h => by cases h) (by decide) (fst_even W.set t.1.isLt hr).symm hw h0
  · obtain ⟨i1, q, _, ⟨vq, rfl⟩, Q⟩ := D.earlier R (x' := grantAt) (j' := 2) (S := fun y => ∃ v, y = .acc ⟨[.hand (fst k t.1)], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩) mem (fun h => by cases h) hx fun hp hf h => by
      change Did k d t.1 (wp t) (ln t) 818 (m0 0) .alloc _ _ _ _ at h
      cases h with
      | allocLane hl => exact (hl h0).elim
      | allocEven _ hc => omega
      | allocOdd => exact ⟨0, _, rfl, _, by unfold fst lead; rw [hr]⟩
      | bad => simp [StepOut.fails] at hf
      | loose hp' => exact (hp' hp).elim
    obtain ⟨g', i2, n', w, P, h1', h2', h3', -⟩ := got R Q rfl h0 hr
    exact made_put R t.1.isLt P (fun h => by cases h) (by decide) h1' h2' h3'

/-- And when any lane of the first block's warp that multiplies is past its meeting. -/
theorem made_mult (R : W.Right) (D : W.Do t i x j y e) (hw : wp t = 0) (hx : (op 819 (m0 0 + 1) .wbar).lt x) : W.Made t.1 := by
  obtain ⟨g, h1, h2, h3⟩ := W.set.thread (w := 0) (l := 0) t.1.isLt (by decide) (by decide)
  obtain ⟨_, _, _, -, h⟩ := met_ R D hw hx
  obtain ⟨n, m, a, b, A, -, -⟩ := h g (Fin.ext h1) h2
  rw [← h1]; exact made R A h2 h3 (lt_line rfl rfl (by decide))
end World
end Lachesis.GemmListener
