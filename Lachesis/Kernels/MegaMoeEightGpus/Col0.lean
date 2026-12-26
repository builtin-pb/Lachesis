import Kernels.MegaMoeEightGpus.CellsB
import Kernels.MegaMoeEightGpus.Ring.Induction
import Proofs.Kit.Cut

/-! # The allocation gives column 0

All 512 columns are asked for, so the pair's allocation has room at unit 0 alone, and the second block hears of it by the pair's byte. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i j c : Nat} {e : W.E}

theorem cmp_ne (x : Nat) : (Cond.cmp .ne 8 false 0 false).eval (.num x) = some (decide (x % 256 ≠ 0)) := by
  have h : (Cond.cmp .ne 8 false 0 false).eval (.num x) = some ((AluOp.apply (.setp .ne 8 false) [x, 0] != 0) != false) := rfl
  rw [h, op_ne]
  by_cases hx : x % 256 = 0
  · simp [hx]
  · simp [hx]
theorem fits_zero {T : TmemState} {b : Nat} (h : T.fits b 16 = true) : b = 0 := by
  unfold TmemState.fits at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have : allocUnits = 16 := by decide
  omega

theorem init_alloc (K : Job) {c : Nat} : K.prog.init (K.own (.alloc c 2)) = .tmem [.init, .init] := by
  show ((some K.κ.val).bind (K.S.launches[·]?)).elim _ _ = _
  rw [show (some K.κ.val).bind (K.S.launches[·]?) = some K.g from List.getElem?_eq_getElem K.κ.isLt]; rfl
theorem init_hand (K : Job) {c : Nat} : K.prog.init (K.own (.hand c)) = .num 0 := by
  show ((some K.κ.val).bind (K.S.launches[·]?)).elim _ _ = _
  rw [show (some K.κ.val).bind (K.S.launches[·]?) = some K.g from List.getElem?_eq_getElem K.κ.isLt]; rfl

namespace World
theorem alloc_alone {l' : Loc} (h : W.H.In e (k.own (.alloc c 2))) (h' : W.H.In e l') : l' = k.own (.alloc c 2) := by
  have one : ∀ {op : Op Empty .thread} {u : k.Th} {r j}, W.H.ev e = .own u r j (.acc ⟨[k.own (.alloc c 2)], op⟩) → l' = k.own (.alloc c 2) := fun he => by
    unfold Exec.In at h'
    rw [fp_own_lone he (by rintro _ hl; rw [List.mem_singleton.1 hl]; infer_instance)] at h'
    exact List.mem_singleton.1 h'
  by_cases hi : W.H.IsInit e
  · obtain ⟨l, v, he⟩ := hi
    simp only [Exec.In, Exec.fp, he, List.mem_singleton] at h h'
    rw [h', h]
  · obtain ⟨t, i, j, -, ⟨-, -, -, -, b, v, he, -⟩ | ⟨-, ⟨-, -, v, he⟩ | ⟨v, he⟩⟩⟩ := alloc_use h hi <;> exact one he

/-- **A pair's allocator always has its two states.** -/
theorem two_states : ∀ e : W.E, ¬W.H.IsInit e → W.H.In e (k.own (.alloc c 2)) → ∃ ts, W.H.rv e = .tmem ts ∧ ts.length = 2 := by
  refine before_induction (G := W.H) W.ha W.he.finite_noninitial fun e ih hi hl => ?_
  have hr : W.H.Reads e := by
    obtain ⟨t, i, j, -, ⟨-, -, -, -, b, v, he, -⟩ | ⟨-, ⟨-, -, v, he⟩ | ⟨v, he⟩⟩⟩ := alloc_use hl hi <;> simp [Exec.Reads, Exec.acc?, he, Op.reads, Op.mapR]
  obtain ⟨w, hw⟩ := W.ha.wf.rf_total e _ hr hl
  obtain ⟨hww, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hw
  have key : ∃ ts, W.H.wv w = .tmem ts ∧ ts.length = 2 := by
    by_cases hiw : W.H.IsInit w
    · obtain ⟨l, v, hz⟩ := hiw
      obtain rfl : l = k.own (.alloc c 2) := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hwl
      exact ⟨[.init, .init], by simp only [Exec.wv, hz, W.he.initial_value hz]; exact init_alloc k, rfl⟩
    · obtain ⟨ts, h1, h2⟩ := ih w (.single (.inr (.inr ⟨_, hw⟩))) hiw hiw hwl
      obtain ⟨t, i, j, -, ⟨-, -, -, -, b, v, he, -⟩ | ⟨-, ⟨-, -, v, he⟩ | ⟨v, he⟩⟩⟩ := alloc_use hwl hiw
      · have h3 : W.H.wv w = ((Upd.alloc b 16).eval (.tmem ts)).getD (.tmem ts) := by
          rw [← h1]; simp [Exec.wv, Exec.rv, Exec.acc?, he, Op.mapR, Op.rv?]
        rw [h3]; simp only [Upd.eval]
        split
        · exact ⟨_, rfl, by rw [List.length_map, h2]⟩
        · exact ⟨_, rfl, h2⟩
      · have h3 : W.H.wv w = ((Upd.dealloc (rk t) 0 16).eval (.tmem ts)).getD (.tmem ts) := by
          rw [← h1]; simp [Exec.wv, Exec.rv, Exec.acc?, he, Op.mapR, Op.rv?]
        rw [h3]; simp only [Upd.eval]
        split
        · exact ⟨_, rfl, by rw [List.length_modify, h2]⟩
        · exact ⟨_, rfl, h2⟩
      · simp [Exec.Writes, Exec.acc?, he, Op.writes, Op.mapR] at hww
  obtain ⟨ts, h1, h2⟩ := key
  exact ⟨ts, by rw [W.ha.rv_one (fun e l' h h' => alloc_alone h h') hw (by rw [h1]; rfl), h1], h2⟩

/-- **The grant takes the columns from 0.** -/
theorem room_first {u : k.Th} {r : k.Th × Nat} {b : Nat} {v : Val} (he : W.H.ev e = .own u r j (.acc (grantA k c b v))) : b = 0 := by
  have hl : W.H.In e (k.own (.alloc c 2)) := (in_own he).2 (.head _)
  obtain ⟨t, i, j', -, ⟨-, -, -, -, b', v', he', hg⟩ | ⟨-, ⟨-, -, v', he'⟩ | ⟨v', he'⟩⟩⟩ := alloc_use hl (not_init_own he) <;> cases he.symm.trans he'
  have h1 := W.ha.blocks_answers he rfl
  have h2 : (Cond.room 16).eval v = some true := by simpa [Op.answers] using h1
  obtain ⟨ts, h3, h4⟩ := two_states e (not_init_own he) hl
  have h5 : W.H.rv e = v := by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
  have h6 := hg h2
  rw [← h5, h3] at h6
  match ts, h4 with
  | T :: _, _ =>
    simp only [Val.fits, List.all_cons, Bool.and_eq_true] at h6
    exact fits_zero h6.1

theorem hand_bits (W : World k C) (c : Nat) : (W.H.space (k.own (.hand c))).bits = 8 := by
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  rw [hsp]
  show (((some k.κ.val).bind (k.S.launches[·]?)).elim Space.global _).bits = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl

/-- **What an event of the allocation's line stands behind**: the second block's, its wait at the byte; the first's, its grant, whose place it writes. -/
theorem alloc_prev {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 146) (hb : ∀ c w m n, b.fp ≠ [k.own (.meet c w m n)]) :
    (∃ v g, W.H.ev g = .own t (t, i) 2 (.acc (handA k (ld t.1) .ne v)) ∧ ((∃ v, b = handA k (ld t.1) .ne v) ∨ b = colA k t.1 (v.loaded 1 0 - 1) ∨ b = giveA k (ld t.1) 0)) ∨
      ∃ a v g, W.H.ev g = .own t (t, i) 2 (.acc (grantA k (ld t.1) a v)) ∧ ((∀ l ∈ b.fp, ∀ c o, l ≠ sm k c o) ∧ (∀ x, b ≠ giveA k (ld t.1) x) ∨ b = giveA k (ld t.1) (a + 1) ∨ b = colA k t.1 a) := by
  obtain ⟨i', m, rc, h1, hr, hm⟩ := own_pos he
  cases h1
  obtain ⟨hl, ha, hn⟩ := at146 hr hpc
  obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set (W.nx hr) (valid_of_ev he (by simp) hr) hl ha hn
  rw [env_meet] at h2
  rcases meet_stages h1 hm with h3 | ⟨h3, h4⟩
  · rw [env_meet] at h3; exact absurd h3 (hb _ _ _ _)
  obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
  have h6 := List.mem_of_getElem? h6
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h3
  rw [Nat.add_sub_cancel] at h5
  have first : ∀ {y}, rest[0]? = some [.acc y] → ∃ g, W.H.ev g = .own t (t, i) 2 (.acc y) := fun {y} h7 => by
    have h8 : rc.own[2]? = some [.acc y] := by
      rcases meet_two h1 with ⟨l2, -, h8⟩ | h8
      · rw [h8, List.getElem?_append_right (by simp [syncEvs])]
        simp only [syncEvs, List.length_cons, List.length_nil]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h7).1]; exact h7
      · exfalso
        rw [h8] at hm; simp at hm
    rcases j with _ | j
    · rw [h7] at h5; cases h5
      rw [List.mem_singleton] at h6; cases h6
      exact ⟨e, he⟩
    · exact W.back he (.inr ⟨rfl, by omega⟩) ((own_of hr).2 (by rw [h8]; rfl) : ownAt W.X.all t i 2 0 = some _)
  have meetf : ∀ {o}, b = ⟨[k.own (.meet t.1 (wp t) full (W.st t i).meets)], o⟩ → False := fun h => hb _ _ _ _ (by rw [h])
  have h8 := List.mem_of_getElem? h5
  cases h2 with
  | lane v => rw [List.mem_singleton.1 h8, List.mem_singleton] at h6; cases h6; exact (meetf rfl).elim
  | odd v0 v1 v2 h0 h9 =>
    obtain ⟨g, hg⟩ := first rfl
    refine .inl ⟨v0, g, hg, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h8
    rcases h8 with rfl | rfl | rfl | rfl | rfl <;> (rw [List.mem_singleton] at h6; cases h6)
    exacts [.inl ⟨_, rfl⟩, .inr (.inl rfl), .inr (.inr rfl), (meetf rfl).elim, (meetf rfl).elim]
  | even a v0 v2 v3 v4 v5 cs m h0 h9 hg hc hc2 hm2 =>
    obtain ⟨g, hg⟩ := first rfl
    refine .inr ⟨a, v0, g, hg, ?_⟩
    have away : ∀ {p : Front.Loc} {o : Op Empty .thread}, (∀ v c b, p ≠ .byte v c b) → (∀ x, o ≠ .write (.strong .relaxed .cluster) x) → (∀ l ∈ (⟨[k.own p], o⟩ : Access Loc Empty .thread).fp, ∀ c o, l ≠ sm k c o) ∧ ∀ x, (⟨[k.own p], o⟩ : Access Loc Empty .thread) ≠ giveA k (ld t.1) x := fun h h' => ⟨fun l hl c o e => by
      rw [List.mem_singleton.1 hl, sm_def] at e; exact h _ _ _ (Prod.mk.inj e).2, fun x e => h' x (congrArg Access.op e)⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h8
    rcases h8 with ((rfl | rfl | rfl | rfl | rfl) | h8) | rfl | rfl
    · rw [List.mem_singleton] at h6; cases h6; exact .inl (away (by intro _ _ _ h; cases h) (by intro _ h; cases h))
    · rw [List.mem_singleton] at h6; cases h6
      exact .inl ⟨fun l hl c o e => (by obtain ⟨_, _, _, h⟩ := hc l hl; rw [h, sm_def] at e; cases e), fun x e => (by have := congrArg Access.op e; cases this)⟩
    · rw [List.mem_singleton] at h6; cases h6; exact .inl (away (by intro _ _ _ h; cases h) (by intro _ h; cases h))
    · rw [List.mem_singleton] at h6; cases h6; exact .inr (.inl rfl)
    · rw [List.mem_singleton] at h6; cases h6; exact .inr (.inr rfl)
    · rcases hm2 with rfl | ⟨v, rfl⟩
      · cases h8
      · rw [List.mem_singleton.1 h8, List.mem_singleton] at h6; cases h6; exact .inl (away (by intro _ _ _ h; cases h) (by intro _ h; cases h))
    · rw [List.mem_singleton] at h6; cases h6; exact (meetf rfl).elim
    · rw [List.mem_singleton] at h6; cases h6; exact (meetf rfl).elim

/-- What the second block hears is the first's place, 0. -/
theorem hand_zero {u : k.Th} {r : k.Th × Nat} {v : Val} (he : W.H.ev e = .own u r j (.acc (handA k c .ne v))) : v.loaded 1 0 - 1 = 0 := by
  have hc : (Cond.cmp .ne 8 false 0 false).eval v = some true := by simpa [Op.answers] using W.ha.blocks_answers he rfl
  obtain ⟨x, rfl⟩ : ∃ x, v = .num x := by cases v <;> first | exact ⟨_, rfl⟩ | (exfalso; revert hc; simp [Cond.cmp, Cond.eval])
  rw [cmp_ne, Option.some.injEq, decide_eq_true_eq] at hc
  have hrd : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads, Op.mapR]
  have hrr : W.H.rv e = .num x := by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
  have lone : ∀ l ∈ [k.own (.hand c)], (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l := by rintro _ hl; rw [List.mem_singleton.1 hl]; exact lone_own _ (by intro _ _ h; cases h)
  have hfp : W.H.fp e = [k.own (.hand c)] := fp_own_lone he lone
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e (k.own (.hand c)) hrd (by unfold Exec.In; rw [hfp]; exact List.mem_singleton_self _)
  obtain ⟨hww, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have parts : ∀ n, W.H.fp w = [k.own (.hand c)] → W.H.wv w = .num n → x % 256 = n % 256 := fun n h7 h8 => by
    rcases W.ha.wf.rv_wf e hrd with ⟨ho, -⟩ | ⟨-, hp⟩
    · rw [hrr] at ho; cases ho
    · have := (hp w _ hrf).2 0 0 (n % 256) (by rw [hfp]; rfl) (by rw [h7]; rfl) (by rw [hand_bits, h8]; simp [Val.part, bits])
      rw [hrr, hand_bits, Val.part, Option.some.injEq] at this
      simpa [bits] using this
  change x % 2 ^ (8 * 1) - 1 = 0
  by_cases hiw : W.H.IsInit w
  · obtain ⟨l', z, hz⟩ := hiw
    obtain rfl : l' = k.own (.hand c) := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hwl
    have := parts 0 (by simp [Exec.fp, hz]) (by simp only [Exec.wv, hz, W.he.initial_value hz]; exact init_hand k)
    omega
  · obtain ⟨t, i, j', hpc, hc', -, ⟨-, ⟨-, v', hw⟩ | ⟨-, hw⟩⟩ | ⟨-, ⟨-, v', hw⟩ | ⟨-, b, hw⟩⟩⟩ := hand_use hwl hiw
    · simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR] at hww
    · have := parts 0 (fp_own_lone hw lone) (by simp [Exec.wv, hw, Exec.acc?, Op.mapR])
      omega
    · simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR] at hww
    · have := parts (b + 1) (fp_own_lone hw lone) (by simp [Exec.wv, hw, Exec.acc?, Op.mapR])
      obtain rfl : b = 0 := by
        rcases alloc_prev hw hpc (by intro _ _ _ _ h; cases h) with ⟨v, g, -, ⟨_, h⟩ | h | h⟩ | ⟨a, v, g, hg, ⟨-, h⟩ | h | h⟩
        · have := congrArg Access.op h; cases this
        · have := congrArg Access.op h; cases this
        · have := congrArg Access.op h; cases this
        · exact absurd (by rw [hc']) (h (b + 1))
        · obtain rfl := room_first hg; injection congrArg Access.op h with _ h; omega
        · have := congrArg Access.op h; cases this
      omega

/-- **The allocation gives column 0**: what it writes in shared memory is 0. -/
theorem col_zero {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 146) {c o : Nat} (hl : sm k c o ∈ b.fp) : b = colA k t.1 0 := by
  rcases alloc_prev he hpc (fun c w m n h => by rw [h, List.mem_singleton, sm_def] at hl; cases hl) with ⟨v, g, hg, ⟨_, rfl⟩ | rfl | rfl⟩ | ⟨a, v, g, hg, ⟨h, -⟩ | rfl | rfl⟩
  · rw [List.mem_singleton, sm_def] at hl; cases hl
  · rw [hand_zero hg]
  · rw [List.mem_singleton, sm_def] at hl; cases hl
  · exact absurd rfl (h _ hl c o)
  · rw [List.mem_singleton, sm_def] at hl; cases hl
  · rw [room_first hg]
end World
end Lachesis.MegaMoeEightGpus
