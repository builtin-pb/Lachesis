import Kernels.MoeGemmSecond.Words

/-! # The runs of the threads: none comes to a line that has no step, and all are right -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g g' β κ κ' q r : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H


/-- What the first block of a pair stores for a pointer, and hands on. -/
theorem even_zero {rc : Rec} (hs : Seen k d runs P ts t i x rc) (hq : x.act = .alloc q) (h0 : ln t = 0) (hc : t.1.val % 2 = 0) {j m : Nat} {j0 : Nat} {y0 : Ev Loc} {e0 : E} (h2 : 2 < j0) (hev : H.ev e0 = .own t (t, i) j0 y0) :
    (∀ b, (rc.own[j]?).bind (·[m]?) = some (Ev.acc ⟨by_ t.1 ptrAt 4, .write .weak (32 * b)⟩) → b = 0) ∧ ∀ n, (rc.own[j]?).bind (·[m]?) = some (Ev.acc ⟨[Loc.hand (ld t.1)], .write (.strong .relaxed .cluster) n⟩) → n = 1 := by
  have hs' := hs
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd with
  | allocLane hl => exact (hl h0).elim
  | allocOdd _ h => omega
  | @allocEven _ _ v0 u x v y y' b blk hl hc2 hb hf =>
    have hb0 : b = 0 := by
      obtain ⟨a, ha⟩ := W.there hs' hev (.inr ⟨rfl, by omega⟩) (k1 := 2) (j1 := 0) rfl
      exact (W.grant_val (t := t) ⟨⟨_, hs'⟩, ha⟩ hq h0 (by unfold ld; omega) hf).2
    subst hb0
    constructor
    · intro b h
      cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h <;> omega
    · intro n h
      cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h <;> omega

/-- **The pointer that is stored is 0.** -/
theorem put_zero (hj2 : 2 < j) (D : Doo t x i j (.acc ⟨by_ t.1 ptrAt 4, .write .weak (32 * n)⟩) a) (hq : x.act = .alloc q) (h0 : ln t = 0) : n = 0 := by
  obtain ⟨⟨rc, hs⟩, hev⟩ := D
  obtain ⟨j1, _, h1, -⟩ := W.index_eq hs hev hev
  by_cases hc : t.1.val % 2 = 0
  · exact (W.even_zero hs hq h0 hc hj2 hev).1 n h1
  -- the second block's lane has read what it was handed
  have hd := hs.is
  have hs' := hs
  unfold Is at hd; rw [hq] at hd
  cases hd with
  | allocLane hl => exact (hl h0).elim
  | allocEven _ h => omega
  | @allocOdd _ _ b x v y hl hc2 hy =>
    have hb : n = b := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases j1 with _ | _ | j1 <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h1 <;> omega
    subst hb
    obtain ⟨r, Dr⟩ := (W.there hs' hev (.inr ⟨rfl, hj2⟩) (k1 := 2) (j1 := 0) (y1 := .acc ⟨[.hand (ld t.1)], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩) rfl).imp fun _ h => (⟨⟨_, hs'⟩, h⟩ : Doo t _ i 2 _ _)
    obtain ⟨p, rfl, hp⟩ := W.hand_num Dr.ev
    replace hy : n = p % 256 - 1 := hy
    replace hp : p % 256 ≠ 0 := by simp [Cmp.on, Cmp.test] at hp; omega
    have hrd : H.Reads r := by simp [Exec.Reads, acc?, Dr.ev, Op.reads]
    have hrv : H.rv r = .num p := by simp [Exec.rv, acc?, Dr.ev, Op.mapR, Op.rv?]
    have hin : H.In r (.hand (ld t.1)) := by simp [Exec.In, Exec.fp, Dr.ev, Ev.fp]
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd hin
    obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hbits : (H.space (.hand (ld t.1))).bits = 8 := by rw [(W.space_ _).1]; rfl
    -- the byte that was put there
    have put : ∃ m, H.wv w = .num m ∧ m ≤ 1 := by
      by_cases hi : H.IsInit w
      · exact ⟨0, by rw [W.init_val hi hwl]; rfl, by omega⟩
      obtain ⟨t', x', i', q', j', m, hq', hj', h0', hc', ⟨_, D'⟩ | D'⟩ := W.hand_at hi hwl
      · simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
      refine ⟨m, by simp [Exec.wv, acc?, D'.ev], ?_⟩
      obtain ⟨⟨rc', hs1⟩, hev'⟩ := D'
      obtain ⟨j2, _, h2, -⟩ := W.index_eq hs1 hev' hev'
      by_cases hc3 : t'.1.val % 2 = 0
      · rw [← hc'] at h2
        by_cases hj3 : 2 < j'
        · exact ((W.even_zero hs1 hq' h0' hc3 hj3 hev').2 m h2).le
        · obtain rfl : j' = 2 := by omega
          have hd' := hs1.is
          unfold Is at hd'; rw [hq'] at hd'
          cases hd' with
          | allocLane hl => exact (hl h0').elim
          | allocOdd _ h => omega
          | allocEven => rcases j2 with _ | _ | j2 <;> simp [met] at h2
      · have hd' := hs1.is
        unfold Is at hd'; rw [hq'] at hd'
        cases hd' with
        | allocLane hl => exact (hl h0').elim
        | allocEven _ h => omega
        | allocOdd =>
          rcases j' with _ | _ | _ | _ | _ | _ | _ | j' <;> rcases j2 with _ | _ | j2 <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h2 <;> omega
    obtain ⟨m, hm, hm1⟩ := put
    have ret := W.ha.wf.rv_wf r hrd
    have hfr : H.fp r = [.hand (ld t.1)] := by simp [Exec.fp, Dr.ev, Ev.fp]
    rw [hrv, hfr] at ret
    rcases ret with ⟨h, -⟩ | ⟨⟨n', hn', hlt⟩, hpart⟩
    · cases h
    cases hn'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbits] at hlt
    have hfw : (H.fp w)[0]? = some (.hand (ld t.1)) := by
      by_cases hi : H.IsInit w
      · obtain ⟨l', v', hz⟩ := hi
        simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hwl
        simp [Exec.fp, hz, hwl]
      · obtain ⟨t', x', i', q', j', m, -, -, -, -, ⟨_, D'⟩ | D'⟩ := W.hand_at hi hwl <;> simp [Exec.fp, D'.ev, Ev.fp]
    have := (hpart w _ hrf).2 0 0 (m % 256) rfl hfw (by rw [hm, hbits]; simp [Val.part, bits])
    rw [hbits] at this
    simp [Val.part, bits] at this
    omega

theorem ptr_stage {rc : Rec} (hs : Seen k d runs P ts t i x rc) (hq : x.act = .alloc q) (h : (rc.own[j]?).bind (·[m]?) = some (Ev.acc ⟨by_ c ptrAt 4, .write .weak n⟩)) : j = if t.1.val % 2 = 0 then 6 else 3 := by
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd
  case allocLane => rcases j with _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast] at h
  case allocEven blk hl hc2 hb hf => clear hf; rw [ite_eq_left hc2]; cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢
  case allocOdd hl hc2 hy => rw [ite_eq_right (by omega)]; rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢

theorem put_stage {w : Nat} (D : Doo t x i j (.acc ⟨by_ c ptrAt 4, .write .weak w⟩) a) (hq : x.act = .alloc q) : 2 < j := by
  obtain ⟨⟨rc, hs⟩, hev⟩ := D
  obtain ⟨j1, _, h1, -⟩ := W.index_eq hs hev hev
  have := W.ptr_stage hs hq h1
  split at this <;> omega

/-- **What a warp that stores loads for its address is 0.** -/
theorem ptr_zero {rc : Rec} (hs : Seen k d runs P ts t i x rc) (ha : x.act = .ptr) (ex : ∀ {y : Ev Loc}, (rc.own[0]?).bind (·[0]?) = some y → ∃ e, Doo t x i 0 y e) : Zero rc := by
  have h4 := at_ptr (stands _ _ _ _ hs.mem) ha
  have hs' := hs
  have hd := hs.is
  unfold Is at hd; rw [ha] at hd
  cases hd with
  | @ptr v =>
    obtain ⟨e, D⟩ := ex (y := .acc ⟨by_ t.1 ptrAt 4, .read .weak .ret v⟩) rfl
    have hat : 51 < x.at_ k t.1 := by unfold Entry.at_ Entry.key; rw [h4.2.1, h4.2.2]; omega
    obtain ⟨u, x', i', q, j, b, a, hq, hj, h0, hu, -, Da⟩ := W.put_first D hat rfl rfl
    rw [← hu] at Da
    obtain rfl := W.put_zero (W.put_stage Da hq) Da hq h0
    rw [hu] at Da
    have hne : a ≠ e := by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this
    have ga : H.proxy a = .generic := proxy_own Da.ev
    have ge : H.proxy e = .generic := proxy_own D.ev
    have hwv : H.wv a = .num 0 := by simp [Exec.wv, acc?, Da.ev]
    have p0 : ptrAt ≤ ptrAt ∧ ptrAt < ptrAt + 4 := by unfold ptrAt; omega
    have hr := W.ha.read_last (r := e) (x := a) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) (not_init_own Da.ev) (by simp [Exec.fp, D.ev, Da.ev, Ev.fp])
      (.inr ⟨0, 8, hwv, fun l hl => by
        have hl : l ∈ by_ t.1 ptrAt 4 := by simpa [Exec.fp, D.ev, Ev.fp] using hl
        obtain ⟨p, rfl, -⟩ := mem_by.1 hl
        rw [(W.space_ _).1, sm_eq]; rfl, by positivity⟩) hne
      ((W.first Da (by rw [(W.grant_past Da hq).2]; decide) D hat (by rw [hu]) rfl).cause hne ga ge) (fun {y l} hw hy hl hl' hye hya => by
        have hl' : l ∈ by_ t.1 ptrAt 4 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
        obtain ⟨p, rfl, hp⟩ := mem_by.1 hl'
        obtain ⟨t', x1, i1, hc1, hx1, ⟨-, -, v, D'⟩ | ⟨q1, j1, b1, hq1, hj1, h01, -, D'⟩⟩ := W.ptr_at hp hy hl
        · simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
        · have := W.alloc_lane D' Da hq1 hq (hc1.trans hu.symm) h01 h0
          subst this
          obtain ⟨⟨r1, g1⟩, -⟩ := id D'
          rcases W.alloc_order D' Da ⟨hj1, hj⟩ hq1 hq rfl rfl hya with h | h
          · exact .inl (h.reach.cause hya (proxy_own D'.ev) ga)
          · -- one store of the pointer a record
            obtain ⟨⟨r2, g2⟩, e2⟩ := id Da; obtain ⟨-, e1⟩ := id D'
            obtain ⟨rfl, rfl, rfl⟩ := W.once g1 g2 ((W.grant_past D' hq1).2.trans (W.grant_past Da hq).2.symm)
            obtain ⟨m1, m2, k1, k2, -⟩ := W.index_eq g1 e1 e1
            obtain ⟨m3, m4, k3, k4, -⟩ := W.index_eq g1 e2 e2
            have := (W.ptr_stage g1 hq k1).trans (W.ptr_stage g1 hq k3).symm
            subst this
            exact (hya (W.only g1 (W.alloc_single g1 hq k1 hj) e1 e2)).elim)
    rw [hwv] at hr
    have hv : v = .num 0 := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr
    subst hv
    intro st hst fp w hm
    simp at hst; subst hst
    simp at hm
    exact ⟨0, hm.2, rfl⟩
end Play
end Lachesis.MoeGemmSecond
