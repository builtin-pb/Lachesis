import Kernels.MoeGemmSecond.Protect

/-! # The host's bytes, the pointer's, and the word that the pair hands it on by -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g β κ κ' : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

theorem space_ (l : Loc) : H.space l = d.V.spaceOf l ∧ H.home l = l.home := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  exact ⟨by rw [hsp]; rfl, by rw [hh]; rfl⟩

theorem space_host (hk : (∃ i o, l = .heap i o) ∨ ∃ n j, l = .byte n none j) : ¬(H.space l = .shared ∨ H.space l = .tmem) ∧ H.space l ≠ .local := by
  rw [(W.space_ l).1]
  rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · simp [Vars.spaceOf]
  · simp only [Vars.spaceOf]; split <;> simp

/-- An event of a thread by its place in its record. -/
theorem heap_num (h : Puts k d runs P ts H l e) (hf : ∀ c < 148, ∀ p < 8192, H.FedAt' (sm c p)) : H.Data e ∧ ∃ n, H.wv e = .num n := by
  obtain ⟨t, x, i, i0, fp, q, r, b, rc, b1, D, -, -, -, -, -, -, -, he, -, -, hq, hb, w, hv⟩ := h
  refine ⟨.copy he, ?_⟩
  obtain ⟨fp1, op1⟩ := b1
  simp only at hv hb; subst hv
  have : H.wv e = H.rv q := by simp [Exec.wv, he, acc?]
  rw [this]
  refine fed_value' W.ha (by simp [Exec.Reads, acc?, hq, Op.reads]) (by simp [Exec.obj, acc?, hq, Op.obj]) fun l hl => ?_
  obtain ⟨p, hp, rfl⟩ := hb l (by simpa [Exec.In, Exec.fp, hq] using hl)
  exact hf _ (W.set.cta t) p hp

variable {done : Prop} (hX : (k.prog d).Executes runs H) (hL : done → Done k d runs F' z)
include hX

/-- The host's bytes. -/
theorem protect_host (hk : (∃ i o, l = .heap i o) ∨ ∃ n j, l = .byte n none j) (hf : ∀ c < 148, ∀ p < 8192, H.FedAt' (sm c p)) (hi : ¬H.IsInit e) (hl : H.In e l) (hm : H.IsMemOp e) : H.Protected' l ((k.prog d).Complete runs) := by
  obtain ⟨hsp, hn⟩ := W.space_host hk
  by_cases ho : Out k l
  · have at_ {a : E} (hi : ¬H.IsInit a) (hl : H.In a l) : Puts k d runs P ts H l a :=
      (W.heap_at hi hl hk).resolve_left fun h => h.2.2.elim (out_fixed W.set ho) (out_given ho)
    refine .of_plain (T := fun e => Puts k d runs P ts H l e) W.ha (fun hi _ hl => at_ hi hl) (fun hi hl => ?_) (fun h => (W.heap_num h hf).1) (fun h _ => (W.heap_num h hf).2) (fun ha hb _ hne hu => ?_) (fun h hr => ?_) (fun _ e hr => (hsp hr.2.2.1).elim)
    · rw [W.init_val hi hl]
      rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact KLaunch.init_byte_obj k d (p := none) rfl
      · exact KLaunch.init_byte_obj k d (p := none) rfl
    · rcases Puts.one W ha hb with h | h
      · exact (hne h).elim
      · have := hu h.1; rw [h.2] at this; cases this
    · obtain ⟨t, x, i, i0, fp, q, r, b, rc, b1, D, -, -, -, -, -, -, -, he, -⟩ := h
      simp [Exec.Reads, acc?, he, Op.reads] at hr
  · have at_ {a : E} (hi : ¬H.IsInit a) (hl : H.In a l) : ¬H.Writes a ∧ H.Data a ∧ (Fixed k l ∨ Given k d l) :=
      (W.heap_at hi hl hk).resolve_right fun h => ho (Puts.out W h)
    exact hX.read_only' W.ha ((at_ hi hl).2.2.elim (fun h => .inl (fixed_init W.set h)) fun h => h.2.1) hsp hn fun hi hl => ⟨(at_ hi hl).2.1, (at_ hi hl).1⟩

/-! ## The allocation's record -/

omit hX in
/-- After its meeting, an allocation's record holds one access a stage. -/
theorem alloc_single {rc : Rec} {p : Nat} (hs : Seen k d runs P ts t i x rc) (ha : x.act = .alloc p) (hj : (rc.own[j]?).bind (·[m]?) = some y) (h1 : 1 < j) : rc.own[j]? = some [y] := by
  have hd := hs.is
  unfold Is at hd; rw [ha] at hd
  cases hd
  case allocLane => rcases j with _ | _ | _ | j <;> rcases m with _ | m <;> simp [met, allocLast] at hj h1 ⊢; exact hj
  case allocEven blk _ _ _ _ => cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hj h1 ⊢ <;> exact hj
  case allocOdd => rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hj h1 ⊢ <;> exact hj

omit hX in
/-- Two accesses of an allocation's record, none an allocator's, are in order. -/
theorem alloc_order {p p' : Nat} {y y' : Access Loc Empty .thread} (D : Doo t x i j (.acc y) a) (D' : Doo t x' i' j' (.acc y') b) (h1 : 1 < j ∧ 1 < j') (ha : x.act = .alloc p) (ha' : x'.act = .alloc p') (hy : tcEv (.acc y) = false) (hy' : tcEv (.acc y') = false) (hne : a ≠ b) : H.BasePath a b ∨ H.BasePath b a := by
  obtain ⟨⟨r, hs⟩, h2⟩ := id D; obtain ⟨⟨r', hs'⟩, h3⟩ := id D'
  have e1 := at_alloc (stands _ _ _ _ hs.mem) ha
  have e2 := at_alloc (stands _ _ _ _ hs'.mem) ha'
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [e1.2.1, e2.2.1, e1.2.2, e2.2.2])
  rcases Nat.lt_trichotomy j j' with h | rfl | h
  · exact .inl (W.path D D' (.inr ⟨rfl, h⟩) hy hy')
  · obtain ⟨m, m', b1, -⟩ := W.index_eq hs h2 h3
    exact (hne (W.only hs (W.alloc_single hs ha b1 h1.1) h2 h3)).elim
  · exact .inr (W.path D' D (.inr ⟨rfl, h⟩) hy' hy)

omit hX in
theorem ptr_at (hp : ptrAt ≤ p ∧ p < ptrAt + 4) (hi : ¬H.IsInit e) (hl : H.In e (sm c p)) : ∃ t x i, t.1.val = c ∧ x.ph = 0 ∧
    ((3 < wp t ∧ x.n = 60 ∧ ∃ v, Doo t x i 0 (.acc ⟨by_ c ptrAt 4, .read .weak .ret v⟩) e) ∨ ∃ q j b, x.act = .alloc q ∧ 1 < j ∧ ln t = 0 ∧ (c % 2 = 0 → 32 * b % 2 ^ 32 = 0) ∧ Doo t x i j (.acc ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩) e) := by
  have hp' : ptrAt = 213232 := rfl
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : sm c p ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have ho := W.off hs
        have hst := stands _ _ _ _ hs.mem
        unfold Off at ho
        generalize hx : x.act = a at ha ho
        cases ha
        case ptr v => obtain ⟨rfl, -, -⟩ := sm_by hl'; obtain ⟨h1, h2, h3⟩ := at_ptr hst hx; exact ⟨t, x, i, rfl, h2, .inl ⟨h1, h3, v, ⟨_, hs⟩, hev⟩⟩
        case ptrPut q b hl0 hb hj1 => obtain ⟨rfl, -, -⟩ := sm_by hl'; exact ⟨t, x, i, rfl, (at_alloc hst hx).2.1, .inr ⟨q, k1, b, hx, hj1, hl0, hb, ⟨_, hs⟩, hev⟩⟩
        case mat q o fp n hf =>
          obtain ⟨m, hm, h, hh, rfl⟩ := mem_stFps hf
          obtain ⟨-, h1, h2⟩ := sm_by hl'
          have hln : ln t < 32 := Nat.mod_lt _ (by decide)
          have := ho (8 * m + 2 * (ln t % 4) + h) (by omega); omega
        case ld | stv => obtain ⟨-, h1, h2⟩ := sm_by hl'; have := ho (ln t) (Nat.mod_lt _ (by decide)); omega
        case init o cnt n hn =>
          obtain ⟨-, h1, h2⟩ := sm_by hl'
          have := (init_offsets ho).2.2; simp only at this; omega
        case test | wait | arrive => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold Bar at ho; omega
        case cells => exact ((List.mem_append.1 hl').elim sm_cells sm_cells).elim
        case freeCells => exact (sm_cells hl').elim
        all_goals have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [sm_eq] at h <;> cases h
      · subst h; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
    | meet l o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl', sm_eq] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    exfalso
    have hl' : sm c p ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · rw [hw.fp] at hl'
      have ho := W.off hw.seen
      unfold Off at ho
      have ha := hw.acc
      generalize hx : x.act = a at ha ho
      cases ha
      case tcld hq => unfold ldCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      case loadS hs => obtain ⟨_, _, h⟩ := (hs.2 _ hl').heap; rw [sm_eq] at h; cases h
      case loadW hg => obtain ⟨-, h1, h2⟩ := sm_by ((hg _).1 hl'); omega
      case loadE => obtain ⟨-, h1, h2⟩ := sm_by hl'; have := ho.2.2.1; unfold Bar at this; omega
      case storeS hs => obtain ⟨-, h1, h2⟩ := sm_by ((hs _).1 hl'); omega
      case storeW hg => obtain ⟨_, _, h⟩ := ((hg _).1 hl').heap; rw [sm_eq] at h; cases h
      case cpS hs => obtain ⟨-, h1, h2⟩ := sm_by (hs _ hl'); omega
      case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
      case mma s A acc U hh hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
        have cell (h : sm c p ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; rw [sm_eq] at h; cases h
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, -, -, h⟩ := hrs _ hj
          rcases h with ⟨-, _, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
          · obtain ⟨o, h, h'⟩ := h _ hl'
            obtain ⟨-, rfl⟩ := sm_inj h
            unfold tokAt wtAt at h'; omega
          · exact (cell ((h _).1 hl')).elim
          · rcases h with h | h <;> rw [h] at hl'
            · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; rw [sm_eq] at h; cases h
            · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
        · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
      case commit => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold Bar at ho; omega
    · rw [h] at hl'; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9

omit hX in
/-- The lane that allocates for a block. -/
theorem alloc_lane {p p' : Nat} {y y' : Ev Loc} (D : Doo t x i j y a) (D' : Doo u x' i' j' y' b) (ha : x.act = .alloc p) (ha' : x'.act = .alloc p') (hc : t.1.val = u.1.val) (h0 : ln t = 0) (h0' : ln u = 0) : t = u := by
  obtain ⟨⟨r, hs⟩, -⟩ := D; obtain ⟨⟨r', hs'⟩, -⟩ := D'
  exact thr_ext hc ((at_alloc (stands _ _ _ _ hs.mem) ha).1.trans (at_alloc (stands _ _ _ _ hs'.mem) ha').1.symm) (h0.trans h0'.symm)

omit hX in
/-- A thread that loads the pointer comes after the lane that stored it. -/
theorem put_first (D : Doo t x i 0 y e) (hx : 51 < x.at_ k t.1) (hy : tcEv y = false) (hc : t.1.val = c) : ∃ u x' i' q j b a, x'.act = .alloc q ∧ 1 < j ∧ ln u = 0 ∧ u.1.val = c ∧ (c % 2 = 0 → 32 * b % 2 ^ 32 = 0) ∧ Doo u x' i' j (.acc ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩) a := by
  obtain ⟨yb, ib, w, b, hib, hk, Db⟩ := W.meet_wait D (n := 1) (by decide) (by simpa [meetAt] using hx)
  obtain ⟨u, hu1, hu2⟩ := W.thread c 64 (by rw [← hc]; exact W.set.cta t) (by decide)
  have hw : wp u = 2 := by change u.2.val / 32 = 2; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) (u := u) (by rw [hu1, hc])
  obtain ⟨⟨_, hsa⟩, hea⟩ := Da
  obtain ⟨i', r, hlt, hs⟩ := W.past_ hsa (x' := ⟨0, 3, 3, .alloc 125⟩) (by unfold plan prog start; rw [hw]; simp) (by
    simp [meetAt] at hka; unfold Entry.key; simp only; unfold Entry.at_ Entry.key at hka; omega)
  subst hu1
  have hd := hs.is
  unfold Is at hd
  obtain ⟨j, b, h1, hb, h2⟩ : ∃ j b, 1 < j ∧ (u.1.val % 2 = 0 → 32 * b % 2 ^ 32 = 0) ∧ (r.own[j]?).bind (·[0]?) = some (.acc ⟨by_ u.1 ptrAt 4, .write .weak (32 * b)⟩) := by
    cases hd with
    | allocLane hl => exact (hl h0).elim
    | allocEven _ hc hb => exact ⟨6, _, by decide, fun _ => hb, rfl⟩
    | allocOdd _ hc => exact ⟨3, _, by decide, fun h => by omega, rfl⟩
  obtain ⟨a, ha⟩ := W.there hs hea (.inl hlt) h2
  exact ⟨u, _, i', _, j, b, a, rfl, h1, h0, rfl, hb, ⟨_, hs⟩, ha⟩

include hL in
/-- The pointer's bytes. -/
theorem protect_ptr (hp : ptrAt ≤ p ∧ p < ptrAt + 4) : H.Protected' (sm c p) done := by
  have hs := (W.sp_sm c p)
  have ord {a b : E} (ha : ¬H.IsInit a) (hla : H.In a (sm c p)) (hb : ¬H.IsInit b) (hlb : H.In b (sm c p)) (hw : H.Writes a) (hne : a ≠ b) : H.BaseCause a b ∨ H.BaseCause b a := by
    obtain ⟨t, x, i, hc, hx, ⟨-, -, v, D⟩ | ⟨q, j, b1, hq, hj, h0, -, D⟩⟩ := W.ptr_at hp ha hla
    · simp [Exec.Writes, acc?, D.ev, Op.writes] at hw
    obtain ⟨t', x', i', hc', hx', ⟨-, hn, v, D'⟩ | ⟨q', j', b1', hq', hj', h0', -, D'⟩⟩ := W.ptr_at hp hb hlb
    · obtain ⟨⟨r, hs⟩, -⟩ := id D
      exact .inl (W.first D (by unfold Entry.at_ Entry.key; rw [hx, (at_alloc (stands _ _ _ _ hs.mem) hq).2.2]; omega) D' (by unfold Entry.at_ Entry.key; rw [hx', hn]; omega) (by rw [hc, hc']) rfl)
    · have := W.alloc_lane D D' hq hq' (hc.trans hc'.symm) h0 h0'
      subst this
      exact (W.alloc_order D D' ⟨hj, hj'⟩ hq hq' rfl rfl hne).imp BasePath.reach BasePath.reach
  have gen {a : E} (ha : ¬H.IsInit a) (hla : H.In a (sm c p)) : H.proxy a = .generic := by
    obtain ⟨t, x, i, hc, hx, ⟨-, -, v, D⟩ | ⟨q, j, b1, hq, hj, h0, -, D⟩⟩ := W.ptr_at hp ha hla <;> exact proxy_own D.ev
  refine .of_plain (T := fun e => H.In e (sm c p) ∧ ¬H.IsInit e) W.ha (fun hi _ hl => ⟨hl, hi⟩) (fun hi hl => by rw [W.init_val hi hl, sm_eq]; rfl) ?_ ?_ ?_ ?_ ?_
  · rintro e ⟨hl, hi⟩
    obtain ⟨t, x, i, hc, hx, ⟨-, -, v, D⟩ | ⟨q, j, b1, hq, hj, h0, -, D⟩⟩ := W.ptr_at hp hi hl
    · exact .read D.ev
    · exact .write D.ev
  · rintro e ⟨hl, hi⟩ hw
    obtain ⟨t, x, i, hc, hx, ⟨-, -, v, D⟩ | ⟨q, j, b1, hq, hj, h0, -, D⟩⟩ := W.ptr_at hp hi hl
    · simp [Exec.Writes, acc?, D.ev, Op.writes] at hw
    · exact ⟨_, by simp [Exec.wv, acc?, D.ev]; rfl⟩
  · rintro a b ⟨hla, ha⟩ ⟨hlb, hb⟩ hw hne -
    exact (ord ha hla hb hlb hw hne).imp (fun h => h.cause hne (gen ha hla) (gen hb hlb)) fun h => h.cause hne.symm (gen hb hlb) (gen ha hla)
  · rintro e ⟨hl, hi⟩ hr
    right
    obtain ⟨t, x, i, hc, hx, ⟨-, hn, v, D⟩ | ⟨q, j, b1, hq, hj, h0, -, D⟩⟩ := W.ptr_at hp hi hl
    · have hat : 51 < x.at_ k t.1 := by unfold Entry.at_ Entry.key; rw [hx, hn]; omega
      obtain ⟨u, x', i', q, j, b, a, hq, hj, h0, hu, -, Da⟩ := W.put_first D hat rfl hc
      have h1 : ¬H.IsInit a := not_init_own Da.ev
      have h2 : H.In a (sm c p) := by simp only [Exec.In, Exec.fp, Da.ev, Ev.fp]; exact mem_by.2 ⟨p, rfl, hp.1, hp.2⟩
      have hne : a ≠ e := by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this
      obtain ⟨⟨r, hs⟩, -⟩ := id Da
      refine ⟨a, ⟨h2, h1⟩, by simp [Exec.Writes, acc?, Da.ev, Op.writes], h2, hne, BaseCause.cause (W.first Da ?_ D hat (by rw [hc, hu]) rfl) hne (gen h1 h2) (gen hi hl)⟩
      unfold Entry.at_ Entry.key; rw [(at_alloc (stands _ _ _ _ hs.mem) hq).2.1, (at_alloc (stands _ _ _ _ hs.mem) hq).2.2]; omega
    · simp [Exec.Reads, acc?, D.ev, Op.reads] at hr
  · intro _ e hr
    refine (hr.2.2.2 ?_).elim
    rw [hs.2]
    obtain ⟨t, x, i, hc, hx, ⟨-, -, v, D⟩ | ⟨q, j, b1, hq, hj, h0, -, D⟩⟩ := W.ptr_at hp hr.not_init hr.2.1 <;> (rw [originCta, D.ev]; exact (W.cta_own D.ev).trans hc)
end Play
end Lachesis.MoeGemmSecond
