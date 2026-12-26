import Kernels.SparseScores.Kept

/-! # The words of meetings and barriers, and the pointer, are used well -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

/-- **A load whose every byte comes from a write of the number `y`'s byte there** gives `y`, as far as it is wide. -/
theorem num_of_write {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (h : G.Admitted) {e : E} (hr : G.Reads e) {fp : Fp} (hfp : G.fp e = fp) (y : Nat)
    (hsrc : ∀ (w : E) (l : Loc), G.rf w l e → G.wv w = .num y ∧ G.fp w = fp) (hsp : ∀ l ∈ fp, (G.space l).bits = 8) :
    ∃ x, G.rv e = .num x ∧ x % 256 ^ fp.length = y % 256 ^ fp.length := by
  rcases h.wf.rv_wf e hr with ⟨ho, w, l, hrf, hv⟩ | ⟨⟨x, hx, _⟩, hbytes⟩
  · rw [hv, (hsrc w l hrf).1] at ho; cases ho
  refine ⟨x, hx, mod_of_bytes x y _ fun i hi' => ?_⟩
  have hl : fp[i]? = some fp[i] := List.getElem?_eq_getElem hi'
  have hsp' := hsp fp[i] (List.getElem_mem hi')
  obtain ⟨w, hrf⟩ := h.wf.rf_total e fp[i] hr (by rw [Exec.In, hfp]; exact List.getElem_mem hi')
  obtain ⟨hn, hf⟩ := hsrc w _ hrf
  have := (hbytes w fp[i] hrf).2 i i (y / 256 ^ i % 256) (by rw [hfp]; exact hl) (by rw [hf]; exact hl) (by rw [hsp', hn, part_eight])
  rw [hsp', hx, part_eight] at this
  exact Option.some.inj this

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' c c' o m n p q : Nat} {x x' : Entry} {rc : Rec} {e a b : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

theorem sp_res (l : Loc) : H.space l = d.V.spaceOf l := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  rw [hsp]; rfl

/-! ## Meetings and barriers -/

/-- A meeting's word is used well. -/
theorem protect_meet {done : Prop} (c w m : Nat) : H.Protected' (.meet c w full m) done := by
  have hc := Warp.meet_counted W.set.apart W.later W.he c w full m
  exact .resource (by rw [W.sp_res]; rfl) hc.reads hc.atomic (fun _ hl _ h => hc.defined W.he W.ha hl h) (fun _ _ hw _ hl _ => hc.owed W.he W.ha hw hl)

/-- A barrier's word is used well. -/
theorem protect_bar {done : Prop} {c : Nat} {l : BarId} (hi : ¬H.IsInit e) (hl : H.In e (.bar c l)) : H.Protected' (.bar c l) done := by
  obtain ⟨b, rfl, -⟩ := W.gate_at hi hl
  clear hi hl
  have mode {a : E} (hi : ¬H.IsInit a) (hl : H.In a (.bar c (bid b))) : H.Reads a ∧ H.obj a = true ∧ H.fp a = [.bar c (bid b)] := by
    obtain ⟨t, x, i, s, -, -, -, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.gate_at' hi hl <;> exact ⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj, Cond.obj], by simp [Exec.fp, D.ev, Ev.fp]⟩
  have arr {a : E} {t : Thread k} {x : Entry} {i s : Nat} {u : Val} (hc : t.1.val = c) (hw : b = true → wp t < 12) (hx : x.act = .bar s (bid b) (bnum b)) (D : Doo t x i 2 (barA c b u) a) := (W.gate_rules.good W.ha a).arr (w := (c, b)) (m := 0) ⟨rfl, t, x, i, u, s, hc, rfl, hw, hx, D⟩
  refine .resource (by rw [W.sp_res]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩) (fun _ _ hi hj hl hm => .inr ⟨(mode hi hl).2.1, (mode hj hm).2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hm).2.2]⟩) (fun {a} hi hl op hop => ?_) fun _ a hw hi hl _ => ?_
  · obtain ⟨t, x, i, s, hc, hw, hx, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.gate_at' hi hl
    · exact (arr hc hw hx D).defined op hop
    · obtain ⟨z0, hz⟩ := W.gate_word hl hi
      have hr : Plan.Reading H z0 a := ⟨(mode hi hl).1, hi, .inl (mode hi hl).2.1, hz.wait a ⟨1, rfl, t, x, i, n, v, s, hc, hw, hx, D⟩⟩
      obtain ⟨s0, hs⟩ := hz.source W.gate_rules W.ha hr
      have ih : (gates k d runs P ts H).EarlierGood H a := fun _ _ => W.gate_rules.good W.ha _
      obtain ⟨m, S, hh⟩ := ih.history W.gate_rules W.ha hz hr hs
      have hs := hh.read W.ha hz hr hs
      simp [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] at hs
      subst hs
      simp [acc?, D.ev, Op.mapR] at hop; subst hop
      simp [Op.defined, Cond.eval, Mode.state, gates]
  · obtain ⟨t, x, i, s, hc, hw', hx, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.gate_at' hi hl
    · obtain ⟨m', S, hh⟩ := (arr hc hw' hx D).history
      rw [hh.value]; rfl
    · simp [Exec.Writes, acc?, D.ev, Op.writes] at hw

/-! ## The pointer -/

/-- **What is done at the pointer**: the store of the lane that allocates, or a load behind the block's barrier. -/
theorem ptr_at (hp : ptrAt ≤ p ∧ p < ptrAt + 4) (hi : ¬H.IsInit e) (hl : H.In e (sm c p)) : ∃ t x i, t.1.val = c ∧
    ((x.at_ k t.1 = 54 ∧ ∃ v, Doo t x i 0 (.acc ⟨by_ c ptrAt 4, .read .weak .ret v⟩) e) ∨ ∃ b, wp t = 14 ∧ ln t = 0 ∧ x.at_ k t.1 = 51 ∧ (∃ q, x.act = .alloc q) ∧ 32 * b % 2 ^ 32 = 0 ∧ Doo t x i 4 (.acc ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩) e) := by
  have hp' : ptrAt = 203712 := rfl
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : sm c p ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have ho := W.off hs
        have hln : ln t < 32 := Nat.mod_lt _ (by decide)
        have hst := W.st hs
        unfold Off at ho
        generalize hx : x.act = a at ha ho
        cases ha
        case ptr v => obtain ⟨rfl, -, -⟩ := sm_by hl'; obtain ⟨h1, h2, h3⟩ := at_ptr hst hx; exact ⟨t, x, i, rfl, .inl ⟨by unfold Entry.at_ Entry.key; rw [h2, h3]; simp, v, ⟨_, hs⟩, hev⟩⟩
        case ptrPut q b hl0 hb => obtain ⟨rfl, -, -⟩ := sm_by hl'; obtain ⟨h1, h2, h3⟩ := at_alloc hst hx; exact ⟨t, x, i, rfl, .inr ⟨b, h1, hl0, by unfold Entry.at_ Entry.key; rw [h2, h3]; simp, ⟨q, hx⟩, hb, ⟨_, hs⟩, hev⟩⟩
        case ld | stv => obtain ⟨-, h1, h2⟩ := sm_by hl'; have := ho (ln t) hln; omega
        case init o cnt n hn =>
          obtain ⟨-, h1, h2⟩ := sm_by hl'
          have := (show ∀ p ∈ inits, p.1 + 8 ≤ 203712 from by decide) _ ho; simp only at this; omega
        case test | wait | arrive => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold Bar at ho; omega
        case cells | freeCells => exact (sm_cells hl').elim
        case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg hl'; rw [sm_eq] at h; cases h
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
      generalize x.act = a at ha ho
      cases ha
      case tcld hq => unfold rowCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      case loadS hs => obtain ⟨_, _, h⟩ := (hs _ hl').1; rw [sm_eq] at h; cases h
      case loadW hg | loadZ hg _ => obtain ⟨-, h1, h2⟩ := sm_by (hg _ hl'); omega
      case loadE => obtain ⟨-, h1, h2⟩ := sm_by hl'; have := ho.2; unfold Bar at this; omega
      case cpS hn hs hq => obtain ⟨-, h1, h2⟩ := sm_by (hs _ hl'); omega
      case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
      case mma hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
        have cell (h : sm c p ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; rw [sm_eq] at h; cases h
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, -, -, h⟩ := hrs _ hj
          rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
          · obtain ⟨o, h6, h'⟩ := h _ hl'
            obtain ⟨-, rfl⟩ := sm_inj h6
            unfold qAt kvAt at h'; omega
          · exact (cell ((h _).1 hl')).elim
          · rcases h with h | h <;> rw [h] at hl'
            · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; rw [sm_eq] at h; cases h
            · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
        · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
      case commit => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold Bar at ho; omega
    · rw [h] at hl'; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
/-- The allocation's record stores the pointer once. -/
theorem put_one {b1 b2 : Nat} (D : Doo t x i 4 (.acc ⟨by_ c ptrAt 4, .write .weak (32 * b1)⟩) a) (D' : Doo u x' i' 4 (.acc ⟨by_ c ptrAt 4, .write .weak (32 * b2)⟩) b) (hc : t.1.val = u.1.val) (hw : wp t = wp u) (hl : ln t = ln u) (hx : x.act = .alloc q) (h : x.at_ k t.1 = x'.at_ k u.1) : a = b := by
  obtain rfl := thr_ext hc hw hl
  obtain ⟨⟨r, hs⟩, h1⟩ := D; obtain ⟨⟨r', hs'⟩, h2⟩ := D'
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' h
  obtain ⟨b3, h3⟩ : ∃ y, r.own[4]? = some [y] := by
    obtain ⟨j, _, h3, -⟩ := W.index_eq hs h1 h1
    have hd := hs.is
    unfold Is at hd; rw [hx] at hd
    cases hd with
    | allocLane => simp [met] at h3
    | allocLead => exact ⟨_, rfl⟩
  exact W.only hs h3 h1 h2

/-- A load of the pointer comes after its store. -/
theorem put_first (D : Doo t x i 0 y e) (hx : x.at_ k t.1 = 54) (hy : tcEv y = false) (hc : t.1.val = c) : ∃ u x' i' b a, wp u = 14 ∧ ln u = 0 ∧ u.1.val = c ∧ x'.at_ k u.1 = 51 ∧ (∃ q, x'.act = .alloc q) ∧ 32 * b % 2 ^ 32 = 0 ∧ Doo u x' i' 4 (.acc ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩) a ∧ H.BasePath a e := by
  obtain ⟨u, hu1, hu2⟩ := W.thread c 448 (by rw [← hc]; exact W.set.cta t) (by decide)
  have hw : wp u = 14 := by change u.2.val / 32 = 14; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  have hcc : u.1 = t.1 := Fin.ext (hu1.trans hc.symm)
  obtain ⟨xa, ia, _, a2, -, -, -, -, -, hka, Da, -⟩ := W.gate (t := u) D false hcc nofun nofun (by rw [hx]; exact (by decide : 52 < 54))
  obtain ⟨⟨_, hsa⟩, hea⟩ := Da
  have hk : (⟨0, 51, 2, .alloc 114⟩ : Entry).at_ k u.1 = 51 := by simp [Entry.at_, Entry.key]
  obtain ⟨i', r, hlt, hs⟩ := W.past_ hsa (x' := ⟨0, 51, 2, .alloc 114⟩) (in_start _ _ _ _ _ (by rw [hw]; simp [start])) (by change Entry.at_ k u.1 _ < xa.at_ k u.1; rw [hk, hka]; exact (by decide : 51 < 52))
  subst hu1
  obtain ⟨b, hb, h2⟩ : ∃ b, 32 * b % 2 ^ 32 = 0 ∧ (r.own[4]?).bind (·[0]?) = some (.acc ⟨by_ u.1 ptrAt 4, .write .weak (32 * b)⟩) := by
    have hd := hs.is
    unfold Is at hd
    cases hd with
    | allocLane hl => exact (hl h0).elim
    | allocLead hl hb => exact ⟨_, hb, rfl⟩
  obtain ⟨a, ha⟩ := W.there hs hea (.inl hlt) h2
  have Da : Doo u _ i' 4 _ a := ⟨⟨_, hs⟩, ha⟩
  exact ⟨u, _, i', b, a, hw, h0, rfl, hk, ⟨_, rfl⟩, hb, Da, W.gated Da D false hcc nofun nofun (by rw [hk]; exact (by decide : 51 < 52)) (by rw [hx]; exact (by decide : 52 < 54)) rfl hy⟩

/-- **The pointer's bytes are used well.** -/
theorem protect_ptr {done : Prop} {c p : Nat} (hp : ptrAt ≤ p ∧ p < ptrAt + 4) : H.Protected' (sm c p) done := by
  have hs := W.sp_sm c p
  have gen {a : E} (ha : ¬H.IsInit a) (hla : H.In a (sm c p)) : H.proxy a = .generic := by
    obtain ⟨t, x, i, hc, ⟨-, v, D⟩ | ⟨b, -, -, -, -, -, D⟩⟩ := W.ptr_at hp ha hla <;> exact proxy_own D.ev
  refine .of_plain (T := fun e => H.In e (sm c p) ∧ ¬H.IsInit e) W.ha (fun hi _ hl => ⟨hl, hi⟩) (fun hi hl => by rw [W.init_val hi hl, sm_eq]; rfl) ?_ ?_ ?_ ?_ ?_
  · rintro e ⟨hl, hi⟩
    obtain ⟨t, x, i, hc, ⟨-, v, D⟩ | ⟨b, -, -, -, -, -, D⟩⟩ := W.ptr_at hp hi hl
    · exact .read D.ev
    · exact .write D.ev
  · rintro e ⟨hl, hi⟩ hw
    obtain ⟨t, x, i, hc, ⟨-, v, D⟩ | ⟨b, -, -, -, -, -, D⟩⟩ := W.ptr_at hp hi hl
    · simp [Exec.Writes, acc?, D.ev, Op.writes] at hw
    · exact ⟨_, by simp [Exec.wv, acc?, D.ev]; rfl⟩
  · rintro a b ⟨hla, ha⟩ ⟨hlb, hb⟩ hw hne -
    obtain ⟨t, x, i, hc, ⟨-, v, D⟩ | ⟨b1, hw1, hl1, hk1, ⟨_, hx⟩, -, D⟩⟩ := W.ptr_at hp ha hla
    · simp [Exec.Writes, acc?, D.ev, Op.writes] at hw
    obtain ⟨u, x', i', hc', ⟨hk, v, D'⟩ | ⟨b2, hw2, hl2, hk2, -, -, D'⟩⟩ := W.ptr_at hp hb hlb
    · exact .inl ((W.gated D D' false (Fin.ext (hc.trans hc'.symm)) nofun nofun (by rw [hk1]; exact (by decide : 51 < 52)) (by rw [hk]; exact (by decide : 52 < 54)) rfl rfl).reach.cause hne (gen ha hla) (gen hb hlb))
    · exact (hne (W.put_one D D' (hc.trans hc'.symm) (hw1.trans hw2.symm) (hl1.trans hl2.symm) hx (hk1.trans hk2.symm))).elim
  · rintro e ⟨hl, hi⟩ hr
    right
    obtain ⟨t, x, i, hc, ⟨hk, v, D⟩ | ⟨b, -, -, -, -, -, D⟩⟩ := W.ptr_at hp hi hl
    · obtain ⟨u, x', i', b, a, -, -, -, -, -, -, Da, hpath⟩ := W.put_first D hk rfl hc
      have h1 : ¬H.IsInit a := not_init_own Da.ev
      have h2 : H.In a (sm c p) := by simp only [Exec.In, Exec.fp, Da.ev, Ev.fp]; exact mem_by.2 ⟨p, rfl, hp.1, hp.2⟩
      have hne : a ≠ e := by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this
      exact ⟨a, ⟨h2, h1⟩, by simp [Exec.Writes, acc?, Da.ev, Op.writes], h2, hne, hpath.reach.cause hne (gen h1 h2) (gen hi hl)⟩
    · simp [Exec.Reads, acc?, D.ev, Op.reads] at hr
  · intro _ e hr
    refine (hr.2.2.2 ?_).elim
    rw [hs.2]
    obtain ⟨t, x, i, hc, ⟨-, v, D⟩ | ⟨b, -, -, -, -, -, D⟩⟩ := W.ptr_at hp hr.not_init hr.2.1 <;> (rw [originCta, D.ev]; exact (W.cta_own D.ev).trans hc)

/-- **What a warp loads for Tensor Memory's address is 0.** -/
theorem ptr_zero (hs : Seen k d runs P ts t i x rc) (ha : x.act = .ptr) (ex : ∀ {y : Ev Loc}, (rc.own[0]?).bind (·[0]?) = some y → ∃ e, Do k d runs P ts H t x i 0 y e) : Zero rc := by
  obtain ⟨-, h1, h2⟩ := at_ptr (W.st hs) ha
  have hd := hs.is
  unfold Is at hd; rw [ha] at hd
  cases hd with
  | @ptr v =>
    obtain ⟨e, D⟩ := ex (y := .acc ⟨by_ t.1 ptrAt 4, .read .weak .ret v⟩) rfl
    obtain ⟨u, x', i', b, a, hw, h0, hu, hk, ⟨_, hx'⟩, hb, Da, hpath⟩ := W.put_first D (by unfold Entry.at_ Entry.key; rw [h1, h2]; simp) rfl rfl
    have hne : a ≠ e := by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this
    have hca := hpath.reach.cause hne (proxy_own Da.ev) (proxy_own D.ev)
    have hfp : H.fp e = by_ t.1 ptrAt 4 := by simp [Exec.fp, D.ev, Ev.fp]
    obtain ⟨n, hn, hm⟩ := num_of_write W.ha (by simp [Exec.Reads, acc?, D.ev, Op.reads]) hfp (32 * b) (fun w l hrf => by
      obtain ⟨hw', -, hwl, hel⟩ := W.ha.wf.rf_wf w l e hrf
      rw [Exec.In, hfp] at hel
      have hal : H.In a l := by simpa [Exec.In, Exec.fp, Da.ev, Ev.fp] using hel
      obtain ⟨p, rfl, hp⟩ := mem_by.1 hel
      have hi : ¬H.IsInit w := fun hi => W.ha.no_read_init hrf hi (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) hal (not_init_own Da.ev) hne hca
      obtain ⟨t1, x1, i1, hc1, ⟨-, v, D1⟩ | ⟨b1, hw1, hl1, hk1, -, -, D1⟩⟩ := W.ptr_at hp hi hwl
      · simp [Exec.Writes, acc?, D1.ev, Op.writes] at hw'
      · obtain rfl := W.put_one Da D1 (hu.trans hc1.symm) (hw.trans hw1.symm) (h0.trans hl1.symm) hx' (hk.trans hk1.symm)
        exact ⟨by simp [Exec.wv, acc?, Da.ev], by simp [Exec.fp, Da.ev, Ev.fp]⟩) (fun l hl => by obtain ⟨p, rfl, -⟩ := mem_by.1 hl; rw [(W.sp_sm _ _).1]; rfl)
    have hv : v = .num n := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hn
    subst hv
    have hlen : (by_ t.1 ptrAt 4).length = 4 := by simp [by_]
    rw [hlen] at hm
    intro st hst fp w hm'
    simp at hst; subst hst
    simp at hm'
    exact ⟨n, hm'.2, by rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hm]; exact hb⟩
end Play
end Lachesis.SparseScores.Pf

#print axioms Lachesis.SparseScores.Pf.Play.protect_meet
#print axioms Lachesis.SparseScores.Pf.Play.protect_bar
#print axioms Lachesis.SparseScores.Pf.Play.protect_ptr
#print axioms Lachesis.SparseScores.Pf.Play.ptr_zero
