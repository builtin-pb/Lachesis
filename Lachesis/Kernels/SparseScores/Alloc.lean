import Kernels.SparseScores.CellOrder
import Kernels.SparseScores.ByLoc
import Proofs.Kit.Allocator.History
import Proofs.Kit.RegisterRound

/-! # A block's allocator and its `setmaxnreg` rounds are used well -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded} {E : Type}

/-- **Who is at a block's allocator**: the lane that allocates, and the one that frees. -/
inductive Alo (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (e : E) : Prop
  | grant {t x i s b v} (D : Do k d runs P ts H t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩) e) (hx : x.act = .alloc s) (h0 : ln t = 0) (hc : t.1.val = c) (hf : (Cond.room 16).eval v = some true → v.fits b 16 = true)
  | free {t x i s v} (D : Do k d runs P ts H t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩) e) (hx : x.act = .dealloc s) (h0 : ln t = 0) (hc : t.1.val = c)

namespace Play
variable {pre runs : Thread k → List Rec} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' c g s s' b0 : Nat} {x x' : Entry} {e a b : E} {l : Loc} {v v' : Val}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Aloc" => Alo k d runs P ts H

/-- Who uses a word that is no byte, no cell and no meeting's. -/
theorem word_use (hi : ¬H.IsInit e) (hl : H.In e l) (h1 : ∀ c o, l ≠ sm c o) (h2 : ∀ c r q, l ≠ .cell c r q) (h3 : ∀ i o, l ≠ .heap i o) (h4 : ¬Fixed k l) (h5 : ∀ c w u m, l ≠ .meet c w u m) :
    ∃ t x i j b, Doo t x i j (.acc b) e ∧ Acc k t.1 (wp t) (ln t) x.m x.act j b ∧ b.fp = [l] := by
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · exact ⟨t, x, i, k1, b, ⟨⟨_, hs⟩, hev⟩, ha, ha.word hl' h1 h2 h3⟩
      · exact (h4 (h _ hl')).elim
      · subst h; exact (h5 _ _ _ _ (List.mem_singleton.1 hl')).elim
    | meet l' o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l' o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl'] at h; exact h5 _ _ _ _ h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    exfalso
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · rw [hw.fp] at hl'
      rcases hw.acc.place hl' with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact h1 _ _ h
      · exact h2 _ _ _ h
      · exact h3 _ _ h
    · rw [h] at hl'; exact h2 _ _ _ (List.mem_singleton.1 hl')

/-! ## The allocator -/

theorem alo_at (hi : ¬H.IsInit e) (hl : H.In e (.alloc c 1)) : Aloc c e := by
  obtain ⟨t, x, i, j, b, D, ha, hf⟩ := W.word_use hi hl (fun _ _ h => by rw [sm_eq] at h; cases h) nofun nofun (fun h => by rcases h.kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h) nofun
  have hm : Loc.alloc c 1 ∈ b.fp := by rw [hf]; exact List.mem_singleton_self _
  have nb {c' o n : Nat} (h : Loc.alloc c 1 ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  generalize hx : x.act = act at ha
  cases ha
  case grant h0 _ hg => cases hf; exact .grant D hx h0 rfl hg
  case free h0 => cases hf; exact .free D hx h0 rfl
  case cells | freeCells => obtain ⟨_, _, _, _, h⟩ := mem_cells.1 hm; cases h
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hm).elim
  case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg hm; cases h
  all_goals cases hf

theorem alo_mod (h : Aloc c e) : ¬H.IsInit e ∧ H.fp e = [.alloc c 1] ∧ H.Reads e ∧ H.obj e = true ∧ H.proxy e = .generic := by
  cases h with
  | grant D | free D => exact ⟨not_init_own D.ev, by simp [Exec.fp, D.ev, Ev.fp], by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj], proxy_own D.ev⟩

/-- The grant is one. -/
theorem word_grant_one {b1 b2 : Access Loc Empty .thread} (D : Doo t x i 2 (.acc b1) a) (hx : x.act = .alloc s) (h0 : ln t = 0) (hc : t.1.val = c) (D' : Doo u x' i' 2 (.acc b2) b) (hx' : x'.act = .alloc s') (h0' : ln u = 0) (hc' : u.1.val = c) : a = b := by
  obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
  have h1 := at_alloc (W.st hs) hx; have h2 := at_alloc (W.st hs') hx'
  obtain rfl := thr_ext (hc.trans hc'.symm) (h1.1.trans h2.1.symm) (h0.trans h0'.symm)
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [h1.2.1, h1.2.2, h2.2.1, h2.2.2])
  have hd := hs.is
  unfold Is at hd; rw [hx] at hd
  cases hd with
  | allocLane hl => exact (hl h0).elim
  | allocLead => exact W.only hs rfl e1 e2

/-- And so is the free. -/
theorem word_free_one (D : Doo t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩) a) (hx : x.act = .dealloc s) (h0 : ln t = 0) (hc : t.1.val = c) (D' : Doo u x' i' 2 (.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v'⟩) b) (hx' : x'.act = .dealloc s') (h0' : ln u = 0) (hc' : u.1.val = c) : a = b := by
  obtain ⟨⟨rc, hs⟩, h1⟩ := D; obtain ⟨⟨rc', hs'⟩, h2⟩ := D'
  have e1 := at_free (W.st hs) hx; have e2 := at_free (W.st hs') hx'
  obtain rfl := thr_ext (hc.trans hc'.symm) (e1.1.trans e2.1.symm) (h0.trans h0'.symm)
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [e1.2.1, e1.2.2, e2.2.1, e2.2.2])
  obtain ⟨m, m', b1, b2, b3⟩ := W.index_eq hs h1 h2
  refine b3 ?_
  have hcl : cells t.1 ≠ [Loc.alloc c 1] := fun h => by
    have : Loc.cell t.1 0 0 ∈ cells t.1 := mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩
    rw [h] at this; cases List.mem_singleton.1 this
  have hd := hs.is
  unfold Is at hd; rw [hx] at hd
  cases hd with
  | dealloc => rcases m with _ | _ | m <;> rcases m' with _ | _ | m' <;> simp [met, h0, hcl] at b1 b2 ⊢

/-- The grant comes before the free. -/
theorem alo_lt (D : Doo t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v'⟩) a) (hx : x.act = .alloc s) (D' : Doo u x' i' 2 (.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩) b) (hx' : x'.act = .dealloc s') (hc : t.1.val = u.1.val) : H.Cause a b ∧ a ≠ b := by
  have hne : a ≠ b := by
    rintro rfl
    obtain ⟨⟨_, hs⟩, e1⟩ := D; obtain ⟨⟨_, hs'⟩, e2⟩ := D'
    have := e1.symm.trans e2; simp only [Event.own.injEq] at this; obtain rfl := this.1
    have := (at_alloc (W.st hs) hx).1.symm.trans (at_free (W.st hs') hx').1; omega
  exact ⟨(W.grant_free D hx D' hx' rfl hc).cause hne (proxy_own D.ev) (proxy_own D'.ev), hne⟩

/-- **The grant is of all columns**, there being no other. -/
theorem grant_val (D : Doo t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) a) (hx : x.act = .alloc s) (h0 : ln t = 0) (hc : t.1.val = c) (hf : (Cond.room 16).eval v = some true → v.fits b0 16 = true) : v = .tmem [TmemState.init] ∧ b0 = 0 := by
  have hr := W.ha.read_initial (r := a) (v := .tmem [TmemState.init]) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) ⟨.alloc c 1, by simp [Exec.In, Exec.fp, D.ev, Ev.fp]⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain rfl : l = .alloc c 1 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      rw [W.init_val hy hl]; rfl)
    (fun {y l} hw hy hl hl' hne => by
      obtain rfl : l = .alloc c 1 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      cases W.alo_at hy hl with
      | grant D' hx' h0' hc' => exact (hne (W.word_grant_one D' hx' h0' hc' D hx h0 hc)).elim
      | free D' hx' h0' hc' => exact (W.alo_lt D hx D' hx' (hc.trans hc'.symm)).1)
  have hv : v = .tmem [TmemState.init] := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr
  subst hv
  refine ⟨rfl, ?_⟩
  have hf : TmemState.fits TmemState.init b0 16 = true := by simpa [Val.fits] using hf (by decide)
  unfold TmemState.fits at hf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  have h16 : allocUnits = 16 := rfl
  omega

/-- What the free finds: the grant. -/
theorem free_val (D : Doo t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩) b) (hx : x.act = .dealloc s) (h0 : ln t = 0) (hc : t.1.val = c) : v = .tmem [⟨TmemState.init.sizes.set 0 16, 16⟩] := by
  obtain ⟨u, hu, hu2⟩ := W.thread c 448 (by rw [← hc]; exact W.set.cta t) (by decide)
  have hw : wp u = 14 := by change u.2.val / 32 = 14; omega
  have hl : ln u = 0 := by change u.2.val % 32 = 0; omega
  -- the lane that allocates has come to barrier 0, and so has its grant
  obtain ⟨a, x1, i1, s1, b1, v1, Da, h1, hf⟩ : ∃ a x' i' s b0 v, Doo u x' i' 2 (.acc ⟨[.alloc c 1], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) a ∧ x'.act = .alloc s ∧ ((Cond.room 16).eval v = some true → v.fits b0 16 = true) := by
    obtain ⟨⟨_, hs⟩, -⟩ := id D
    have h3 := at_free (W.st hs) hx
    obtain ⟨x2, i2, y2, a2, -, -, -, -, -, h5, D2, -⟩ := W.gate (t := u) D false (Fin.ext (hu.trans hc.symm)) nofun nofun (by
      unfold Entry.at_ Entry.key bkey; rw [h3.2.1]; have : 1280 ≤ past k t.1 := by unfold past; omega
      simp; omega)
    obtain ⟨⟨_, hs2⟩, e2⟩ := D2
    obtain ⟨i3, r3, hlt, hs3⟩ := W.past_ hs2 (x' := ⟨0, 51, 2, .alloc 114⟩) (by unfold plan prog start; rw [hw]; simp) (by change _ < x2.at_ k u.1; rw [h5]; simp [Entry.key, bkey])
    obtain ⟨b0, v, h6, h7⟩ : ∃ b0 v, (r3.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.alloc u.1 1], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) ∧ ((Cond.room 16).eval v = some true → v.fits b0 16 = true) := by
      have hd := hs3.is
      unfold Is at hd
      cases hd with
      | allocLane h => exact (h hl).elim
      | allocLead _ _ hf => exact ⟨_, _, rfl, hf⟩
    obtain ⟨a, ha⟩ := W.there hs3 e2 (.inl hlt) h6
    rw [hu] at ha
    exact ⟨a, _, i3, _, b0, v, ⟨⟨_, hs3⟩, ha⟩, rfl, h7⟩
  obtain ⟨rfl, rfl⟩ := W.grant_val Da h1 hl hu hf
  have hwv : H.wv a = .tmem [⟨TmemState.init.sizes.set 0 16, 16⟩] := by simp only [Exec.wv, acc?, Da.ev]; rfl
  obtain ⟨hca, hne⟩ := W.alo_lt Da h1 D hx (hu.trans hc.symm)
  have hr := W.ha.read_last (r := b) (x := a) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) (not_init_own Da.ev) (by simp [Exec.fp, D.ev, Da.ev, Ev.fp]) (.inl ⟨by rw [hwv]; rfl, by simp [Exec.fp, D.ev, Ev.fp]⟩) hne hca
    (fun {y l} hw hy hl' hl'' hyb hya => by
      obtain rfl : l = .alloc c 1 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl''
      cases W.alo_at hy hl' with
      | grant D' hx' h0' hc' => exact (hya (W.word_grant_one D' hx' h0' hc' Da h1 hl hu)).elim
      | free D' hx' h0' hc' => exact (hyb (W.word_free_one D' hx' h0' hc' D hx h0 hc)).elim)
  rw [hwv] at hr
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

variable (hX : (k.prog d).Executes runs H) (hL : (k.prog d).Complete runs → Done k d runs F' z)
include hX hL

/-- **A block's allocator is used well.** -/
theorem protect_alloc : H.Protected' (.alloc c 1) ((k.prog d).Complete runs) := by
  refine .resource (by obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he; rw [hsp]; rfl) (fun _ hi hl => ?_) (fun _ _ hi hj hl hl' => ?_) (fun {e} hi hl op hop => ?_) (fun hd a hw hi hl hlast => ?_)
  · have := W.alo_mod (W.alo_at hi hl); exact ⟨this.2.2.1, this.2.2.2.1⟩
  · have h1 := W.alo_mod (W.alo_at hi hl); have h2 := W.alo_mod (W.alo_at hj hl')
    exact .inr ⟨h1.2.2.2.1, h2.2.2.2.1, fun l => by simp [Exec.In, h1.2.1, h2.2.1]⟩
  · cases W.alo_at hi hl with
    | grant D hx h0 hc hf =>
      obtain ⟨rfl, rfl⟩ := W.grant_val D hx h0 hc hf
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    | free D hx h0 hc =>
      obtain rfl := W.free_val D hx h0 hc
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
  · cases W.alo_at hi hl with
    | @grant t x i s b0 v D hx h0 hc hf =>
      -- the free comes after it
      exfalso
      obtain ⟨u, hu, hu2⟩ := W.thread c 0 (by rw [← hc]; exact W.set.cta t) (by decide)
      have hwu : wp u = 0 := by change u.2.val / 32 = 0; omega
      have hlu : ln u = 0 := by change u.2.val % 32 = 0; omega
      obtain ⟨i2, r2, hs2⟩ := W.seen_all (hL hd) hX (t := u) (x := ⟨2, 1, 4 + 16 * Pf.pre k u.1 (its k u.1) + 1, .dealloc 1845⟩) (by unfold plan prog fin0; rw [hwu]; simp)
      obtain ⟨v0, h3⟩ : ∃ v, (r2.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.alloc u.1 1], .rmw .weak (.dealloc 0 0 16) none v⟩) := by
        have hd := hs2.is
        unfold Is at hd
        cases hd; rw [ite_eq_left hlu]; exact ⟨_, rfl⟩
      obtain ⟨f, Df⟩ := W.do_ hX hs2 h3
      rw [hu] at Df
      obtain ⟨hca, hne⟩ := W.alo_lt D hx Df rfl (hc.trans hu.symm)
      exact hlast f (W.ha.co_of_cause hw (by simp [Exec.Writes, acc?, Df.ev, Op.writes]) ⟨.alloc c 1, hl, by simp [Exec.In, Exec.fp, Df.ev, Ev.fp]⟩ hne hca)
    | free D hx h0 hc =>
      obtain rfl := W.free_val D hx h0 hc
      simp only [Exec.wv, acc?, D.ev]; rfl

/-! ## The rounds of `setmaxnreg` -/

omit hX hL in
/-- An access of a warpgroup's word is a lane's one `setmaxnreg`. -/
theorem wg_at (hi : ¬H.IsInit e) (hl : H.In e (.wg c g)) : ∃ t x i v, Doo t x i 2 (.acc ⟨[.wg c g], .rmw .weak (.wg (if 3 ≤ g then 118 else 797) (32 * (wp t % 4) + ln t) (2 ^ 128 - 1)) none v⟩) e ∧ t.1.val = c ∧ wp t / 4 = g ∧ x.ph = 0 ∧ x.n = 53 ∧ ∃ s, x.act = .regs s := by
  obtain ⟨t, x, i, j, b, D, ha, hf⟩ := W.word_use hi hl (fun _ _ h => by rw [sm_eq] at h; cases h) nofun nofun (fun h => by rcases h.kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h) nofun
  have hm : Loc.wg c g ∈ b.fp := by rw [hf]; exact List.mem_singleton_self _
  have nb {c' o n : Nat} (h : Loc.wg c g ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  generalize hx : x.act = act at ha
  cases ha
  case regs p v =>
    cases hf
    obtain ⟨⟨_, hs⟩, -⟩ := id D
    have hr : x.ph = 0 ∧ x.n = 53 ∧ p = if 12 ≤ wp t then 118 else 797 := by
      cases W.st hs <;> try elsewhere hx
      case start h => unfold BS at h; rw [hx] at h; exact h
    obtain ⟨h1, h2, rfl⟩ := hr
    have h3 : (if 12 ≤ wp t then 118 else 797) = if 3 ≤ wp t / 4 then 118 else 797 := by split <;> split <;> first | rfl | omega
    rw [h3] at D
    exact ⟨t, x, i, v, D, rfl, rfl, h1, h2, _, hx⟩
  case cells | freeCells => obtain ⟨_, _, _, _, h⟩ := mem_cells.1 hm; cases h
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hm).elim
  case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg hm; cases h
  all_goals cases hf

/-- **A warpgroup's word is used well.** -/
theorem protect_wg : H.Protected' (.wg c g) ((k.prog d).Complete runs) := by
  classical
  have hfin : Set.Finite {e | ¬H.IsInit e ∧ H.Writes e ∧ H.In e (.wg c g)} := W.he.finite_noninitial.subset fun e h => h.1
  have hA : ∀ e, e ∈ hfin.toFinset ↔ ¬H.IsInit e ∧ H.Writes e ∧ H.In e (.wg c g) := fun e => by simp
  let bit : E → Nat := fun e => match H.ev e with | .own _ _ _ (.acc ⟨_, .rmw _ (.wg _ b _) _ _⟩) => b | _ => 0
  have hbit {e : E} {t : Thread k} {r : Thread k × Nat} {j s b m : Nat} {fp : Fp} {v : Val} (h : H.ev e = .own t r j (.acc ⟨fp, .rmw .weak (.wg s b m) none v⟩)) : bit e = b := by simp only [bit, h]
  have hmask : ∀ b, (2 ^ 128 - 1).testBit b = decide (b < 128) := fun b => Nat.testBit_two_pow_sub_one ..
  have hl32 (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨h1, h2⟩ := register_round W.ha (l := .wg c g) (A := hfin.toFinset) (site := if 3 ≤ g then 118 else 797) (mask := 2 ^ 128 - 1) (bit := bit)
    (fun w hi hl => by rw [W.init_val hi hl]; rfl)
    (fun w hw hl => by by_cases hi : H.IsInit w <;> [exact .inl hi; exact .inr ((hA w).2 ⟨hi, hw, hl⟩)])
    (fun a ha => by
      obtain ⟨hi, hw, hl⟩ := (hA a).1 ha
      obtain ⟨t, x, i, v, D, -⟩ := W.wg_at hi hl
      rw [hbit D.ev]; exact ⟨t, _, _, v, D.ev⟩)
    (fun a ha => by
      obtain ⟨hi, hw, hl⟩ := (hA a).1 ha
      obtain ⟨t, x, i, v, D, -⟩ := W.wg_at hi hl
      rw [hbit D.ev, hmask]; have := hl32 t; simp; omega)
    (fun a ha a' ha' e => by
      obtain ⟨hi, hw, hl⟩ := (hA a).1 ha
      obtain ⟨hi', hw', hl'⟩ := (hA a').1 ha'
      obtain ⟨t, x, i, v, D, hct, hgt, hp, hn, s, hx⟩ := W.wg_at hi hl
      obtain ⟨t', x', i', v', D', hct', hgt', hp', hn', -⟩ := W.wg_at hi' hl'
      rw [hbit D.ev, hbit D'.ev] at e
      have b1 := hl32 t; have b2 := hl32 t'
      obtain rfl : t' = t := thr_ext (hct'.trans hct.symm) (by omega) (by omega)
      obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
      obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hp, hn, hp', hn'])
      have hd := hs.is
      unfold Is at hd; rw [hx] at hd; cases hd
      exact W.only hs rfl e1 e2)
  have mode {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.wg c g)) : H.Reads e ∧ H.Writes e ∧ H.obj e = true ∧ H.fp e = [.wg c g] := by
    obtain ⟨t, x, i, v, D, -⟩ := W.wg_at hi hl
    exact ⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp [Exec.Writes, acc?, D.ev, Op.writes], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj], by simp [Exec.fp, D.ev, Ev.fp]⟩
  refine .resource (by obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he; rw [hsp]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.2.1⟩) (fun _ _ hi hj hl hl' => .inr ⟨(mode hi hl).2.2.1, (mode hj hl').2.2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2.2, (mode hj hl').2.2.2]⟩)
    (fun {e} hi hl op hop => h1 e ((hA e).2 ⟨hi, (mode hi hl).2.1, hl⟩) op hop) fun hd a hw hi hl hlast => ?_
  -- every lane of the group has come
  rw [h2 (fun b hb => ?_) a ((hA a).2 ⟨hi, hw, hl⟩) hlast]; · rfl
  rw [hmask, decide_eq_true_eq] at hb
  obtain ⟨t0, x0, i0, v0, D0, hc0, hg0, -⟩ := W.wg_at hi hl
  have hw0 := W.wp_lt t0
  obtain ⟨t, ht1, ht2⟩ := W.thread c (128 * g + b) (by rw [← hc0]; exact W.set.cta t0) (by omega)
  have hwt : wp t = (128 * g + b) / 32 := by change t.2.val / 32 = _; rw [ht2]
  have hlt : ln t = (128 * g + b) % 32 := by change t.2.val % 32 = _; rw [ht2]
  obtain ⟨i, r, hs⟩ := W.seen_all (hL hd) hX (t := t) (x := ⟨0, 53, if wp t = 13 ∨ wp t = 14 then 4 else 3, .regs (if 12 ≤ wp t then 118 else 797)⟩) (by unfold plan prog start; simp)
  obtain ⟨p, v, hv⟩ : ∃ p v, (r.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.wg t.1 (wp t / 4)], .rmw .weak (.wg p (32 * (wp t % 4) + ln t) (2 ^ 128 - 1)) none v⟩) := by
    have hd := hs.is
    unfold Is at hd; cases hd; exact ⟨_, _, rfl⟩
  obtain ⟨f, Df⟩ := W.do_ hX hs hv
  refine ⟨f, (hA f).2 ⟨not_init_own Df.ev, by simp [Exec.Writes, acc?, Df.ev, Op.writes], ?_⟩, ?_⟩
  · simp only [Exec.In, Exec.fp, Df.ev, Ev.fp, List.mem_singleton]; rw [ht1, show wp t / 4 = g by omega]
  · rw [hbit Df.ev]; omega
end Play
end Lachesis.SparseScores.Pf
