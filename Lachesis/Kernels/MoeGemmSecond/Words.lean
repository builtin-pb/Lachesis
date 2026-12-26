import Proofs.Kit.Warp.Protect
import Kernels.MoeGemmSecond.Single
import Proofs.Kit.Allocator.History
import Proofs.Kit.Loops

/-! # The allocators, and the word by which a pair hands an address on -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
/-- What is done to a pair's allocators: the first block's grant in both, each block's free, and a wait for the other's. -/
inductive Alo (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (L : Nat) (e : E) : Prop
  | grant {t x i q v b} (D : Do k d runs P ts H t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩) e) (hq : x.act = .alloc q) (h0 : ln t = 0) (hc : t.1.val = L) (hf : (Cond.room 16).eval v = some true → v.fits b 16 = true)
  | free {t x i q v} (D : Do k d runs P ts H t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (t.1.val % 2) 0 16) none v⟩) e) (hq : x.act = .dealloc q) (h0 : ln t = 0) (hc : ld t.1 = L)
  | peer {t x i j q v} (D : Do k d runs P ts H t x i j (.acc ⟨[.alloc L 2], .read .weak (.wait (.freed (1 - t.1.val % 2) 0 16)) v⟩) e) (hq : x.act = .dealloc q)

/-- A pair's allocators, each with all its columns taken or none. -/
def both (a b : Bool) : Val :=
  let f (x : Bool) : TmemState := bif x then ⟨TmemState.init.sizes.set 0 16, 16⟩ else .init
  .tmem [f a, f b]

variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g β κ κ' : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- A word's accesses are actions' own. -/
theorem word_at (h1 : ∀ c o, l ≠ sm c o) (h2 : ∀ c r q, l ≠ .cell c r q) (h3 : ∀ i o, l ≠ .heap i o) (h4 : ∀ n j, l ≠ .byte n none j) (h5 : ∀ c w μ m, l ≠ .meet c w μ m) (hi : ¬H.IsInit e) (hl : H.In e l) :
    ∃ (t : Thread k) (x : Entry) (i j : Nat) (b : Access Loc Empty .thread), Doo t x i j (.acc b) e ∧ Acc t.1 (wp t) (ln t) x.m x.act j b ∧ b.fp = [l] ∧ ∃ (r : Rec) (m : Nat), Seen k d runs P ts t i x r ∧ (r.own[j]?).bind (·[m]?) = some (Ev.acc b) := by
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · exact ⟨t, x, i, k1, b, ⟨⟨_, hs⟩, hev⟩, ha, ha.word hl' h1 h2, r, j, hs, hj⟩
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact (h4 _ _ h).elim
        · exact (h3 _ _ h).elim
      · subst h; exact (h5 _ _ _ _ (List.mem_singleton.1 hl')).elim
    | meet l' o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l' o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      exact h5 _ _ _ _ ((List.mem_singleton.1 hl').trans h)
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    exfalso
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · rw [hw.fp] at hl'
      rcases hw.acc.place hl' with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
      · exact h1 _ _ h
      · exact h2 _ _ _ h
      · exact h3 _ _ h
    · rw [h] at hl'; exact h2 _ _ _ (List.mem_singleton.1 hl')

omit W in
theorem by_ne {c o n : Nat} (hn : 0 < n) (h1 : ∀ c o, l ≠ sm c o) : by_ c o n ≠ [l] := fun h => by
  have : sm c o ∈ by_ c o n := mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
  rw [h] at this; exact h1 _ _ (List.mem_singleton.1 this).symm
omit W in
theorem cells_ne {c : Nat} (h2 : ∀ c r q, l ≠ .cell c r q) : cells c ≠ [l] := fun h => by
  have : Loc.cell c 0 0 ∈ cells c := mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩
  rw [h] at this; exact h2 _ _ _ (List.mem_singleton.1 this).symm
omit W in
theorem cells_ne2 {c c' : Nat} (h2 : ∀ c r q, l ≠ .cell c r q) : cells c ++ cells c' ≠ [l] := fun h => by
  have : Loc.cell c 0 0 ∈ cells c ++ cells c' := List.mem_append_left _ (mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩)
  rw [h] at this; exact h2 _ _ _ (List.mem_singleton.1 this).symm

/-- A wait on that word that is over has read a number, as it asked. -/
theorem hand_num {L q : Nat} {r : Thread k × Nat} {s : Strength Rd} {c : Cmp} {v : Val} (hev : H.ev e = .own t r q (.acc ⟨[.hand L], .read s (.wait (.cmp c 8 false 0 false)) v⟩)) : ∃ n, v = .num n ∧ c.on 8 false n 0 = true := by
  have h := W.ha.waitsSatisfied e ⟨.thread, .read s (.wait (.cmp c 8 false 0 false)) v⟩ (by simp [acc?, hev, Op.mapR]) rfl
  cases v with
  | num n => exact ⟨n, rfl, by simpa [Op.answers, Cond.eval_cmp] using h⟩
  | _ => simp [Op.answers, Cond.cmp, Cond.eval] at h

/-- What is done to the word that a pair hands an address on by. -/
theorem hand_at {L : Nat} (hi : ¬H.IsInit e) (hl : H.In e (.hand L)) : ∃ t x i q j n, x.act = .alloc q ∧ 1 < j ∧ ln t = 0 ∧ ld t.1 = L ∧
    ((∃ c, Doo t x i j (.acc ⟨[.hand L], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (.num n)⟩) e) ∨ Doo t x i j (.acc ⟨[.hand L], .write (.strong .relaxed .cluster) n⟩) e) := by
  have h1 : ∀ c o, Loc.hand L ≠ sm c o := fun c o h => by rw [sm_eq] at h; cases h
  have h2 : ∀ c r q, Loc.hand L ≠ .cell c r q := nofun
  obtain ⟨t, x, i, j, b, D, ha, hf, -⟩ := W.word_at h1 h2 nofun nofun nofun hi hl
  generalize hx : x.act = a at ha
  cases ha <;> simp only at hf
  case handW q c v h0 hn hj => cases hf; obtain ⟨n, rfl, -⟩ := W.hand_num D.ev; exact ⟨t, x, i, _, j, n, hx, hj, h0, rfl, .inl ⟨_, D⟩⟩
  case handP q n h0 hn hb hj => cases hf; exact ⟨t, x, i, _, j, n, hx, hj, h0, rfl, .inr D⟩
  case mat hf' => obtain ⟨_, _, _, _, e⟩ := mem_stFps hf'; subst e; exact (by_ne (by decide) h1 hf).elim
  case cells => exact (cells_ne2 h2 hf).elim
  case freeCells => exact (cells_ne h2 hf).elim
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (by_ne (by decide) h1 hf).elim
  all_goals cases hf

variable {done : Prop} (hX : (k.prog d).Executes runs H) (hL : done → Done k d runs F' z)

include hX hL in
theorem protect_hand (L : Nat) : H.Protected (.hand L) done := by
  have hsp : H.space (.hand L) = .shared := by rw [(W.space_ _).1]; rfl
  have num {a : E} (hi : ¬H.IsInit a) (hl : H.In a (.hand L)) (hw : H.Writes a) : ∃ n, H.wv a = .num n := by
    obtain ⟨t, x, i, q, j, n, -, -, -, -, ⟨_, D⟩ | D⟩ := W.hand_at hi hl
    · simp [Exec.Writes, acc?, D.ev, Op.writes] at hw
    · exact ⟨n, by simp [Exec.wv, acc?, D.ev]⟩
  have num' {a : E} (hl : H.In a (.hand L)) (hw : H.Writes a) : ∃ n, H.wv a = .num n := by
    by_cases hi : H.IsInit a
    · exact ⟨0, by rw [W.init_val hi hl]; rfl⟩
    · exact num hi hl hw
  refine ⟨fun hne hw hm hi hi' hl hl' hu => .inl ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rename_i a b
    obtain ⟨t, x, i, q, j, n, -, -, -, h1, h⟩ := W.hand_at hi hl
    obtain ⟨t', x', i', q', j', n', -, -, -, h1', h'⟩ := W.hand_at hi' hl'
    have sc {a b : E} {t t' : Thread k} {r r' : Thread k × Nat} {j j' : Nat} {y y' : Op Empty .thread} (h : H.ev a = .own t r j (.acc ⟨[.hand L], y⟩)) (h' : H.ev b = .own t' r' j' (.acc ⟨[.hand L], y'⟩)) (hc : ld t.1 = ld t'.1) (hy : y.scope? = some .cluster) : H.ScopeIncludes a b := by
      obtain ⟨_, _, _, rfl, -, -⟩ := W.he.own_at h
      obtain ⟨_, _, _, rfl, -, -⟩ := W.he.own_at h'
      simp [ScopeIncludes, scope?, acc?, h, hy, W.clu_own h, W.clu_own h', hc]
    have hc := h1.trans h1'.symm
    rcases h with ⟨_, D⟩ | D <;> rcases h' with ⟨_, D'⟩ | D' <;> exact .inl (.of_acc D.ev D'.ev (.inr ⟨sc D.ev D'.ev hc (by simp [Op.scope?]), sc D'.ev D.ev hc.symm (by simp [Op.scope?])⟩))
  · intro r w _ _ _ _ hw hl; exact .inl (num' hl hw)
  · intro _ e hi _ hl op hop
    obtain ⟨t, x, i, q, j, n, -, -, -, -, ⟨_, D⟩ | D⟩ := W.hand_at hi hl <;> simp [acc?, D.ev, Op.mapR] at hop <;> subst hop
    · rfl
    · rfl
  · intro a b hc _ ho _ _ hl _
    obtain ⟨n, hn⟩ := num' hl (W.ha.wf.co_wf _ _ hc).1
    rw [hn] at ho; cases ho
  · intro _ e _ _ _ _; rw [hsp]; exact nofun
  · intro hd e hr
    rw [(W.space_ _).2]
    obtain ⟨t, x, i, q, j, n, hq, hj, -, hL', h⟩ := W.hand_at hr.not_init hr.2.1
    obtain ⟨b1, D⟩ : ∃ b1, Doo t x i j (.acc b1) e := by rcases h with ⟨_, D⟩ | D <;> exact ⟨_, D⟩
    obtain ⟨⟨r, hs⟩, -⟩ := id D
    have h3 := at_alloc (stands _ _ _ _ hs.mem) hq
    have h4 := W.set.cta t
    have h5 : x.at_ k t.1 = 3 := by unfold Entry.at_ Entry.key; rw [h3.2.1, h3.2.2]; omega
    have h6 := W.past_big (k := k) (d := d) t.1
    refine W.life (hL hd) hX (c := L) (by rw [← hL', ld_idem]) (by unfold ld at hL'; omega) D (by omega) (.inl rfl) fun u x' i' w b hu Db => ?_
    exact W.last_own Db D (by omega) (by rw [hu, ← hL', ld_idem])
  · intro _ _ a hw hi hl _
    obtain ⟨n, hn⟩ := num hi hl hw
    rw [hn]; rfl

/-! ## The allocators -/

theorem alo_at {L : Nat} (hi : ¬H.IsInit e) (hl : H.In e (.alloc L 2)) : Alo k d runs P ts H L e := by
  have h1 : ∀ c' o, Loc.alloc L 2 ≠ sm c' o := fun c o h => by rw [sm_eq] at h; cases h
  have h2 : ∀ c' r q, Loc.alloc L 2 ≠ .cell c' r q := nofun
  obtain ⟨t, x, i, j, b, D, ha, hf, -⟩ := W.word_at h1 h2 nofun nofun nofun hi hl
  generalize hx : x.act = a at ha
  cases ha <;> simp only at hf
  case grant q v b h0 hc2 hb hfit => cases hf; exact .grant D hx h0 (by unfold ld; omega) hfit
  case free q v h0 => cases hf; exact .free D hx h0 rfl
  case peer q v hj => cases hf; exact .peer D hx
  case mat hf' => obtain ⟨_, _, _, _, e⟩ := mem_stFps hf'; subst e; exact (by_ne (by decide) h1 hf).elim
  case cells => exact (cells_ne2 h2 hf).elim
  case freeCells => exact (cells_ne h2 hf).elim
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (by_ne (by decide) h1 hf).elim
  all_goals cases hf

/-- An ordinary event before a free comes before it. -/
theorem to_free {b1 : Access Loc Empty .thread} (D : Doo t x i j y a) (D' : Doo t x' i' j' (.acc b1) b) (hy : tcEv y = false) (hy' : tcEv (.acc b1) = true) (h : i < i') : H.BasePath a b := by
  refine CausalPo.base ⟨W.po D.ev D'.ev (.inl h), not_allocator (D.tc.trans hy), .inr (.inr (.inr ?_))⟩
  simp [Exec.allocator, D'.tc, hy', acc?, D'.ev]

theorem free_past {q : Nat} (D : Doo t x i j y e) (hq : x.act = .dealloc q) : wp t = 0 ∧ x.at_ k t.1 = 2 * past k t.1 + 2 := by
  obtain ⟨⟨r, hs⟩, -⟩ := id D
  obtain ⟨h1, h2, h3⟩ := at_free (stands _ _ _ _ hs.mem) hq
  exact ⟨h1, by unfold Entry.at_ Entry.key; rw [h2, h3]⟩
theorem grant_past {q : Nat} (D : Doo t x i j y e) (hq : x.act = .alloc q) : wp t = 2 ∧ x.at_ k t.1 = 3 := by
  obtain ⟨⟨r, hs⟩, -⟩ := id D
  obtain ⟨h1, h2, h3⟩ := at_alloc (stands _ _ _ _ hs.mem) hq
  exact ⟨h1, by unfold Entry.at_ Entry.key; rw [h2, h3]; omega⟩

/-- What is done before the last meeting comes before a free. -/
theorem free_last {q : Nat} {b1 : Access Loc Empty .thread} (D' : Doo t x' i' j' (.acc b1) b) (hq : x'.act = .dealloc q) (hy' : tcEv (.acc b1) = true) : ∃ yb ib w b0, Doo t yb ib 2 (metW (ld t.1) 2 w) b0 ∧ H.BasePath b0 b := by
  obtain ⟨yb, ib, w, b0, hib, -, Db⟩ := W.meet_wait D' (n := 2) (by decide) (by rw [(W.free_past D' hq).2]; simp [meetAt])
  exact ⟨yb, ib, w, b0, Db, W.to_free Db D' rfl hy' hib⟩

theorem grant_free {q q' : Nat} {b1 b2 : Access Loc Empty .thread} (D : Doo t x i j (.acc b1) a) (hq : x.act = .alloc q) (D' : Doo u x' i' j' (.acc b2) b) (hq' : x'.act = .dealloc q') (hy' : tcEv (.acc b2) = true) (hc : ld t.1 = ld u.1) : H.BaseCause a b := by
  obtain ⟨yb, ib, w, b0, Db, hp⟩ := W.free_last D' hq' hy'
  have := W.past_big (k := k) (d := d) t.1
  exact (W.last_own Db D (by rw [(W.grant_past D hq).2]; omega) hc).path hp

theorem alo_mod {L : Nat} (h : Alo k d runs P ts H L e) : ¬H.IsInit e ∧ H.fp e = [.alloc L 2] ∧ H.Reads e ∧ H.obj e = true ∧ H.proxy e = .generic := by
  have key {t : Thread k} {x : Entry} {i j : Nat} {op : Op Empty .thread} (D : Doo t x i j (.acc ⟨[.alloc L 2], op⟩) e) (h1 : op.reads = true) (h2 : op.obj = true) (h3 : ∀ v, op ≠ .nc v) : ¬H.IsInit e ∧ H.fp e = [.alloc L 2] ∧ H.Reads e ∧ H.obj e = true ∧ H.proxy e = .generic :=
    ⟨not_init_own D.ev, by simp [Exec.fp, D.ev, Ev.fp], by simpa [Exec.Reads, acc?, D.ev] using h1, by simpa [Exec.obj, acc?, D.ev] using h2, proxy_own D.ev fun _ v h => h3 v (by cases h; rfl)⟩
  cases h with
  | grant D => exact key D rfl rfl nofun
  | free D => exact key D rfl rfl nofun
  | peer D => exact key D rfl rfl nofun

/-- One event of an action's record reads and writes the allocators. -/
theorem alo_one {L : Nat} {op op' : Op Empty .thread} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], op⟩) a) (D' : Doo t x' i' 2 (.acc ⟨[.alloc L 2], op'⟩) b) (h : x.at_ k t.1 = x'.at_ k t.1) (hq : (∃ q, x.act = .alloc q) ∨ ∃ q, x.act = .dealloc q) : a = b := by
  obtain ⟨⟨r, hs⟩, h1⟩ := D; obtain ⟨⟨r', hs'⟩, h2⟩ := D'
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' h
  obtain ⟨m, m', b1, b2, b3⟩ := W.index_eq hs h1 h2
  rcases hq with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact W.only hs (W.alloc_single hs hq b1 (by decide)) h1 h2
  · refine b3 ?_
    have hd := hs.is
    unfold Is at hd; rw [hq] at hd
    cases hd with
    | @dealloc _ _ _ _ _ blk =>
      by_cases h0 : ln t = 0 <;> cases blk <;> rcases m with _ | _ | m <;> rcases m' with _ | _ | m' <;> simp [met, h0, cells_ne] at b1 b2 ⊢

theorem free_one {L q q' : Nat} {op op' : Op Empty .thread} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], op⟩) a) (hq : x.act = .dealloc q) (h0 : ln t = 0) (D' : Doo u x' i' 2 (.acc ⟨[.alloc L 2], op'⟩) b) (hq' : x'.act = .dealloc q') (h0' : ln u = 0) (hc : t.1.val = u.1.val) : a = b := by
  have e1 := W.free_past D hq; have e2 := W.free_past D' hq'
  obtain rfl : t = u := thr_ext hc (e1.1.trans e2.1.symm) (h0.trans h0'.symm)
  exact W.alo_one D D' (e1.2.trans e2.2.symm) (.inr ⟨q, hq⟩)

/-- The pair's grant comes first of all that writes its allocators. -/
theorem grant_first {L q : Nat} {v : Val} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.alloc n 16) (some (.wait (.room 16))) v⟩) a) (hq : x.act = .alloc q) (h0 : ln t = 0) (hc : t.1.val = L) (hb : Alo k d runs P ts H L b) (hw : H.Writes b) (hne : b ≠ a) : H.Cause a b := by
  have ga : H.proxy a = .generic := proxy_own D.ev
  obtain ⟨-, -, -, -, gb⟩ := W.alo_mod hb
  cases hb with
  | peer D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
  | free D' hq' h0' hc' => exact (W.grant_free D hq D' hq' rfl (by rw [hc', hc, ← hc', ld_idem])).cause hne.symm ga gb
  | grant D' hq' h0' hc' =>
    obtain rfl := W.alloc_lane D D' hq hq' (hc.trans hc'.symm) h0 h0'
    exact (hne (W.alo_one D' D ((W.grant_past D' hq').2.trans (W.grant_past D hq).2.symm) (.inl ⟨_, hq'⟩))).elim

/-- **The grant finds nothing taken**, and so is at 0. -/
theorem grant_val {L q : Nat} {v : Val} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.alloc n 16) (some (.wait (.room 16))) v⟩) a) (hq : x.act = .alloc q) (h0 : ln t = 0) (hc : t.1.val = L) (hf : (Cond.room 16).eval v = some true → v.fits n 16 = true) : v = both false false ∧ n = 0 := by
  have hr := W.ha.read_initial (r := a) (v := both false false) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) ⟨.alloc L 2, by simp [Exec.In, Exec.fp, D.ev, Ev.fp]⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain rfl : l = .alloc L 2 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      rw [W.init_val hy hl]; rfl)
    (fun {y l} hw hy hl hl' hne => by
      obtain rfl : l = .alloc L 2 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      exact W.grant_first D hq h0 hc (W.alo_at hy hl) hw hne)
  have hv : v = both false false := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr
  subst hv
  refine ⟨rfl, ?_⟩
  have hf := hf (by decide)
  simp only [both, Val.fits, cond_false, List.all_cons, Bool.and_eq_true, TmemState.fits, beq_iff_eq, decide_eq_true_eq] at hf
  have h16 : allocUnits = 16 := rfl
  omega

theorem grant_wv {L q : Nat} {v : Val} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.alloc n 16) (some (.wait (.room 16))) v⟩) a) (hq : x.act = .alloc q) (h0 : ln t = 0) (hc : t.1.val = L) (hf : (Cond.room 16).eval v = some true → v.fits n 16 = true) : H.wv a = both true true := by
  obtain ⟨rfl, rfl⟩ := W.grant_val D hq h0 hc hf
  simp only [Exec.wv, acc?, D.ev]; rfl

/-- A free's grant came before. -/
theorem free_grant {L q : Nat} {op : Op Empty .thread} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], op⟩) b) (hq : x.act = .dealloc q) (hc : ld t.1 = L) :
    ∃ (a : E) (u : Thread k) (x' : Entry) (i' n q' : Nat) (v' : Val), Doo u x' i' 2 (.acc ⟨[.alloc L 2], .rmw .weak (.alloc n 16) (some (.wait (.room 16))) v'⟩) a ∧ x'.act = .alloc q' ∧ ln u = 0 ∧ u.1.val = L ∧ ((Cond.room 16).eval v' = some true → v'.fits n 16 = true) := by
  obtain ⟨yb, ib, w, b1, hib, hk, Db⟩ := W.meet_wait D (n := 1) (by decide) (by rw [(W.free_past D hq).2]; simp [meetAt]; have := W.past_big (k := k) (d := d) t.1; omega)
  obtain ⟨u, hu1, hu2⟩ := W.thread L 64 (by rw [← hc]; have := W.set.cta t; unfold ld; omega) (by decide)
  have hw : wp u = 2 := by change u.2.val / 32 = 2; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) (u := u) (by rw [hu1, ← hc, ld_idem])
  obtain ⟨⟨_, hsa⟩, hea⟩ := Da
  obtain ⟨i', r, hlt, hs⟩ := W.past_ hsa (x' := ⟨0, 3, 3, .alloc 125⟩) (by unfold plan prog start; rw [hw]; simp) (by
    simp [meetAt] at hka; unfold Entry.key; simp only; unfold Entry.at_ Entry.key at hka; omega)
  have hd := hs.is
  unfold Is at hd
  obtain ⟨n, v0, h2, hf⟩ : ∃ n v0, r.own[2]? = some [Ev.acc ⟨[Loc.alloc L 2], .rmw .weak (.alloc n 16) (some (.wait (.room 16))) v0⟩] ∧ ((Cond.room 16).eval v0 = some true → v0.fits n 16 = true) := by
    cases hd with
    | allocLane hl => exact (hl h0).elim
    | allocEven _ _ _ hf => exact ⟨_, _, by rw [← hu1, show pairAlloc u.1 = .alloc u.1 2 by unfold pairAlloc; rw [hu1, ← hc, ld_idem]]; rfl, hf⟩
    | allocOdd _ hc => rw [hu1] at hc; unfold ld at *; omega
  obtain ⟨a, Da⟩ := (W.there hs hea (.inl hlt) (k1 := 2) (j1 := 0) (by rw [h2]; rfl)).imp fun _ h => (⟨⟨_, hs⟩, h⟩ : Doo u _ i' 2 _ _)
  exact ⟨a, u, _, i', n, _, v0, Da, rfl, h0, hu1, hf⟩

/-- What reads the allocators reads one write's value. -/
theorem alo_rv {L : Nat} {w : E} (h : Alo k d runs P ts H L e) (hrf : H.rf w (.alloc L 2) e) (ho : (H.wv w).obj = true) : H.rv e = H.wv w :=
  W.ha.rv_one (l := .alloc L 2) (fun a l' h1 h2 => by
    by_cases hi : H.IsInit a
    · obtain ⟨z, v, hz⟩ := hi
      simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at h1 h2; rw [h1, h2]
    · have := (W.alo_mod (W.alo_at hi h1)).2.1
      rw [Exec.In, this] at h2; exact List.mem_singleton.1 h2) hrf ho

/-- What a free takes its value from: the pair's grant, or the other block's free. -/
theorem free_from {L q : Nat} {v : Val} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (t.1.val % 2) 0 16) none v⟩) e) (hq : x.act = .dealloc q) (h0 : ln t = 0) (hc : ld t.1 = L) :
    ∃ w, H.rf w (.alloc L 2) e ∧ H.Writes w ∧ (H.wv w = both true true ∨ ∃ (u : Thread k) (x' : Entry) (i' q' : Nat) (v' : Val), Doo u x' i' 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (u.1.val % 2) 0 16) none v'⟩) w ∧ x'.act = .dealloc q' ∧ ln u = 0 ∧ ld u.1 = L ∧ u.1.val ≠ t.1.val) := by
  have hl : H.In e (.alloc L 2) := by simp [Exec.In, Exec.fp, D.ev, Ev.fp]
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e _ (by simp [Exec.Reads, acc?, D.ev, Op.reads]) hl
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨a, u, x', i', n, q', v', Da, hq', h0', hc', hf⟩ := W.free_grant D hq hc
  have hne : a ≠ e := by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this
  have hcause := (W.grant_free Da hq' D hq rfl (by rw [hc', ← hc, ld_idem])).cause hne (proxy_own Da.ev) (proxy_own D.ev)
  have hi : ¬H.IsInit w := fun hi => W.ha.no_read_init hrf hi (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) (by simp [Exec.In, Exec.fp, Da.ev, Ev.fp]) (not_init_own Da.ev) hne hcause
  refine ⟨w, hrf, hw, ?_⟩
  cases W.alo_at hi hwl with
  | grant D' hq'' h0'' hc'' hf' => exact .inl (W.grant_wv D' hq'' h0'' hc'' hf')
  | @free u x2 i2 q2 v2 D' hq'' h0'' hc'' =>
    refine .inr ⟨u, x2, i2, q2, v2, D', hq'', h0'', hc'', fun h => ?_⟩
    have := W.free_one D' hq'' h0'' D hq h0 h
    subst this; exact W.ha.rf_self hrf hi
  | peer D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw

/-- What a block's free leaves of the pair's allocators, the other block's being taken or not. -/
def left_ (c : Nat) (taken o : Bool) : Val := if c % 2 = 0 then both taken o else both o taken

/-- **A free finds its own block's columns taken**; if the other block's are too, it takes its value from the grant's. -/
theorem free_val {L q : Nat} {v : Val} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (t.1.val % 2) 0 16) none v⟩) e) (hq : x.act = .dealloc q) (h0 : ln t = 0) (hc : ld t.1 = L) :
    ∃ o, v = left_ t.1 true o ∧ H.wv e = left_ t.1 false o ∧ ∃ w, H.rf w (.alloc L 2) e ∧ (o = true → H.wv w = both true true) := by
  have wv_ {t : Thread k} {x : Entry} {i : Nat} {v : Val} {e : E} {o : Bool} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (t.1.val % 2) 0 16) none v⟩) e) (hv : v = left_ t.1 true o) : H.wv e = left_ t.1 false o := by
    subst hv
    simp only [Exec.wv, acc?, D.ev]; unfold left_
    rcases Nat.mod_two_eq_zero_or_one t.1.val with h | h <;> rw [h] <;> cases o <;> rfl
  have rv_ {t : Thread k} {x : Entry} {i : Nat} {op : Op Empty .thread} {v : Val} {e : E} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (t.1.val % 2) 0 16) none v⟩) e) : H.rv e = v := by simp [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?]
  obtain ⟨w, hrf, hw, hwv | ⟨u, x', i', q', v', D', hq', h0', hc', hne⟩⟩ := W.free_from D hq h0 hc
  · have hv : v = left_ t.1 true true := by
      rw [← rv_ (op := .rmw .weak (.dealloc 0 0 0) none v) D, W.alo_rv (.free D hq h0 hc) hrf (by rw [hwv]; rfl), hwv]; unfold left_; split <;> rfl
    exact ⟨true, hv, wv_ D hv, w, hrf, fun _ => hwv⟩
  · obtain ⟨w', hrf', hw', hwv' | ⟨u', x2, i2, q2, v2, D2, hq2, h02, hc2, hne2⟩⟩ := W.free_from D' hq' h0' hc'
    · have hv' : v' = left_ u.1 true true := by
        rw [← rv_ (op := .rmw .weak (.dealloc 0 0 0) none v) D', W.alo_rv (.free D' hq' h0' hc') hrf' (by rw [hwv']; rfl), hwv']; unfold left_; split <;> rfl
      have hwv := wv_ D' hv'
      have hv : v = left_ t.1 true false := by
        rw [← rv_ (op := .rmw .weak (.dealloc 0 0 0) none v) D, W.alo_rv (.free D hq h0 hc) hrf (by rw [hwv]; unfold left_; split <;> rfl), hwv]
        unfold left_ ld at *; split <;> split <;> first | rfl | omega
      exact ⟨false, hv, wv_ D hv, w, hrf, nofun⟩
    · exfalso
      have := W.free_one D2 hq2 h02 D hq h0 (by unfold ld at *; omega)
      subst this
      exact W.ha.time.2 _ _ _ hrf (.single (.inr (.inr ⟨_, hrf'⟩)))

theorem alo_wv {L : Nat} (hw : H.Writes e) (hl : H.In e (.alloc L 2)) : ∃ a b, H.wv e = both a b := by
  by_cases hi : H.IsInit e
  · exact ⟨false, false, W.init_val hi hl⟩
  cases W.alo_at hi hl with
  | grant D hq h0 hc hf => exact ⟨_, _, W.grant_wv D hq h0 hc hf⟩
  | free D hq h0 hc => obtain ⟨o, -, h, -⟩ := W.free_val D hq h0 hc; rw [h]; unfold left_; split <;> exact ⟨_, _, rfl⟩
  | peer D => simp [Exec.Writes, acc?, D.ev, Op.writes] at hw

/-- A free that comes after the other block's leaves nothing taken: had it found the other's columns taken, the grant's value had reached it past the other's free. -/
theorem free_after {L q q' : Nat} {v v' : Val} (D : Doo t x i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (t.1.val % 2) 0 16) none v⟩) a) (hq : x.act = .dealloc q) (h0 : ln t = 0) (hc : ld t.1 = L)
    (Df : Doo u x' i' 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (u.1.val % 2) 0 16) none v'⟩) f) (hq' : x'.act = .dealloc q') (h0' : ln u = 0) (hc' : ld u.1 = L) (hco : H.co f a) : H.wv a = left_ t.1 false false := by
  obtain ⟨o, -, hwv, w, hrf, ho⟩ := W.free_val D hq h0 hc
  cases o with
  | false => exact hwv
  | true =>
    exfalso
    have hwv' := ho rfl
    obtain ⟨hww, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hfr : Alo k d runs P ts H L f := .free Df hq' h0' hc'
    have hal : Alo k d runs P ts H L a := .free D hq h0 hc
    have hfl : H.In f (.alloc L 2) := by rw [Exec.In, (W.alo_mod hfr).2.1]; exact List.mem_singleton_self _
    have hfw : H.Writes f := by simp [Exec.Writes, acc?, Df.ev, Op.writes]
    have hg : H.co w f := by
      by_cases hi' : H.IsInit w
      · exact W.ha.wf.co_init _ _ hi' hfw ⟨_, hwl, hfl⟩ (by rintro rfl; exact (W.alo_mod hfr).1 hi')
      cases W.alo_at hi' hwl with
      | grant D' hq'' h0'' hc'' hf' =>
        have hne' : w ≠ f := by rintro rfl; have := D'.ev.symm.trans Df.ev; simp at this
        exact W.ha.co_of_cause hww hfw ⟨_, hwl, hfl⟩ hne' ((W.grant_free D' hq'' Df hq' rfl (by rw [hc', hc'', ← hc, ld_idem])).cause hne' (proxy_own D'.ev) (proxy_own Df.ev))
      | @free t2 _ _ _ _ D' hq'' h0'' hc'' =>
        obtain ⟨o, -, h, -⟩ := W.free_val D' hq'' h0'' hc''
        rw [hwv'] at h; unfold left_ at h; split at h <;> cases o <;> exact absurd h (by decide)
      | peer D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hww
    have h1 := W.alo_mod hfr; have h2 := W.alo_mod hal
    exact (W.ha.rmw_source hrf (by simp [Exec.Writes, acc?, D.ev, Op.writes])).2 f (.inr ⟨h1.2.2.2.1, h2.2.2.2.1, fun l => by simp [Exec.In, h1.2.1, h2.2.1]⟩) ⟨hg, hco⟩

include hX in
/-- In a whole run each block of the pair frees its columns. -/
theorem freed (hd : Done k d runs F' z) {c : Nat} (hc : c < 148) : ∃ (f : E) (u : Thread k) (x : Entry) (i q : Nat) (v : Val), Doo u x i 2 (.acc ⟨[.alloc (ld c) 2], .rmw .weak (.dealloc (u.1.val % 2) 0 16) none v⟩) f ∧ x.act = .dealloc q ∧ ln u = 0 ∧ u.1.val = c := by
  obtain ⟨u, hu1, hu2⟩ := W.thread c 0 hc (by decide)
  have hwp : wp u = 0 := by change u.2.val / 32 = 0; omega
  have hln : ln u = 0 := by change u.2.val % 32 = 0; omega
  obtain ⟨m, hm⟩ : ∃ m, (⟨2, 2, m, .dealloc 1533⟩ : Entry) ∈ plan u := ⟨8, by unfold plan prog main fin; rw [hwp]; simp⟩
  obtain ⟨i', rc, hs'⟩ := W.seen_all hd hX hm
  have hdd := hs'.is
  unfold Is at hdd
  obtain ⟨w, hw'⟩ : ∃ w, (rc.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.alloc (ld u.1) 2], .rmw .weak (.dealloc (u.1.val % 2) 0 16) none w⟩) := by
    cases hdd with | @dealloc _ _ v _ _ blk => exact ⟨v, by simp [met, hln]⟩
  obtain ⟨f, Df⟩ := W.do_ hX hs' hw'
  rw [hu1] at Df
  exact ⟨f, u, _, i', _, w, by rw [hu1]; exact Df, rfl, hln, hu1⟩

include hX hL in
theorem protect_alloc {L : Nat} (hL2 : L < 148) (hld : ld L = L) : H.Protected (.alloc L 2) done := by
  have in_ {a : E} (h : Alo k d runs P ts H L a) : H.In a (.alloc L 2) := by rw [Exec.In, (W.alo_mod h).2.1]; exact List.mem_singleton_self _
  have at_ {a b : E} (h : Alo k d runs P ts H L a) (h' : Alo k d runs P ts H L b) : H.AtomicWith a b := by
    have h1 := W.alo_mod h; have h2 := W.alo_mod h'
    exact .inr ⟨h1.2.2.2.1, h2.2.2.2.1, fun l => by simp [Exec.In, h1.2.1, h2.2.1]⟩
  refine .resource (by rw [(W.space_ _).1]; rfl) (fun _ hi hl => ?_) (fun _ _ hi hj hl hm => at_ (W.alo_at hi hl) (W.alo_at hj hm)) (fun {e} hi hl op hop => ?_) (fun hd a hw hi hl hlast => ?_)
  · have := W.alo_mod (W.alo_at hi hl); exact ⟨this.2.2.1, this.2.2.2.1⟩
  · cases W.alo_at hi hl with
    | grant D hq h0 hc hf =>
      obtain ⟨rfl, rfl⟩ := W.grant_val D hq h0 hc hf
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    | @free t x i q v D hq h0 hc =>
      obtain ⟨o, rfl, -⟩ := W.free_val D hq h0 hc
      simp [acc?, D.ev, Op.mapR] at hop; subst hop
      unfold left_; rcases Nat.mod_two_eq_zero_or_one t.1.val with h | h <;> rw [h] <;> cases o <;> rfl
    | @peer t x i j q v D hq =>
      obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e (.alloc L 2) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) hl
      obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
      obtain ⟨a, b, hs⟩ := W.alo_wv hw hwl
      have hv := W.alo_rv (.peer D hq) hrf (by rw [hs]; rfl)
      rw [hs] at hv
      obtain rfl : v = both a b := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hv
      simp [acc?, D.ev, Op.mapR] at hop; subst hop
      rcases Nat.mod_two_eq_zero_or_one t.1.val with h | h <;> rw [h] <;> rfl
  · -- the last write leaves nothing taken
    cases W.alo_at hi hl with
    | grant D hq h0 hc hf =>
      exfalso
      obtain ⟨f, u, x', i', q', v', Df, hq', h0', hu⟩ := W.freed hX (hL hd) hL2
      rw [hld] at Df
      have hne : a ≠ f := by rintro rfl; have := D.ev.symm.trans Df.ev; simp at this
      have hc1 := (W.grant_free D hq Df hq' rfl (by rw [hu, hc])).cause hne (proxy_own D.ev) (proxy_own Df.ev)
      have hfw : H.Writes f := by simp [Exec.Writes, acc?, Df.ev, Op.writes]
      have hfl := in_ (.free Df hq' h0' (by rw [hu, hld]))
      exact hlast f (W.ha.co_of_cause hw hfw ⟨_, hl, hfl⟩ hne hc1)
    | @free t x i q v D hq h0 hc =>
      have hct := W.set.cta t
      obtain ⟨f, u, x', i', q', v', Df, hq', h0', hu⟩ := W.freed hX (hL hd) (c := ld t.1 + (1 - t.1.val % 2)) (by unfold ld; omega)
      have hldu : ld (ld t.1 + (1 - t.1.val % 2)) = L := by rw [← hc]; unfold ld; omega
      rw [hldu] at Df
      have hne : a ≠ f := by
        rintro rfl
        have := (Event.own.inj (D.ev.symm.trans Df.ev)).1
        subst this; unfold ld at hu; omega
      have hfw : H.Writes f := by simp [Exec.Writes, acc?, Df.ev, Op.writes]
      have hfl := in_ (.free Df hq' h0' (by rw [hu, hldu]))
      have hco := (W.ha.wf.co_total a f hw hfw ⟨_, hl, hfl⟩ hne).resolve_left (hlast f)
      rw [W.free_after D hq h0 hc Df hq' h0' (by rw [hu, hldu]) hco]; unfold left_; split <;> rfl
    | peer D => simp [Exec.Writes, acc?, D.ev, Op.writes] at hw
end Play
end Lachesis.MoeGemmSecond
