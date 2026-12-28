import Kernels.GemmListener.AnswersTouch
import Kernels.GemmListener.LawsEvents
import Kernels.GemmListener.HeldEvs
import Kernels.GemmListener.StagesList

/-! # The signals around a stage: that a copy is there, and that the products are done with it -/

namespace Lachesis.GemmListener.Stg
open Front Exec Ans World

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t m : Thread k} {i i' j j' c o o' u v s g n r r' p rt : Nat} {ds ds' : List Nat} {b b' : Arr} {X Y Z X' Y' Z' : Nat} {x x' : Entry} {y y' : Ev Loc} {e e' i0 q sg f : E}

theorem lead_lt (S : Setup k d) (c : Nat) : lead (rk k c) < 4 ∧ lead (rk k c) % 2 = 0 := by have := S.rk_lt c; unfold lead; omega

/-! ## Who copies what -/

theorem piece_to {rt : Nat} (h : Piece r s n ds o) (hr : r < 4) (hu : ds[u]? = some rt) : rt < 4 ∧ (r, n) ∈ Wd.sources rt ∧ rt % 2 = r % 2 := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> interval_cases r <;> rcases u with _ | _ | u <;> simp at hu <;> subst hu <;> decide
/-- A byte of a stage is of one piece, and that piece goes to a block once. -/
theorem piece_inj {rt : Nat} (h : Piece r s n ds o) (h' : Piece r' s i ds' o') (hr : r < 4) (hr' : r' < 4) (hu : ds[u]? = some rt) (hu' : ds'[v]? = some rt) (hp : o ≤ p ∧ p < o + 8192) (hp' : o' ≤ p ∧ p < o' + 8192) (hs : s < 8) : r = r' ∧ n = i := by
  have e := (piece_to h hr hu).2.2; have e' := (piece_to h' hr' hu').2.2
  unfold Piece rowsAt colsAt at h h'
  rcases h with ⟨rfl, -, h⟩ | ⟨rfl, rfl, h⟩ <;> rcases h' with ⟨rfl, -, h'⟩ | ⟨rfl, rfl, h'⟩
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · rcases u with _ | u <;> rcases v with _ | v <;> simp at hu hu'
    exact ⟨hu.trans hu'.symm, rfl⟩
theorem piece_one {a : Nat} (h : Piece r s n ds o) (hu : ds[u]? = some a) (hu' : ds[v]? = some a) : u = v := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rcases u with _ | _ | u <;> rcases v with _ | _ | v <;> simp at hu hu' ⊢ <;> omega
/-- Byte `p` is of stage `s`. -/
def Of (s p : Nat) : Prop := rowsAt s ≤ p ∧ p < rowsAt s + 16384 ∨ colsAt s ≤ p ∧ p < colsAt s + 8192
/-- Every byte of a stage is of a piece. -/
theorem piece_of (hp : Of s p) (hr : rt < 4) : ∃ r < 4, ∃ n, (r, n) ∈ Wd.sources rt ∧ ∀ {ds o}, Piece r s n ds o → (∃ u : Nat, ds[u]? = some rt) ∧ o ≤ p ∧ p < o + 8192 := by
  unfold Of at hp
  have ro {A : Nat → Prop} : A 0 ∨ A 1 → ∃ u, A u := fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩)
  by_cases h1 : p < rowsAt s + 16384 ∧ rowsAt s ≤ p
  · refine ⟨rt % 2 + 2 * ((p - rowsAt s) / 8192), by omega, 0, ?_, fun h => ?_⟩
    · have : (p - rowsAt s) / 8192 = 0 ∨ (p - rowsAt s) / 8192 = 1 := by omega
      unfold Wd.sources; rcases this with h | h <;> simp [h]
    · rcases h with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ <;> [skip; cases h]
      exact ⟨ro (by simp; omega), by omega⟩
  · refine ⟨rt, hr, 1, by simp [Wd.sources], fun h => ?_⟩
    rcases h with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ <;> [cases h; skip]
    exact ⟨⟨0, rfl⟩, by omega⟩

/-! ## Units -/

/-- Where a copy stands. -/
theorem load_step (R : W.Right) (D : W.Do t i x j' y e) (hx : x.act = .load ds o o' b X Y Z) : wp t = 2 ∧ ln t = el t ∧ ∃ v < W.sq (clu t), ∃ j < steps k, x.v = v + 1 ∧ x.j = j + 1 ∧ (if j < 8 then 437 else 494) + 6 < x.i ∧
    o' = fullAt ((v * steps k + j) % 8) ∧ Piece (rk k t.1) ((v * steps k + j) % 8) (Wd.part x.i) ds o := by
  have ⟨hw, hl⟩ : wp t < 8 ∧ ln t < 32 := ⟨W.set.wp_lt t, ln_lt t⟩
  have h := at_acts hw hl (R.mem D).1
  unfold At at h; rw [hx] at h
  obtain ⟨h2, v, hv, j, hj, h⟩ := h
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := load_at h hx
  exact ⟨h2, (R.mem D).2 h6, v, hv, j, hj, h3, h4, h5, h7, h8⟩

theorem load_rcd (R : W.Right) (D : W.Do t i x j y e) (hx : x.act = .load ds o o' b X Y Z) : j = 0 ∧ y = .issue .bulkMb ∧ ∃ us : List (List (Access Loc Nat .unit)), W.Rcd t i x ⟨[us.map fun _ => .issue .bulkMb], us⟩ ∧ us.length = ds.length ∧
    ∀ (u : Nat) r, ds[u]? = some r → ∃ U, us[u]? = some U ∧ LoadUnit k d (bl k t.1 r) o o' b X Y Z U := by
  obtain ⟨r, n, h, hn⟩ := D.rcd R (by rw [hx]; nofun)
  obtain ⟨m, hd⟩ := h.did
  rw [hx] at hd
  generalize W.told t i = q at hd; generalize W.told t (i + 1) = q' at hd
  cases hd with
  | @load _ _ _ _ _ _ _ _ us hl hu =>
    rcases j with _ | j <;> simp at hn
    exact ⟨rfl, List.eq_of_mem_replicate (List.mem_of_getElem? hn), us, h, hl, hu⟩
  | bad h0 => cases h0
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

/-- A write of a copy's unit: of the bytes copied, or of zeros. -/
def Puts : Op E .unit → Prop | .copy _ | .write .weak 0 => True | _ => False

/-- What the unit of a copy does: it reads what the host gave, writes the piece of the stage of a block `r`, and signals there. -/
theorem load_unit (R : W.Right) (D : W.Do t i x j y i0) (hx : x.act = .load ds o o' b X Y Z) {a : Access Loc E .unit} (he : W.H.ev e = .unit i0 a) : ∃ (u r : Nat), ds[u]? = some r ∧ W.name i0 = .own t i 0 u ∧
    ((∃ s v, a = ⟨s, .read .weak (.feed .src) v⟩ ∧ ∀ l ∈ s, Given k d l) ∨ (∃ z, a = .signal (mb (bl k t.1 r) o') (.mb 0 (-(8192 : Nat))) z) ∨ (∀ l ∈ a.fp, l ∈ by_ (bl k t.1 r) o 8192) ∧ Puts a.op) := by
  obtain ⟨rfl, rfl, us, h, hn, hu⟩ := load_rcd R D hx
  obtain ⟨t', i', x', rc, u, c, b0, h', hi0, hi, -, ⟨n, hb⟩, -, hf, ho⟩ := World.unit_ R he; have D' : W.Do _ _ _ _ _ _ := ⟨h'.tag, hi0⟩
  obtain ⟨rfl, hr, -⟩ := Event.own.inj (D.ev.symm.trans D'.ev)
  obtain ⟨-, rfl⟩ := Prod.mk.inj hr
  cases h.rec_.symm.trans h'.rec_
  obtain ⟨U, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  have hlt : u < ds.length := hn ▸ (List.getElem?_eq_some_iff.1 h1).1
  obtain ⟨U', h3, s, g, f, v, z, rfl, h4, h5, -⟩ := hu u _ (List.getElem?_eq_getElem hlt)
  cases h1.symm.trans h3
  refine ⟨u, _, List.getElem?_eq_getElem hlt, hi, ?_⟩
  obtain ⟨fp, op⟩ := a
  rcases List.mem_append.1 (List.mem_of_getElem? h2) with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [Access.signal] at hf ho <;> subst hf <;> cases op <;> simp [Op.mapR] at ho
    · obtain ⟨rfl, rfl, rfl⟩ := ho; exact .inl ⟨_, _, rfl, h4⟩
    · exact .inr (.inr ⟨fun l hl => (h5 l).1 (.inl hl), trivial⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := ho; exact .inr (.inl ⟨_, rfl⟩)
  · split at h
    · cases h
    · obtain rfl := List.mem_singleton.1 h
      simp only at hf ho; subst hf; cases op <;> simp [Op.mapR] at ho
      obtain ⟨rfl, rfl⟩ := ho; exact .inr (.inr ⟨fun l hl => (h5 l).1 (.inr hl), trivial⟩)

/-- A unit's access to bytes of one block's shared memory. -/
structure Lc (W : World k d E) (c : Nat) (e : E) : Prop where
  proxy : W.H.proxy e = .async
  cta : W.H.ctaOf e = c
  mem : W.H.IsMemOp e
  home : ∀ l, W.H.In e l → W.H.space l = .shared ∧ W.H.home l = c

/-! ## What a wait has heard -/

theorem _root_.Lachesis.GemmListener.World.Hit.step {fp : Fp} {up : Upd} (h : W.Hit t i x fp up f i0) : ∃ j y e, W.Do t i x j y e := by cases h with | own D => exact ⟨_, _, _, D⟩ | unit D => exact ⟨_, _, _, D⟩

/-- Thread `m` is back, with `q`, from a wait at the barrier `o` of its block, and has at `G` what it heard: past a restricted fence, or with the wait itself, where that acquires. -/
inductive Back (W : World k d E) (m : Thread k) (o : Nat) (q : E) : Rd → E → Prop
  | fence {G : E} {i j n : Nat} {x x' : Entry} {cd : Cond} {z : Val} (Dq : W.Do m i x j (.acc ⟨mb m.1 o, .read (.strong .relaxed .cluster) (.wait cd) z⟩) q) (DG : W.Do m n x' 0 (.fence (.restricted (.sharedCluster false))) G) (h : i < n) : Back W m o q .relaxed G
  | full {i j : Nat} {x : Entry} {cd : Cond} {z : Val} (Dq : W.Do m i x j (.acc ⟨mb m.1 o, .read (.strong .acquire .cta) (.wait cd) z⟩) q) : Back W m o q .acquire q

theorem home_clu {l : Loc} (h : W.H.home l = c) : W.H.clu (W.H.home l) = bl k c 0 := by
  obtain ⟨_, _, _, _, _, _, hcl, -⟩ := id W.he
  rw [h, hcl]; exact W.set.clu_eq _

/-- A unit's signal at a barrier is strong to the wait there. -/
theorem Back.strong {rd : Rd} {up : Upd} {z : Val} (B : Back W m o q rd G) (hi : W.H.ev i0 = .own t (t, i) j y) (he : W.H.ev sg = .unit i0 (.signal (mb m.1 o) up z)) (hu : up.obj = true) :
    W.H.cluOf sg = clu m ∧ W.H.proxy sg = .generic ∧ W.H.MorallyStrong sg q := by
  obtain ⟨_, _, _, _, _, sc, Dq, hsc⟩ : ∃ i x j cd z sc, W.Do m i x j (.acc ⟨mb m.1 o, .read (.strong rd sc) (.wait cd) z⟩) q ∧ (sc = .cluster ∨ sc = .cta) := by cases B <;> exact ⟨_, _, _, _, _, _, ‹_›, by simp⟩
  have hsg : W.H.ctaOf sg = m.1.val := by
    have h5 : mb m.1 o = sm m.1 o :: (mb m.1 o).tail := by simp [by_, List.range_succ_eq_map]
    simp only [ctaOf, thOf, he, hi, Access.signal]
    rw [h5, List.find?_cons_of_pos (by simp [W.sp_sm])]
    simp [W.sp_sm]
  have hcl : W.H.cluOf sg = clu m := by
    have := W.clu_own Dq.ev
    unfold cluOf at this ⊢; rwa [hsg, ← W.cta_own Dq.ev]
  have px : W.H.proxy sg = .generic := by simp [Exec.proxy, he, Access.signal, Op.obj, Op.operand?, hu]
  exact ⟨hcl, px, .inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Access.signal, Op.scope?, hcl, W.clu_own Dq.ev], by rcases hsc with rfl | rfl <;> simp [ScopeIncludes, scope?, acc?, Dq.ev, Op.mapR, Op.scope?, hcl, W.clu_own Dq.ev, hsg, W.cta_own Dq.ev]⟩, by
    rw [proxy_own Dq.ev, px], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, he, Dq.ev, Access.signal, Ev.fp], .inl (by simp [Exec.address, he, Dq.ev])⟩⟩

/-- A unit's signal to a block, heard by a wait there, goes on with whatever touches only the cluster's shared memory. -/
theorem Back.signal {rd : Rd} {up : Upd} {z : Val} {e : E} (B : Back W m o q rd G) (hi : W.H.ev i0 = .own t (t, i) j y) (he : W.H.ev sg = .unit i0 (.signal (mb m.1 o) up z)) (hu : up.obj = true) (ho : W.H.MorallyStrong sg q → W.H.Obs sg q)
    (hz : Lc W c e) (hc : bl k c 0 = clu m) : W.H.Along e sg G := by
  obtain ⟨hcl, px, ms⟩ := B.strong hi he hu
  have hr : ¬W.H.IsRestrictedFence sg := by rintro ⟨_, _, _, _, h⟩; rw [he] at h; cases h
  cases B with
  | full Dq => exact ((Sync.of_obs (ho ms) (by simp [rel, acc?, he, Access.signal, Op.rel]) (heads_own Dq.ev rfl fun _ => rfl) (by simp [acq, acc?, Dq.ev, Op.mapR, Op.acq]) ms (by rintro rfl; rw [Dq.ev] at he; cases he)).base hr (not_restrictedFence_acc Dq.ev)).along e
  | fence D1 DG h =>
  have mg : W.H.MorallyStrong sg G := ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Access.signal, Op.scope?, hcl, W.clu_own DG.ev], by simp [ScopeIncludes, scope?, DG.ev, hcl, W.clu_own DG.ev]⟩, by
    rw [proxy_own DG.ev, px], fun _ h => by simp [IsMemOp, Exec.Reads, Exec.Writes, acc?, DG.ev] at h⟩
  refine .single (.inr (.inl ⟨⟨.inr ⟨sg, q, ⟨by simp [rel, acc?, he, Access.signal, Op.rel], .inl rfl⟩, ho ms, ⟨heads_own D1.ev rfl fun _ => rfl, by simp [acq, DG.ev], .inr ⟨by simp [Exec.strong, scope?, acc?, D1.ev, Op.mapR, Op.scope?], W.po D1.ev DG.ev (.inl h), .inl (by simp [Exec.Reads, acc?, DG.ev])⟩⟩⟩, mg, ?_⟩, ?_, ?_⟩))
  · rintro rfl; rw [DG.ev] at he; cases he
  · exact restricts_all hr e
  · simp only [Restricts, DG.ev, W.clu_own DG.ev]
    exact ⟨hz.mem, fun l h => ⟨(hz.home l h).1, (home_clu (hz.home l h).2).trans hc⟩⟩

/-- **What a release fence of a block's shared memory sends on**: if the fence heads a pattern on what a wait hears, whatever touches only that memory goes on past the wait. -/
theorem Back.sent {F : E} (B : Back W m o q .relaxed G) (DF : W.Do t i x 0 (.fence (.restricted (.sharedCta false))) F) (hr : W.H.RelPattern F f) (ho : W.H.Obs f q) (hn : clu t = clu m) (hz : Lc W t.1 e) : W.H.Along e F G := by
  cases B with
  | fence Dq DG h => exact fences W.set W.he DF.ev DG.ev hr Dq.ev h (by simp [Exec.strong, scope?, acc?, Dq.ev, Op.mapR, Op.scope?]) (heads_own Dq.ev rfl fun _ => rfl) ho hn hz.mem hz.home

/-- **Whoever waits until a stage of its block is full has heard each piece of each filling so far.** -/
theorem heard_full (R : W.Right) {rd : Rd} {M : Nat} (B : Back W m (fullAt (g % 8)) q rd G) (hq : W.bars.wait (.full m.1 (g % 8)) M q) (hg : g / 8 < M) (hs : (r, n) ∈ Wd.sources (rk k m.1)) :
    ∃ (t : Thread k) (i u : Nat) (x : Entry) (i0 sg : E) (z : Val) (ds : List Nat) (o : Nat) (b : Arr) (X Y Z : Nat), W.Do t i x 0 (.issue .bulkMb) i0 ∧ t.1.val = bl k m.1 r ∧ 0 < x.v ∧ 0 < x.j ∧ x.g k = g ∧ Wd.part x.i = n ∧ x.act = .load ds o (fullAt (g % 8)) b X Y Z ∧
      ds[u]? = some (rk k m.1) ∧ W.name i0 = .own t i 0 u ∧ W.H.ev sg = .unit i0 (.signal (mb m.1 (fullAt (g % 8))) (.mb 0 (-(8192 : Nat))) z) ∧ ∀ e, Lc W m.1 e → W.H.Along e sg G := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hs
  have hp3 : p < 3 := (List.getElem?_eq_some_iff.1 hp).1
  obtain ⟨sg, ⟨-, -, t, i, x, i0, ⟨hn, h0, h0', hG, h | h | ⟨p', e, hw, ⟨ds, o, b, X, Y, Z, hx⟩, h⟩⟩, hh⟩, -, ho⟩ := (((W.rules R).good W.ha q).wait hq).reached (g / 8) hg (2 - rk k m.1 % 2 + p) (by simp only [bars, Wd.mode, Ring.Mode.slots, List.length_cons, List.length_nil]; omega)
  · omega
  · have := h.2.1; dsimp only [Wd.blk] at this; omega
  obtain rfl : p = p' := by dsimp only [Wd.blk] at e; omega
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj (hp.symm.trans h))
  have hup : (Wd.mode k (.full m.1 (g % 8))).upd (2 - rk k m.1 % 2 + p) = .mb 0 (-(8192 : Nat)) := Wd.upd_full hp3
  rw [hup] at hh
  cases hh with
  | own D' => obtain ⟨-, h, -⟩ := load_rcd R D' hx; cases h
  | @unit _ z _ _ D' he =>
    obtain ⟨-, h, -⟩ := load_rcd R D' hx; cases h
    obtain ⟨u, rt, hu, hi, ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨-, h⟩⟩ := load_unit R D' hx he
    · simp [Access.signal] at h
    · have hrt := W.set.rk_lt t.1
      obtain ⟨-, -, _, -, _, -, -, -, -, -, hP⟩ := load_step R D' hx
      have hb : bl k t.1 rt = m.1.val := (by_inj (by decide) (congrArg Access.fp h :)).symm
      have hrm : rt = rk k m.1 := by rw [← hb, W.set.rk_bl t.1.isLt (piece_to hP hrt hu).1]
      subst hrm
      refine ⟨t, i, u, x, i0, sg, z, ds, o, b, X, Y, Z, D', ?_, h0, h0', by unfold Entry.g; omega, h2.symm, hx, hu, hi, he, fun e hz => B.signal D'.ev he rfl ho hz rfl⟩
      rw [h1, ← W.set.bl_bl m.1.isLt (r := 0) (by decide) hrt]
      change bl k t.1 0 = bl k m.1 0 at hn
      rw [← hn, W.set.bl_bl t.1.isLt (by decide) hrt, W.set.bl_rk t.1.isLt]
    · exact h.elim

/-! ## Who waits until a stage is full -/

theorem commit_rcd (R : W.Right) (D : W.Do t i x j y e) (hx : x.act = .commit o ds) : y = .issue .commit ∧ j = 0 := by
  obtain ⟨r, n, h, hn⟩ := D.rcd R (by rw [hx]; nofun)
  obtain ⟨m, hd⟩ := h.did
  rw [hx] at hd
  generalize W.told t i = q at hd; generalize W.told t (i + 1) = q' at hd
  cases hd with
  | commit => rcases j with _ | j <;> simp at hn; exact ⟨List.eq_of_mem_replicate (List.mem_of_getElem? hn), rfl⟩
  | bad h0 => cases h0
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

theorem same_block (S : Setup k d) {t m : Thread k} (hn : bl k t.1 0 = bl k m.1 0) : t.1.val = bl k m.1 (rk k t.1) := by
  have h := S.rk_lt t.1
  rw [← S.bl_bl m.1.isLt (r := 0) (by decide) h, ← hn, S.bl_bl t.1.isLt (by decide) h, S.bl_rk t.1.isLt]

/-- In each step the warp that multiplies in a pair's first block, and the listener of its second, wait until the stage is full; a release fence of the block's shared memory follows. -/
theorem waited_full (R : W.Right) (D : W.Do t i x j' y e) (hx : x.InStep k (W.sq (clu t))) (h : wp t = 0 ∧ rk k t.1 % 2 = 0 ∧ 904 < x.i ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ 1905 < x.i) :
    ∃ q n x' F, Back W t (fullAt (x.g k % 8)) q .acquire q ∧ W.bars.wait (.full t.1 (x.g k % 8)) (x.g k / 8 + 1) q ∧ n < i ∧ W.Do t n x' 0 (.fence (.restricted (.sharedCta false))) F ∧ W.H.BasePath q F := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have hv : x.v - 1 < W.sq (clu t) := by omega
  have hj : x.j - 1 < steps k := by omega
  obtain ⟨l, n, hl, m1, m2⟩ : ∃ l n, l + 1 < x.i ∧ ⟨x.v - 1 + 1, x.j - 1 + 1, l, n, .wait (fullAt (x.g k % 8)) (odd (x.g k / 8 + 1)) .acquire .cta, false⟩ ∈ W.prog t ∧ ⟨x.v - 1 + 1, x.j - 1 + 1, l + 1, n, .fence (.restricted (.sharedCta false)), false⟩ ∈ W.prog t := by
    unfold prog
    rcases h with ⟨hw, hr, hi⟩ | ⟨hw, hl, hr, hi⟩ <;> rw [hw]
    · exact ⟨903, _, hi, use_mem hr hv hj (waits_mem (.tail _ (.tail _ (.head _)))), use_mem hr hv hj (waits_mem (.tail _ (.tail _ (.tail _ (.head _)))))⟩
    · exact ⟨1904, _, hi, tell_mem hr hl hv hj (.head _), tell_mem hr hl hv hj (.tail _ (.head _))⟩
  obtain ⟨n, r, hn, O⟩ := R.past D m2 nofun (.inr ⟨by dsimp only; omega, .inr ⟨by dsimp only; omega, hl⟩⟩)
  obtain ⟨F, DF⟩ := O.fence rfl
  obtain ⟨n1, r1, h5, O1⟩ := R.past DF m1 nofun (lt_line rfl rfl (Nat.lt_succ_self _))
  obtain ⟨z, q, Dq⟩ := O1.wait rfl
  exact ⟨q, n, _, F, .full Dq, ⟨⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, n1, _, _, _, _, _, Dq, rfl, Nat.succ_ne_zero _, by unfold Entry.g; simp only [Nat.add_sub_cancel]; omega, h.imp (fun h => ⟨h.1, h.2.1⟩) (·.1)⟩, hn, DF, W.path Dq.ev DF.ev (.inl h5)⟩

/-- The multiplying warp has first waited for the listener's word too, and fenced behind that. -/
theorem waited_first (R : W.Right) (D : W.Do t i x j' y e) (hx : x.InStep k (W.sq (clu t))) (hw : wp t = 0) (hr : rk k t.1 % 2 = 0) (hi : 902 < x.i) :
    ∃ q n x' G, Back W t (fullAt (x.g k % 8)) q .relaxed G ∧ W.bars.wait (.full t.1 (x.g k % 8)) (x.g k / 8 + 1) q ∧ n < i ∧ W.Do t n x' 0 (.fence (.restricted (.sharedCluster false))) G := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have hv : x.v - 1 < W.sq (clu t) := by omega
  have hj : x.j - 1 < steps k := by omega
  have hin {x' : Entry} (h : x' ∈ use1 k (x.v - 1) (x.j - 1)) : x' ∈ W.prog t := by unfold prog; rw [hw]; exact use_mem hr hv hj h
  obtain ⟨n, r, hn, O⟩ := R.past D (hin (waits_mem (.tail _ (.head _)))) nofun (.inr ⟨by dsimp only; omega, .inr ⟨by dsimp only; omega, hi⟩⟩)
  obtain ⟨G, DG⟩ := O.fence rfl
  obtain ⟨n1, r1, h5, O1⟩ := R.past DG (hin (waits_mem (.head _))) nofun (lt_line rfl rfl (Nat.lt_succ_self _))
  obtain ⟨z, q, Dq⟩ := O1.wait rfl
  exact ⟨q, n, _, G, .fence Dq DG h5, ⟨⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, n1, _, _, _, _, _, Dq, rfl, Nat.succ_ne_zero _, by unfold Entry.g; simp only [Nat.add_sub_cancel]; omega, .inl ⟨hw, hr⟩⟩, hn, DG⟩

/-- **Who hears a block's listener, or the commit of its multiplying warp, has heard of the stage what that thread has.** -/
theorem told (R : W.Right) {up : Upd} (B : Back W m o q .relaxed G) (hh : W.Hit t i x (mb m.1 o) up f i0) (ho : W.H.MorallyStrong f q → W.H.Obs f q) (hn : clu t = clu m) (hs : x.InStep k (W.sq (clu t)))
    (h : (wp t = 0 ∧ rk k t.1 % 2 = 0 ∧ 904 < x.i) ∧ x.act = .commit o' ds ∧ up.obj = true ∨ (wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ 1905 < x.i) ∧ ∃ wr sc, x.act = .arrive r o' 0 wr sc) :
    ∃ q', Back W t (fullAt (x.g k % 8)) q' .acquire q' ∧ W.bars.wait (.full t.1 (x.g k % 8)) (x.g k / 8 + 1) q' ∧ ∀ e, Lc W t.1 e → W.H.Along e q' G := by
  obtain ⟨_, _, _, D⟩ := hh.step
  obtain ⟨q', n, x', F, B', hq', hn', DF, hp⟩ := waited_full R D hs (h.imp (·.1) (·.1))
  refine ⟨q', B', hq', fun e he => (hp.along e).trans ?_⟩
  rcases h with ⟨-, hx, hu⟩ | ⟨⟨hw, -⟩, wr, sc, hx⟩
  · -- the commit signals from its issue on
    cases hh with
    | own D' => obtain ⟨h, -⟩ := commit_rcd R D' hx; cases h
    | unit D' hf =>
    obtain ⟨h, -⟩ := commit_rcd R D' hx; cases h
    exact B.sent DF ⟨by simp [rel, DF.ev], .inr ⟨by simp [Exec.strong, scope?, acc?, hf, Access.signal, Op.scope?], .inr ⟨by simp [Exec.Writes, acc?, DF.ev], i0, by simp [issueOf, hf], by simp [asyncOp, D'.ev], W.po DF.ev D'.ev (.inl hn')⟩⟩⟩ (ho (B.strong D'.ev hf hu).2.2) hn he
  · cases hh with
    | unit D' _ => obtain ⟨-, _, h⟩ := rcd_back R D' hx; cases h
    | own D' =>
    have hsc := at_acts (W.set.wp_lt t) (ln_lt t) (R.mem D').1
    unfold At at hsc; rw [hx] at hsc
    obtain rfl := hsc hw
    obtain ⟨rfl, z, hz⟩ := rcd_back R D' hx
    have hf := D'.ev
    rw [hz] at hf
    injection hz with hz
    rw [← (Access.mk.inj hz).1] at hf
    obtain ⟨_, _, _, _, _, Dq⟩ : ∃ i x j cd z, W.Do m i x j (.acc ⟨mb m.1 o, .read (.strong .relaxed .cluster) (.wait cd) z⟩) q := by cases B; exact ⟨_, _, _, _, _, ‹_›⟩
    have ms : W.H.MorallyStrong i0 q := .of_acc hf Dq.ev (.inr ⟨by simp [ScopeIncludes, scope?, acc?, hf, Op.mapR, Op.scope?, W.clu_own hf, W.clu_own Dq.ev, hn], by simp [ScopeIncludes, scope?, acc?, Dq.ev, Op.mapR, Op.scope?, W.clu_own hf, W.clu_own Dq.ev, hn]⟩)
    exact B.sent DF (released W.he DF.ev hf hn' (by simp [Exec.strong, scope?, acc?, hf, Op.mapR, Op.scope?])) (ho ms) hn he

/-- What the listener of a pair's second block has heard, the first's multiplying warp has from it. -/
theorem heard_mate (R : W.Right) {M : Nat} (B : Back W m (fullAt (g % 8)) q .relaxed G) (hq : W.bars.wait (.full m.1 (g % 8)) M q) (hg : g / 8 < M) (hr : rk k m.1 % 2 = 0) :
    ∃ (t : Thread k) (q' : E), t.1.val = bl k m.1 (rk k m.1 + 1) ∧ Back W t (fullAt (g % 8)) q' .acquire q' ∧ W.bars.wait (.full t.1 (g % 8)) (g / 8 + 1) q' ∧ ∀ e, Lc W t.1 e → W.H.Along e q' G := by
  obtain ⟨a, ⟨-, -, t, i, x, i0, ⟨hn, h0, h0', hG, h | ⟨-, -, hw, h1, wr, sc, hx⟩ | ⟨p, h, -⟩⟩, hh⟩, -, ho⟩ := (((W.rules R).good W.ha q).wait hq).reached (g / 8) hg 1 (by simp only [bars, Wd.mode, Ring.Mode.slots, List.length_cons, List.length_nil]; omega)
  · omega
  · have hst := hh.step.elim fun _ h => h.elim fun _ h => h.elim fun _ D => R.stand D
    unfold Stand at hst; rw [hx] at hst; dsimp only at hst
    rcases hst with h | h | h | h | h | h | h | ⟨-, hl, ho', -, hs, hi⟩ <;> first | (exfalso; spots; omega) | skip
    have e : x.g k = g := by unfold Entry.g; omega
    have h1 : rk k t.1 = rk k m.1 + 1 := h1
    have := told R (ds := []) B hh ho hn hs (.inr ⟨⟨hw, hl, ho', by omega⟩, wr, sc, hx⟩)
    rw [e] at this
    obtain ⟨q', h⟩ := this
    exact ⟨t, q', by rw [← h1]; exact same_block W.set hn, h⟩
  · dsimp only [Wd.blk] at h; omega

/-! ## A stage is empty -/

/-- **Whoever waits until a stage of its block is empty has heard of each filling so far that the pair `L` has used it.** -/
theorem heard_used (R : W.Right) {M L : Nat} {rd : Rd} (B : Back W m (emptyAt (g % 8)) q rd G) (hq : W.bars.wait (.empty m.1 (g % 8)) M q) (hg : g / 8 < M) (hL : L < 4 ∧ L % 2 = 0) :
    ∃ (t : Thread k) (i : Nat) (x : Entry) (i0 sg : E) (z : Val), W.Do t i x 0 (.issue .commit) i0 ∧ wp t = 0 ∧ ln t = el t ∧ t.1.val = bl k m.1 L ∧ x.InStep k (W.sq (clu t)) ∧ x.g k = g ∧ x.i = 1005 ∧
      W.H.ev sg = .unit i0 (.signal (mb m.1 (emptyAt (g % 8))) (.mb 1 0) z) ∧ ∀ c e, bl k c 0 = clu m → Lc W c e → W.H.Along e sg G := by
  obtain ⟨sg, ⟨-, -, t, i, x, i0, ⟨hn, h0, h0', hG, ⟨hw, hx, hr, -⟩ | ⟨-, -, -, h⟩⟩, hh⟩, -, ho⟩ := (((W.rules R).good W.ha q).wait hq).reached (g / 8) hg (L / 2) (show L / 2 < 2 + 2 * (rk k m.1 % 2) by omega)
  swap; · omega
  have hup : (Wd.mode k (.empty m.1 (g % 8))).upd (L / 2) = .mb 1 0 := Ring.Mode.upd_ring (by omega)
  rw [hup] at hh
  cases hh with
  | own D' => obtain ⟨h, -⟩ := commit_rcd R D' hx; cases h
  | @unit _ z _ _ D' he =>
    obtain ⟨h, -⟩ := commit_rcd R D' hx; cases h
    have hst := R.stand D'
    unfold Stand at hst; rw [hx] at hst
    obtain ⟨-, -, hle, ⟨hin, hi, -⟩ | ⟨-, -, -, h, -⟩⟩ := hst
    · exact ⟨t, i, x, i0, sg, z, D', hw, (R.mem D').2 hle, by rw [same_block W.set hn, show rk k t.1 = L by omega], hin, by unfold Entry.g; omega, hi, he, fun c e hc hz => B.signal D'.ev he rfl ho hz hc⟩
    · unfold emptyAt tfullAt at h; omega

/-- **And that every filling so far has landed**: from the commit of a pair's first block, from the listener of its second. -/
theorem heard_landed (R : W.Right) {M : Nat} (B : Back W m (emptyAt (g % 8)) q .relaxed G) (hq : W.bars.wait (.empty m.1 (g % 8)) M q) (hg : g / 8 < M) (hr : r < 4 ∧ r % 2 = rk k m.1 % 2) :
    ∃ (t : Thread k) (q' : E), t.1.val = bl k m.1 r ∧ Back W t (fullAt (g % 8)) q' .acquire q' ∧ W.bars.wait (.full t.1 (g % 8)) (g / 8 + 1) q' ∧ ∀ e, Lc W t.1 e → W.H.Along e q' G := by
  obtain ⟨a, ⟨-, -, t, i, x, i0, ⟨hn, h0, h0', hG, h⟩, hh⟩, -, ho⟩ := (((W.rules R).good W.ha q).wait hq).reached (g / 8) hg (2 * (r % 2) + r / 2) (show 2 * (r % 2) + r / 2 < 2 + 2 * (rk k m.1 % 2) by omega)
  have hst := hh.step.elim fun _ h => h.elim fun _ h => h.elim fun _ D => R.stand D
  have e : x.g k = g := by unfold Entry.g; omega
  have ht : rk k t.1 = r ∧ ∃ q', Back W t (fullAt (x.g k % 8)) q' .acquire q' ∧ W.bars.wait (.full t.1 (x.g k % 8)) (x.g k / 8 + 1) q' ∧ ∀ e, Lc W t.1 e → W.H.Along e q' G := by
    unfold Stand at hst
    rcases h with ⟨hw, hx, h1, h2⟩ | ⟨hw, ⟨wr, sc, hx⟩, h1, h2⟩ <;> rw [hx] at hst <;> dsimp only at hst
    · obtain ⟨-, he, -, ⟨hs, hi, -⟩ | ⟨-, -, -, h, -⟩⟩ := hst
      · exact ⟨by omega, told R (r := 0) B hh ho hn hs (.inl ⟨⟨hw, he, by omega⟩, hx, by rw [Wd.mode, Ring.Mode.upd_ring (by omega)]; rfl⟩)⟩
      · unfold emptyAt tfullAt at h; omega
    · rcases hst with h | h | h | h | h | h | h | ⟨-, hl, ho', -, hs, hi⟩ <;> first | (exfalso; spots; omega) | skip
      have h1 : rk k t.1 % 2 = rk k m.1 % 2 := h1
      exact ⟨by omega, told R (ds := []) B hh ho hn hs (.inr ⟨⟨hw, hl, ho', by omega⟩, wr, sc, hx⟩)⟩
  rw [e] at ht
  obtain ⟨ht, q', h⟩ := ht
  exact ⟨t, q', by rw [← ht]; exact same_block W.set hn, h⟩

end Lachesis.GemmListener.Stg
