import Kernels.Gemm.AnswersTouch
import Kernels.Gemm.LawsEvents
import Kernels.Gemm.HeldEvs
import Kernels.Gemm.StagesList

/-! # The signals around a stage: that a copy is there, and that the products are done with it -/

namespace Lachesis.Gemm.Stg
open Front Exec Ans World

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t m : Thread k} {i i' j j' c o o' u v s g n r r' p rt : Nat} {ds ds' : List Nat} {b b' : Arr} {X Y Z X' Y' Z' : Nat} {x x' : Entry} {y y' : Ev Loc} {e e' i0 q sg f : E}

theorem lead_lt (S : Setup k d) (c : Nat) : lead (rk k c) < 4 ∧ lead (rk k c) % 2 = 0 := by have := S.rk_lt c; unfold lead; omega

/-! ## Who copies what -/

theorem piece_to {rt : Nat} (h : Piece r s n ds o) (hr : r < 4) (hu : ds[u]? = some rt) :
    rt < 4 ∧ (r, n) ∈ Wd.sources (lead rt) ∧ (rt % 2 = 1 → r = lead rt) ∧ (rt % 2 = 0 → r % 2 = 1) := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, h, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> interval_cases r <;> (try simp at h) <;> rcases u with _ | _ | u <;> simp [mate] at hu <;> subst hu <;> decide
/-- A byte of a stage is of one piece, and that piece goes to a block, or to a pair, once. -/
theorem piece_inj {rt : Nat} (h : Piece r s n ds o) (h' : Piece r' s i ds' o') (hr : r < 4) (hr' : r' < 4) (hu : ds[u]? = some rt) (hu' : ds'[v]? = some rt) (hp : o ≤ p ∧ p < o + 8192) (hp' : o' ≤ p ∧ p < o' + 8192) (hs : s < 8) : r = r' ∧ n = i := by
  unfold Piece rowsAt colsAt at h h'
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, h0, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> rcases h' with ⟨rfl, rfl, h'⟩ | ⟨rfl, h0', rfl, h'⟩ | ⟨rfl, rfl, h'⟩ <;> interval_cases r <;> interval_cases r' <;>
    (try simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero] at h h' hu hu') <;> first | (exfalso; revert h0; decide) | (exfalso; revert h0'; decide) | exact ⟨rfl, rfl⟩ | (exfalso; omega) | (exfalso; rcases u with _ | _ | u <;> rcases v with _ | _ | v <;> simp [mate] at hu hu' <;> omega)
theorem piece_one {a a' : Nat} (h : Piece r s n ds o) (hr : r < 4) (hu : ds[u]? = some a) (hu' : ds[v]? = some a') (ha : lead a = lead a') : u = v ∧ a = a' := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, h, rfl, -⟩ | ⟨-, rfl, -⟩ <;> interval_cases r <;> rcases u with _ | _ | u <;> rcases v with _ | _ | v <;> simp [mate] at hu hu' <;> subst hu hu' <;> simp [lead] at ha ⊢
/-- Byte `p` is of stage `s`. -/
def Of (s p : Nat) : Prop := rowsAt s ≤ p ∧ p < rowsAt s + 16384 ∨ colsAt s ≤ p ∧ p < colsAt s + 8192
/-- Every byte of a stage is of a piece. -/
theorem piece_of (hp : Of s p) (hr : rt < 4) : ∃ r n, (r, n) ∈ Wd.sources (lead rt) ∧ ∀ {ds o}, Piece r s n ds o → (∃ u : Nat, ds[u]? = some rt) ∧ o ≤ p ∧ p < o + 8192 := by
  unfold Of at hp
  have hs : p < rowsAt s + 8192 ∨ rowsAt s + 8192 ≤ p := by omega
  have ro {A : Nat → Prop} : A 0 ∨ A 1 → ∃ u, A u := fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩)
  by_cases h1 : p < rowsAt s + 16384 ∧ rowsAt s ≤ p
  · by_cases h2 : p < rowsAt s + 8192
    · refine ⟨if rt % 2 = 0 then 1 else lead rt, 0, by interval_cases rt <;> decide, fun h => ?_⟩
      rcases h with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> [skip; cases h; cases h]
      interval_cases rt <;> simp [lead] <;> first | exact ⟨ro (by simp), by omega⟩ | omega
    · refine ⟨if rt % 2 = 0 then 3 else lead rt, if rt % 2 = 0 then 0 else 1, by interval_cases rt <;> decide, fun h => ?_⟩
      interval_cases rt <;> rcases h with ⟨h, rfl, rfl⟩ | ⟨h, -, rfl, rfl⟩ | ⟨h, -⟩ <;> simp [lead] at h ⊢ <;> first | exact ⟨ro (by simp), by omega⟩ | omega
  · refine ⟨mate rt, 2, by interval_cases rt <;> decide, fun h => ?_⟩
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ <;> [cases h; cases h; skip]
    exact ⟨⟨0, by interval_cases rt <;> rfl⟩, by omega⟩

/-! ## Units -/

/-- Where a copy stands. -/
theorem load_step (R : W.Right) (D : W.Do t i x j' y e) (hx : x.act = .load ds o o' b X Y Z) : wp t = 2 ∧ ln t = el t ∧ ∃ v < W.sq (clu t), ∃ j < steps k, x.v = v + 1 ∧ x.j = j + 1 ∧ (if j < 8 then 448 else 504) + 5 < x.i ∧
    o' = fullAt ((v * steps k + j) % 8) ∧ Piece (rk k t.1) ((v * steps k + j) % 8) (Wd.part x.i) ds o := by
  have ⟨hw, hl⟩ : wp t < 8 ∧ ln t < 32 := ⟨W.set.wp_lt t, ln_lt t⟩
  have h := at_acts hw hl (R.mem D).1
  unfold At at h; rw [hx] at h
  obtain ⟨h2, v, hv, j, hj, h⟩ := h
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := load_at h hx
  exact ⟨h2, (R.mem D).2 h6, v, hv, j, hj, h3, h4, h5, h7, h8⟩

theorem load_rcd (R : W.Right) (D : W.Do t i x j y e) (hx : x.act = .load ds o o' b X Y Z) : j = 0 ∧ y = .issue .bulkMb ∧ ∃ us : List (List (Access Loc Nat .unit)), W.Rcd t i x ⟨[us.map fun _ => .issue .bulkMb], us⟩ ∧ us.length = ds.length ∧
    ∀ (u : Nat) r, ds[u]? = some r → ∃ U, us[u]? = some U ∧ LoadUnit k d (bl k t.1 r) o (bl k t.1 (lead r)) o' b X Y Z U := by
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

/-- What the unit of a copy does: it reads what the host gave, writes the piece of the stage of a block `r`, and signals to that block's pair. -/
theorem load_unit (R : W.Right) (D : W.Do t i x j y i0) (hx : x.act = .load ds o o' b X Y Z) {a : Access Loc E .unit} (he : W.H.ev e = .unit i0 a) : ∃ (u r : Nat), ds[u]? = some r ∧ W.name i0 = .own t i 0 u ∧
    ((∃ s v, a = ⟨s, .read .weak (.feed .src) v⟩ ∧ ∀ l ∈ s, Given k d l) ∨ (∃ z, a = .signal (mb (bl k t.1 (lead r)) o') (.mb 0 (-(8192 : Nat))) z) ∨ (∀ l ∈ a.fp, l ∈ by_ (bl k t.1 r) o 8192) ∧ Puts a.op) := by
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

/-! ## What a wait has heard -/

/-- A unit's signal to a block, heard by a wait there. -/
theorem heard {up : Upd} {z z' : Val} {cd : Cond} {sc : Scope} (hi : W.H.ev i0 = .own t (t, i) j y) (he : W.H.ev sg = .unit i0 (.signal (mb c o) up z)) (hu : up.obj = true) (hq : W.H.ev q = .own m (m, i') j' (.acc ⟨mb c o, .read (.strong .acquire sc) (.wait cd) z'⟩))
    (hm : m.1.val = c) (hs : sc = .cta ∨ sc = .cluster) (ho : W.H.MorallyStrong sg q → W.H.Obs sg q) : W.H.Obs sg q ∧ W.H.BasePath sg q := by
  have hsg : W.H.ctaOf sg = c := by
    have h5 : mb c o = sm c o :: (mb c o).tail := by simp [by_, List.range_succ_eq_map]
    simp only [ctaOf, thOf, he, hi, Access.signal]
    rw [h5, List.find?_cons_of_pos (by simp [W.sp_sm])]
    simp [W.sp_sm]
  have ms : W.H.MorallyStrong sg q := ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Access.signal, Op.scope?, cluOf, hsg, W.cta_own hq, hm], by
      rcases hs with rfl | rfl <;> simp [ScopeIncludes, scope?, acc?, hq, Op.mapR, Op.scope?, cluOf, hsg, W.cta_own hq, hm]⟩, by
    rw [proxy_own hq]; simp [Exec.proxy, he, Access.signal, Op.obj, Op.operand?, hu], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, he, hq, Access.signal, Ev.fp], .inl (by simp [Exec.address, he, hq])⟩⟩
  have hs := ho ms
  refine ⟨hs, (Sync.of_obs hs (by simp [rel, acc?, he, Access.signal, Op.rel]) (heads_own hq rfl fun _ => rfl) (by simp [acq, acc?, hq, Op.mapR, Op.acq]) ms ?_).base ?_ (not_restrictedFence_acc hq)⟩
  · rintro rfl; rw [hq] at he; cases he
  · rintro ⟨_, _, _, _, h⟩; rw [he] at h; cases h

/-- **Whoever waits until a stage is full has heard each piece of each filling so far.** -/
theorem heard_full (R : W.Right) {M : Nat} {cd : Cond} {z' : Val} (Dq : W.Do m i' x' j' (.acc ⟨mb m.1 (fullAt (g % 8)), .read (.strong .acquire .cta) (.wait cd) z'⟩) q) (hq : W.bars.wait (.full m.1 (g % 8)) M q) (hg : g / 8 < M) (hs : (r, n) ∈ Wd.sources (rk k m.1)) :
    ∃ (t : Thread k) (i u rt : Nat) (x : Entry) (i0 sg : E) (z : Val) (ds : List Nat) (o : Nat) (b : Arr) (X Y Z : Nat), W.Do t i x 0 (.issue .bulkMb) i0 ∧ t.1.val = bl k m.1 r ∧ 0 < x.v ∧ 0 < x.j ∧ x.g k = g ∧ Wd.part x.i = n ∧ x.act = .load ds o (fullAt (g % 8)) b X Y Z ∧
      ds[u]? = some rt ∧ W.name i0 = .own t i 0 u ∧ bl k t.1 (lead rt) = m.1.val ∧ W.H.ev sg = .unit i0 (.signal (mb m.1 (fullAt (g % 8))) (.mb 0 (-(8192 : Nat))) z) ∧ W.H.BasePath sg q := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hs
  have hp6 : p < 6 := by
    have := (List.getElem?_eq_some_iff.1 hp).1
    unfold Wd.sources at this; split at this <;> exact this
  obtain ⟨sg, ⟨-, -, t, i, x, i0, ⟨hn, hw, h0, h0', hG, h | ⟨-, ⟨ds, o, b, X, Y, Z, hx⟩, h⟩⟩, hh⟩, -, ho⟩ := (((W.rules R).good W.ha q).wait hq).reached (g / 8) hg (p + 1) (show p + 1 < 1 + 6 by omega)
  · exact absurd h.1 (Nat.succ_ne_zero p)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj (hp.symm.trans h))
  have hup : (Wd.mode k (.full m.1 (g % 8))).upd (p + 1) = .mb 0 (-(8192 : Nat)) := by
    change (Ring.Mode.ring 1 [8192, 8192, 8192, 8192, 8192, 8192]).upd (p + 1) = _
    interval_cases p <;> rfl
  rw [hup] at hh
  cases hh with
  | own D' => obtain ⟨-, h, -⟩ := load_rcd R D' hx; cases h
  | @unit _ z _ _ D' he =>
    obtain ⟨-, h, -⟩ := load_rcd R D' hx; cases h
    obtain ⟨u, rt, hu, hi, ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨-, h⟩⟩ := load_unit R D' hx he
    · simp [Access.signal] at h
    · refine ⟨t, i, u, rt, x, i0, sg, z, ds, o, b, X, Y, Z, D', ?_, h0, h0', by unfold Entry.g; omega, h2.symm, hx, hu, hi, (by_inj (by decide) (congrArg Access.fp h :)).symm, he, (heard D'.ev he rfl Dq.ev rfl (.inl rfl) ho).2⟩
      have := W.set.rk_lt t.1
      rw [h1, ← W.set.bl_bl m.1.isLt (r := 0) (by decide) this]
      change bl k t.1 0 = bl k m.1 0 at hn
      rw [← hn, W.set.bl_bl t.1.isLt (by decide) this, W.set.bl_rk t.1.isLt]
    · exact h.elim

theorem commit_rcd (R : W.Right) (D : W.Do t i x j y e) (hx : x.act = .commit o ds) : y = .issue .commit ∧ j = 0 := by
  obtain ⟨r, n, h, hn⟩ := D.rcd R (by rw [hx]; nofun)
  obtain ⟨m, hd⟩ := h.did
  rw [hx] at hd
  generalize W.told t i = q at hd; generalize W.told t (i + 1) = q' at hd
  cases hd with
  | commit => rcases j with _ | j <;> simp at hn; exact ⟨List.eq_of_mem_replicate (List.mem_of_getElem? hn), rfl⟩
  | bad h0 => cases h0
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

/-- **Whoever waits until a stage of its block is empty has heard of each filling so far that the pair `L` has used it.** -/
theorem heard_empty (R : W.Right) {M L : Nat} {cd : Cond} {z' : Val} (Dq : W.Do m i' x' j' (.acc ⟨mb m.1 (emptyAt (g % 8)), .read (.strong .acquire .cluster) (.wait cd) z'⟩) q) (hq : W.bars.wait (.empty m.1 (g % 8)) M q) (hg : g / 8 < M) (hL : L < 4 ∧ L % 2 = 0) (h : rk k m.1 % 2 = 0 → rk k m.1 = L) :
    ∃ (t : Thread k) (i : Nat) (x : Entry) (i0 sg : E) (z : Val), W.Do t i x 0 (.issue .commit) i0 ∧ wp t = 0 ∧ ln t = el t ∧ t.1.val = bl k m.1 L ∧ x.InStep k (W.sq (clu t)) ∧ x.g k = g ∧ x.i = 1006 ∧
      W.H.ev sg = .unit i0 (.signal (mb m.1 (emptyAt (g % 8))) (.mb 1 0) z) ∧ W.H.Obs sg q ∧ W.H.BasePath sg q := by
  have hr := W.set.rk_lt m.1
  obtain ⟨p, hp, hp'⟩ : ∃ p, p < 1 + rk k m.1 % 2 ∧ ∀ r, (rk k m.1 = 0 ∧ r = 0 ∧ p = 0 ∨ rk k m.1 = 2 ∧ r = 2 ∧ p = 0 ∨ rk k m.1 % 2 = 1 ∧ r = 2 * p ∧ p < 2) → r = L :=
    ⟨if rk k m.1 % 2 = 0 then 0 else L / 2, by split <;> omega, fun r => by split <;> omega⟩
  obtain ⟨sg, ⟨-, -, t, i, x, i0, ⟨hn, hw, h0, h0', hG, hx, hs⟩, hh⟩, -, ho⟩ := (((W.rules R).good W.ha q).wait hq).reached (g / 8) hg p hp
  have hup : (Wd.mode k (.empty m.1 (g % 8))).upd p = .mb 1 0 := by
    change (if p = 0 then _ else if p < 1 + rk k m.1 % 2 then _ else _) = _
    rw [ite_eq_left hp]; exact ite_self _
  rw [hup] at hh
  cases hh with
  | own D' => obtain ⟨h, -⟩ := commit_rcd R D' hx; cases h
  | @unit _ z _ _ D' he =>
    obtain ⟨h, -⟩ := commit_rcd R D' hx; cases h
    have hst := R.stand D'
    unfold Stand at hst; rw [hx] at hst
    obtain ⟨-, -, hle, ⟨hin, hi, -⟩ | ⟨-, -, -, h, -⟩⟩ := hst
    · obtain ⟨h1, h2⟩ := heard D'.ev he rfl Dq.ev rfl (.inr rfl) ho
      refine ⟨t, i, x, i0, sg, z, D', hw, (R.mem D').2 hle, ?_, hin, by unfold Entry.g; omega, hi, he, h1, h2⟩
      have := W.set.rk_lt t.1
      rw [← hp' _ hs, ← W.set.bl_bl m.1.isLt (r := 0) (by decide) this]
      change bl k t.1 0 = bl k m.1 0 at hn
      rw [← hn, W.set.bl_bl t.1.isLt (by decide) this, W.set.bl_rk t.1.isLt]
    · unfold emptyAt tfullAt at h; omega

end Lachesis.Gemm.Stg
