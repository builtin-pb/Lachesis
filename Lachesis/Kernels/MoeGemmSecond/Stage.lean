import Kernels.MoeGemmSecond.Next

/-! # The bytes of a stage

A stage's tokens, weights and scales are copied in by the lane that has the copies made, the scales turned, and all used by the products. `Stg` says which of these a step's access is; two of them that meet at a byte are in order.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

/-- The asynchronous operation that an action issues. -/
def Act.op : Act → Option AsyncOp
  | .load .. => some .bulkMb | .store .. => some .bulkGroup | .cp .. => some (.tcCp true) | .mma _ a _ _ => some (.mma (128 * a) (256, 128)) | .commit _ => some .commit | .tcld .. => some .tcLd | _ => none

/-- An access of block `c`'s shared memory alone. -/
structure Lc {k : KLaunch} {E : Type} (G : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (e : E) : Prop where
  ne : G.fp e ≠ []
  home : ∀ l, G.In e l → G.space l = .shared ∧ G.home l = c
  prox : G.proxy e = .generic ∨ G.proxy e = .async

theorem Lc.cta {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} {e : E} (h : Lc G c e) (ha : G.proxy e = .async) : G.ctaOf e = c := ctaOf_shared ha h.home h.ne

/-- A fence of the block's shared memory orders what comes before it and what comes after. -/
theorem Lc.cross {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} {x y f : E} (hx : Lc G c x) (hy : Lc G c y) (ne : x ≠ y) {t r j} (hf : G.ev f = .own t r j (.fence (.proxy (.sp .shared)))) (hc : G.ctaOf f = c) (h1 : G.BaseCause x f) (h2 : G.BasePath f y) : G.Cause x y := by
  have fence {z : E} (hz : Lc G c z) (ha : G.proxy z = .async) : G.ProxyFence f f z :=
    .shared hf ha ((hz.cta ha).trans hc.symm) fun l hl => by rw [hc]; exact hz.home l hl
  exact .inl (.cross ne h1 (hx.prox.elim .inl fun h => .inr (.inl (fence hx h))) (hy.prox.imp_right (fence hy)) h2)

theorem Lc.same {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} {x y : E} (hx : Lc G c x) (hy : Lc G c y) (ne : x ≠ y) (hp : G.proxy x = G.proxy y) (h : G.BaseCause x y) : G.Cause x y :=
  .inl (h.one_proxy ne hp (hx.prox.imp_right fun h => (hx.cta h).trans (hy.cta (hp ▸ h)).symm))

/-- Where a kind of bytes lies in stage `s`: two of scales, the tokens, the weights. -/
def offB (b s : Nat) : Nat := if b = 2 then sfaAt s else if b = 3 then sfbAt s else if b = 5 then tokAt s else wtAt s
def lenB (b : Nat) : Nat := if b = 2 ∨ b = 3 then 512 else if b = 5 then 8192 else 16384
/-- Which byte is of which kind and stage. -/
def Rg (b s p : Nat) : Prop := s < 8 ∧ (b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 6) ∧ offB b s ≤ p ∧ p < offB b s + lenB b
theorem Rg.inj {b s b' s' p : Nat} (h : Rg b s p) (h' : Rg b' s' p) : b = b' ∧ s = s' := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨h1', h2', h3', h4'⟩ := h'
  rcases h2 with rfl | rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl | rfl <;> simp [offB, lenB, sfaAt, sfbAt, tokAt, wtAt] at h3 h4 h3' h4' <;> omega

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Waits" => Plan.wait (bars k d runs P ts H)

/-- Event `e` is, in step `g`, a use of block `c`'s bytes of kind `b`: 0 the copy that fills them, 1 a read and 2 a write of the warp that turns scales, 3 a read of the warp that multiplies. -/
inductive Stg (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c g b : Nat) : Nat → E → Prop
  | copy {t x i i0 e fp q} (D : Do k d runs P ts H t x i 0 (.issue .bulkMb) i0) (hc : t.1.val = c) (hw : wp t = 0) (hl : Lead t) (hn : x.ph = 1 ∧ x.n = 64 * g + b) (h4 : b ≤ 3 → g % 4 = 0) (he : H.ev e = .unit i0 ⟨fp, .copy q⟩) (hf : ∀ l, l ∈ fp ↔ l ∈ by_ c (offB b (g % 8)) (lenB b)) : Stg k d runs P ts H c g b 0 e
  | load {t x i e o v} (D : Do k d runs P ts H t x i 0 (.acc ⟨by_ c o 4, .read .weak .ret v⟩) e) (hc : t.1.val = c) (hw : wp t = 2) (hb : b = 2 ∨ b = 3) (hn : x.ph = 1 ∧ ∃ j < 4, x.n = 64 * g + (6 * b - 11) + j) (h4 : g % 4 = 0) : Stg k d runs P ts H c g b 1 e
  | turn {t x i e o n} (D : Do k d runs P ts H t x i 0 (.acc ⟨by_ c o 4, .write .weak n⟩) e) (hc : t.1.val = c) (hw : wp t = 2) (hb : b = 2 ∨ b = 3) (hn : x.ph = 1 ∧ x.n = 64 * g + 6 * (b - 1)) (h4 : g % 4 = 0) (ho : ∃ j < 4, o = offB b (g % 8) + 16 * ln t + 4 * j) : Stg k d runs P ts H c g b 2 e
  | use {t x i i0 e a fp v} (D : Do k d runs P ts H t x i 0 (.issue a) i0) (ha : a.tcgen05 = true ∧ a.committed = true ∧ a.asyncProxy = true) (hc : t.1.val = ld c) (hw : wp t = 1) (hl : Lead t) (hn : x.ph = 1 ∧ 64 * g + 7 < x.n ∧ x.n < 64 * g + 16) (h4 : b ≤ 3 → g % 4 = 0) (he : H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) v⟩) (hne : fp ≠ []) (hf : ∀ l ∈ fp, ∃ p, l = sm c p) : Stg k d runs P ts H c g b 3 e

variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g g' κ κ' : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {w w' : Wd} {y y' : Ev Loc} {s β : Nat}
include W

theorem sp_sm (c o : Nat) : H.space (sm c o) = .shared ∧ H.home (sm c o) = c := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  rw [hsp, hh, sm_eq]; exact ⟨rfl, rfl⟩

theorem lc_own {b : Access Loc Empty .thread} (D : Doo t x i j (.acc b) e) (hf : b.fp = by_ c o n) (hn : 0 < n) (hop : ∀ v, b.op ≠ .nc v) : Lc H c e := by
  have hfp : H.fp e = by_ c o n := by simp [Exec.fp, D.ev, Ev.fp, hf]
  refine ⟨?_, fun l hl => ?_, .inl (proxy_own D.ev fun fp v h => ?_)⟩
  · rw [hfp]; intro h
    have : sm c o ∈ by_ c o n := mem_by.2 ⟨o, rfl, by omega, by omega⟩
    rw [h] at this; cases this
  · rw [Exec.In, hfp] at hl
    obtain ⟨p, rfl, -⟩ := mem_by.1 hl; exact W.sp_sm c p
  · cases h; exact hop v rfl

theorem lc_unit {b : Access Loc E .unit} {a : AsyncOp} (hi : H.ev i0 = .own t (t, i) j (.issue a)) (ha : a.asyncProxy = true) (he : H.ev e = .unit i0 b) (hne : b.fp ≠ []) (hf : ∀ l ∈ b.fp, ∃ p, l = sm c p) (hop : b.op.obj = false ∧ ∀ v, b.op.operand? ≠ some (.map v)) : Lc H c e ∧ H.proxy e = .async := by
  have home l (hl : l ∈ b.fp) : H.space l = .shared ∧ H.home l = c := by obtain ⟨p, rfl⟩ := hf l hl; exact W.sp_sm c p
  have hp : H.proxy e = .async := proxy_async he hop.1 (c := a) (by simp [asyncOp, hi]) ha (fun l hl => by rw [(home l hl).1]; exact nofun) hop.2
  exact ⟨⟨by simpa [Exec.fp, he] using hne, fun l hl => home l (by simpa [Exec.In, Exec.fp, he] using hl), .inr hp⟩, hp⟩

theorem Stg.lc (h : Stg k d runs P ts H c g β κ e) : Lc H c e ∧ (H.proxy e = .async ↔ κ = 0 ∨ κ = 3) := by
  cases h with
  | copy D hc hw hl hn h4 he hf =>
    obtain ⟨h1, h2⟩ := W.lc_unit (a := .bulkMb) D.ev rfl he (c := c) (by
      intro h; simp only at h
      have : sm c (offB β (g % 8)) ∈ by_ c (offB β (g % 8)) (lenB β) := mem_by.2 ⟨_, rfl, le_rfl, by unfold lenB; split <;> (try split) <;> omega⟩
      rw [← hf, h] at this; cases this) (fun l hl => by obtain ⟨p, h, -⟩ := mem_by.1 ((hf l).1 hl); exact ⟨p, h⟩) ⟨rfl, by simp [Op.operand?]⟩
    exact ⟨h1, by simp [h2]⟩
  | load D => exact ⟨W.lc_own D rfl (by decide) (by simp), by rw [proxy_own D.ev]; simp⟩
  | turn D => exact ⟨W.lc_own D rfl (by decide) (by simp), by rw [proxy_own D.ev]; simp⟩
  | use D ha hc hw hl hn h4 he hne hf =>
    obtain ⟨h1, h2⟩ := W.lc_unit D.ev ha.2.2 he hne hf ⟨rfl, by simp [Op.operand?]⟩
    exact ⟨h1, by simp [h2]⟩

/-- A step's filling comes before `e`: what its wait has heard, and, where there are scales, the fence of the block's shared memory. -/
def Filled (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c g : Nat) (e : E) : Prop :=
  ∃ (q : E) (t : Thread k) (xq : Entry) (iq : Nat) (v : Val), Plan.wait (bars k d runs P ts H) (.empty c (g % 8)) (g / 8) q ∧ Do k d runs P ts H t xq iq 1 (.acc ⟨mb c (emptyAt (g % 8)), .read (.strong .acquire .cluster) (.wait (.parity (odd (g / 8)))) v⟩) q ∧ t.1.val = c ∧ H.BasePath q e ∧
    (g % 4 = 0 → ∃ x i f, Do k d runs P ts H t x i 0 (.fence (.proxy (.sp .shared))) f ∧ H.BasePath q f ∧ H.BasePath f e)

omit W in
theorem Filled.go (h : Filled k d runs P ts H c g a) (hp : H.BasePath a b) : Filled k d runs P ts H c g b := by
  obtain ⟨q, t, xq, iq, v, h1, h2, h3, h4, h5⟩ := h
  exact ⟨q, t, xq, iq, v, h1, h2, h3, h4.trans hp, fun h => by obtain ⟨x, i, f, a1, a2, a3⟩ := h5 h; exact ⟨x, i, f, a1, a2, a3.trans hp⟩⟩

theorem filled_copy (D : Doo t x i j y e) (hc : t.1.val = c) (hw : wp t = 0) (hl : Lead t) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 1 < x.n ∧ x.n < 64 * g + 64) (hy : tcEv y = false) : Filled k d runs P ts H c g e := by
  subst hc
  obtain ⟨q, iq, xq, s, v, hq, hi, h1, h2, Dq⟩ := W.waited D (w := .empty t.1 (g % 8)) (m := g / 8) (Nat.mod_lt _ (by decide)) rfl (fun _ => hl) ⟨hw, by omega⟩ fun x' h h' => lt_at h hn.1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  have hs : s = .cluster := by
    obtain ⟨-, t', x', i', s', v', hwt, D', h⟩ := W.wait_ev hq
    have h9 := D'.ev.symm.trans Dq.ev
    simp only [Event.own.injEq, Ev.acc.injEq, Access.mk.injEq, Op.read.injEq, Strength.strong.injEq, Prod.mk.injEq] at h9
    obtain ⟨rfl, ⟨-, rfl⟩, -, -, ⟨-, rfl⟩, -⟩ := h9
    rcases h with h | ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨c, s, h, -, h3⟩⟩
    · exact h
    · cases h
    · cases h
    · cases h
      obtain ⟨⟨r1, a1⟩, -⟩ := D'; obtain ⟨⟨r2, a2⟩, -⟩ := Dq
      have := a1.tag.symm.trans a2.tag; cases this
      simp only [Wd.step, Wd.skew] at h2; omega
  subst hs
  refine ⟨q, t, xq, iq, v, hq, Dq, rfl, W.path Dq D (.inl hi) rfl hy, fun h4 => ?_⟩
  obtain ⟨jf, xf, f, hj, h3, h5, Df⟩ := W.fence_copy D hw hl hg h4 ⟨hn.1, hn.2.1⟩
  exact ⟨xf, jf, f, Df, W.path Dq Df (.inl ((W.idx Dq Df).2 (lt_at h1 h3 (by simp only [Wd.step, Wd.skew] at h2; omega)))), W.path Df D (.inl hj) rfl hy⟩

/-- The two lanes that stand for their warps. -/
theorem copier (c : Nat) (hc : c < 148) : ∃ u : Thread k, u.1.val = c ∧ wp u = 0 ∧ Lead u := by
  have h := elected_lt (k := k) c 0
  obtain ⟨u, h1, h2⟩ := W.thread c (Elected k c 0) hc (by omega)
  have hw : wp u = 0 := by change u.2.val / 32 = 0; omega
  exact ⟨u, h1, hw, by unfold Lead; rw [hw, h1]; change u.2.val % 32 = _; omega⟩
theorem turner (c : Nat) (hc : c < 148) : ∃ u : Thread k, u.1.val = c ∧ wp u = 2 := by
  obtain ⟨u, h1, h2⟩ := W.thread c 64 hc (by omega)
  exact ⟨u, h1, by change u.2.val / 32 = 2; omega⟩

/-- A wait of the turning warp comes after the filling. -/
theorem filled_sf (hq : Waits (.sf c (g % 8)) m q) (hj : g / 8 < m) (hc : c < 148) (hg : g < 16 * its k c) : Filled k d runs P ts H c g q := by
  obtain ⟨u, h1, h2, h3⟩ := W.copier c hc
  obtain ⟨xa, i, a, y, hph, hn, D, hy, hp⟩ := W.heard_open hq hj h1 h2 h3
  exact (W.filled_copy D h1 h2 h3 hg ⟨hph, by omega, by omega⟩ hy).go hp

theorem turned (D : Doo t x i j y e) (hc : t.1.val = c) (hw : wp t = 2) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g < x.n) (hy : tcEv y = false) : ∃ q, Waits (.sf c (g % 8)) (g / 8 + 1) q ∧ H.BasePath q e := by
  subst hc
  obtain ⟨q, iq, xq, s, v, hq, hi, h1, h2, Dq⟩ := W.waited D (w := .sf t.1 (g % 8)) (m := g / 8 + 1) (Nat.mod_lt _ (by decide)) rfl (fun h => by omega) ⟨hw, g / 8, rfl, by omega⟩ fun x' h h' => lt_at h hn.1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  exact ⟨q, hq, W.path Dq D (.inl hi) rfl hy⟩

theorem filled_full (hq : Waits (.full (ld c) (g % 8)) m q) (hj : g / 8 < m) (hc : c < 148) (hg : g < 16 * its k c) : Filled k d runs P ts H c g q := by
  obtain ⟨u, h1, h2⟩ := W.turner c hc
  obtain ⟨xa, i, a, y, hph, hn, D, hy, hp⟩ := W.heard_turn (u := u) hq hj (by rw [h1]) h2
  obtain ⟨q', hq', hp'⟩ := W.turned D h1 h2 (g := g) hg ⟨hph, by omega⟩ hy
  exact ((W.filled_sf hq' (by omega) hc hg).go hp').go hp

theorem used (D : Doo t x i 0 (.issue c') i0) (ht : c'.tcgen05 = true) (hc : t.1.val = ld c) (hw : wp t = 1) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 6 < x.n) : ∃ q, Waits (.full (ld c) (g % 8)) (g / 8 + 1) q ∧ H.BasePath q i0 := by
  have h2 : t.1.val % 2 = 0 := by rw [hc]; unfold ld; omega
  have hi : its k t.1 = its k c := W.its_ld (by rw [hc, ld_idem])
  obtain ⟨q, iq, xq, s, v, hq, hi', h1, h3, Dq⟩ := W.waited D (w := .full (ld c) (g % 8)) (m := g / 8 + 1) ⟨Nat.mod_lt _ (by decide), by unfold ld; omega⟩ hc (fun h => by omega) ⟨hw, g / 8, rfl, by rw [hi]; omega⟩ fun x' h h' => lt_at h hn.1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  simp only [Wd.step, Wd.skew] at h3
  exact ⟨q, hq, W.to_work (g := g) Dq rfl ⟨h1, by omega⟩ D ht hn hw h2 (by rw [hi]; exact hg)⟩

theorem Do.lt148 (D : Doo t x i j y e) : t.1.val < 148 := W.set.cta t

/-- **Every use of a stage's bytes comes after its step's filling was waited for.** -/
theorem Stg.after (h : Stg k d runs P ts H c g β κ e) (hg : g < 16 * its k c) (hc : c < 148) (hβ : 2 ≤ β ∧ β ≤ 6) : Filled k d runs P ts H c g e := by
  cases h with
  | copy D h1 hw hl hn h4 he hf =>
    exact (W.filled_copy D h1 hw hl hg ⟨hn.1, by omega, by omega⟩ rfl).go (IssueEdge.base ⟨by simp [Exec.obj, acc?, he, Op.obj], by simp [issueOf, he]⟩)
  | load D h1 hw hb hn h4 =>
    obtain ⟨hph, j, hj, hn⟩ := hn
    obtain ⟨q, hq, hp⟩ := W.turned D h1 hw hg ⟨hph, by omega⟩ rfl
    exact (W.filled_sf hq (by omega) hc hg).go hp
  | turn D h1 hw hb hn h4 =>
    obtain ⟨q, hq, hp⟩ := W.turned D h1 hw hg ⟨hn.1, by omega⟩ rfl
    exact (W.filled_sf hq (by omega) hc hg).go hp
  | use D ha h1 hw hl hn h4 he hne hf =>
    obtain ⟨q, hq, hp⟩ := W.used D ha.1 h1 hw hg ⟨hn.1, by omega⟩
    exact (W.filled_full hq (by omega) hc hg).go (hp.trans (IssueEdge.base ⟨by simp [Exec.obj, acc?, he, Op.obj], by simp [issueOf, he]⟩))

/-! ## What a step's uses come before -/

/-- An entry of one issue has it once. -/
theorem issue_eq (D : Doo t x i 0 (.issue .bulkMb) a) (D' : Doo t x' i' 0 (.issue .bulkMb) b) (hp : x.ph = x'.ph) (hn : x.n = x'.n) : a = b := by
  obtain ⟨⟨r, hs⟩, h1⟩ := D; obtain ⟨⟨r', hs'⟩, h2⟩ := D'
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hp, hn])
  obtain ⟨r1, j, hr, hj, -⟩ := W.own h1
  rw [W.in_runs hs.rec_] at hr; cases hr
  have hd := hs.is
  unfold Is at hd
  generalize x.act = a at hd
  cases hd <;> (try simp at hj)
  case load => exact W.only hs rfl h1 h2
  case cp => exact absurd (List.mem_of_getElem? hj) (by simp)
  all_goals (rcases j with _ | _ | j <;> (try simp at hj) <;> (try cases hj))

/-- A copy is over at its own signal. -/
theorem copied {fp : Fp} {o' : Nat} {up : Upd} {v : Val} {q' : E} (he : H.ev e = .unit i0 ⟨fp, .copy q'⟩) (ha : H.ev a = .unit i0 (.signal (mb c o') up v)) (hu : up.obj) (hi : H.ev i0 = .own t (t, i) j (.issue .bulkMb)) :
    H.BaseCause e a ∧ H.IsBulk e ∧ H.CompletedBy e a := by
  have h : H.CompletedBy e a := ⟨by simp [Exec.obj, acc?, he, Op.obj], .inl ⟨⟨i0, by simp [issueOf, he], by simp [issueOf, ha]⟩, by simp [Exec.obj, acc?, ha, Access.signal, Op.obj, hu]⟩⟩
  exact ⟨h.reach, ⟨i0, by simp [issueOf, he], by simp [asyncOp, hi, AsyncOp.bulk]⟩, h⟩

/-- The copy of scales, told to the warp that turns them. -/
theorem copy_sf {fp : Fp} {q' : E} (D : Doo t x i 0 (.issue .bulkMb) i0) (hc : t.1.val = c) (hw : wp t = 0) (hl : Lead t) (hb : β = 2 ∨ β = 3) (hn : x.ph = 1 ∧ x.n = 64 * g + β) (h4 : g % 4 = 0) (he : H.ev e = .unit i0 ⟨fp, .copy q'⟩)
    (hq : Waits (.sf c (g % 8)) m q) (hj : g / 8 < m) : ∃ a, H.BaseCause e a ∧ H.IsBulk e ∧ H.CompletedBy e a ∧ (∃ b, H.ev a = .unit i0 b) ∧ H.BasePath a q := by
  obtain ⟨xa, i', i1, a, v, n, h1, h2, D', ha, hp⟩ := W.heard_scale hq hj hc hw hl (by omega) (b := β - 2) (by omega)
  obtain rfl := W.issue_eq D D' (by omega) (by omega)
  obtain ⟨a1, a2, a3⟩ := W.copied he ha rfl D.ev
  exact ⟨a, a1, a2, a3, ⟨_, ha⟩, hp⟩

/-- Whatever is done to a stage's bytes before the products has been told to the warp that multiplies. -/
theorem Stg.mt (h : Stg k d runs P ts H c g β κ e) (hκ : κ < 3) (hc : c < 148) (hg : g < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) (hq : Waits (.full (ld c) (g % 8)) m q) (hj : g / 8 < m) : H.BaseCause e q := by
  cases h with
  | @copy t x i i0 _ _ _ D h1 hw hl hn h4 he hf =>
    by_cases hb : β ≤ 3
    · obtain ⟨u, h1', h2⟩ := W.turner c hc
      obtain ⟨xa, i', a, y, hph, hn', Da, hy, hp⟩ := W.heard_turn (u := u) hq hj (by rw [h1']) h2
      obtain ⟨q', hq', hp'⟩ := W.turned Da h1' h2 (g := g) hg ⟨hph, by omega⟩ hy
      obtain ⟨a', h3, -, -, -, h4'⟩ := W.copy_sf D h1 hw hl (by omega) hn (h4 hb) he hq' (by omega)
      exact h3.path ((h4'.trans hp').trans hp)
    · obtain ⟨xa, i', i1, a, v, n, h1', h2, D', ha, hp⟩ := W.heard_tile (u := t) hq hj (by rw [h1]) hw hl (b := β - 5) (by omega)
      obtain rfl := W.issue_eq D D' (by omega) (by omega)
      exact (W.copied he ha rfl D.ev).1.path hp
  | @load t x i _ o v D h1 hw hb hn h4 =>
    obtain ⟨xa, i', a, y, hph, hn', Da, hy, hp⟩ := W.heard_turn (u := t) hq hj (by rw [h1]) hw
    obtain ⟨hph', j, hj, hn⟩ := hn
    exact ((W.path D Da (.inl ((W.idx D Da).2 (lt_at hph' hph (by omega)))) rfl hy).trans hp) |> BasePath.reach
  | @turn t x i _ o v D h1 hw hb hn h4 =>
    obtain ⟨xa, i', a, y, hph, hn', Da, hy, hp⟩ := W.heard_turn (u := t) hq hj (by rw [h1]) hw
    exact ((W.path D Da (.inl ((W.idx D Da).2 (lt_at hn.1 hph (by omega)))) rfl hy).trans hp) |> BasePath.reach
  | use => omega

/-- **A stage is filled again only when all that a step does to its bytes is over.** -/
theorem Stg.before (h : Stg k d runs P ts H c g β κ e) (hκ : κ < 4) (hc : c < 148) (hg : g < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) {tq : Thread k} {xq : Entry} {iq : Nat} {v : Val} (hq : Waits (.empty c (g % 8)) m q)
    (Dq : Doo tq xq iq 1 (.acc ⟨mb c (emptyAt (g % 8)), .read (.strong .acquire .cluster) (.wait (.parity (odd m))) v⟩) q) (hct : tq.1.val = c) (hj : g / 8 < m) : H.BaseCause e q := by
  obtain ⟨u, xa, i, i1, a, v', h1, h2, hl', hph, hn', hlt, D', ha, hp, qf, hqf, hpf⟩ := W.next hq Dq hct (Nat.mod_lt _ (by decide)) hj
  by_cases h3 : κ < 3
  · exact (Stg.mt W h h3 hc hg hβ hqf (by omega)).path hpf
  cases h with
  | @use t x i' i0 _ a' fp v D ha' h1' hw hl hn h4 he hne hf =>
    obtain rfl : u = t := W.lead_ext hl' hl (by omega) (by omega)
    have hpo : H.po i0 i1 := W.po D.ev D'.ev (.inl ((W.idx D D').2 (lt_at hn.1 hph (by omega))))
    refine (CompletedBy.reach ⟨by simp [Exec.obj, acc?, he, Op.obj], .inr ⟨i0, a', ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩, ?_⟩⟩).path hp
    simp only [TrackedByArm, ha]
    exact ⟨hpo, .inl ⟨by simp [asyncOp, D'.ev], ha'.2.1⟩⟩
  | copy | load | turn => omega

/-! ## The order of two uses -/

/-- What a warp's barrier puts in order. -/
theorem across (D : Doo t x i j y e) (D' : Doo u x' i' j' y' e') (hc : t.1 = u.1) (hw : wp t = wp u) {x0 : Entry} {l : Nat} (h0 : x0 ∈ plan u) (ha : x0.act = .wbar l) (h1 : x.at_ k t.1 < x0.at_ k t.1) (h2 : x0.at_ k u.1 < x'.at_ k u.1) (hy : tcEv y = false) (hy' : tcEv y' = false) : H.BasePath e e' := by
  obtain ⟨⟨r', hs'⟩, hev'⟩ := D'
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs' h0 h2
  have hd := hsb.is
  unfold Is at hd; rw [ha] at hd
  obtain ⟨v, hv⟩ : ∃ v, (rb.own[1]?).bind (·[0]?) = some (.acc ⟨[.meet u.1 (wp u) full x0.m], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩) := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := W.there hsb hev' (.inl hlt) hv
  obtain ⟨a, ia, ka, s', v', hea, hca, hstr, -, hsync⟩ := W.met_all (u := t) hsb hb (by rw [ha]; rfl) hc hw
  rw [ha] at hstr; simp only [Act.ord, ↓reduceIte] at hstr; subst hstr
  obtain ⟨⟨r, hs⟩, hev⟩ := D
  obtain ⟨i2, r2, h3, hs2⟩ := W.came_past hca hs.mem h1
  obtain ⟨rfl, -, -⟩ := W.once hs hs2 rfl
  have hS := hsync (by simp [Exec.rel, acc?, hea, Op.rel]) (by simp [Exec.acq, acc?, hb, Op.acq]) (.of_acc hea hb (.inr ⟨by simp [ScopeIncludes, scope?, acc?, hea, Op.scope?, W.cta_own hea, W.cta_own hb, hc], by simp [ScopeIncludes, scope?, acc?, hb, Op.scope?, W.cta_own hea, W.cta_own hb, hc]⟩))
  exact ((W.po_path hev hea (.inl h3) ((Do.tc ⟨⟨r, hs⟩, hev⟩).trans hy) (by simp [tcgen05, hea])).trans (hS.base (not_restrictedFence_acc hea) (not_restrictedFence_acc hb))).trans (W.po_path hb hev' (.inl hlt) (by simp [tcgen05, hb]) ((Do.tc ⟨⟨r', hs'⟩, hev'⟩).trans hy'))

/-- What the turning warp does to scales comes before the products' use of them. -/
theorem turned_use (D : Doo t x i 0 y a) (hy : tcEv y = false) (h1 : t.1.val = c) (hw : wp t = 2) (hn : x.ph = 1 ∧ x.n < 64 * g + 13) (hg : g < 16 * its k c) (la : Lc H c a) (h' : Stg k d runs P ts H c g β 3 b) (ne : a ≠ b) : H.Cause a b := by
  obtain ⟨lb, -⟩ := Stg.lc W h'
  cases h' with
  | use D' ha' h1' hw' hl' hn' h4' he' hne' hf' =>
    obtain ⟨q, hq, hp⟩ := W.used D' ha'.1 h1' hw' hg ⟨hn'.1, by omega⟩
    obtain ⟨xa, i', a', y', hph, hn2, Da, hy', hp'⟩ := W.heard_turn (u := t) (j := g / 8) hq (by omega) (by rw [h1]) hw
    obtain ⟨jf, xf, f, hj, h3, h4, Df⟩ := W.fence_turn Da hw (g := g) (by rw [h1]; exact hg) ⟨hph, by omega⟩
    exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans h1) (BasePath.reach (W.path D Df (.inl ((W.idx D Df).2 (lt_at hn.1 h3 (by omega)))) hy rfl)) (((W.path Df Da (.inl hj) rfl hy').trans hp').trans (hp.trans (IssueEdge.base ⟨by simp [Exec.obj, acc?, he', Op.obj], by simp [issueOf, he']⟩)))

/-- **The earlier of two uses of a stage's bytes is caused before the later.** -/
theorem Stg.lt (h : Stg k d runs P ts H c g β κ a) (h' : Stg k d runs P ts H c g' β κ' b) (hs : g % 8 = g' % 8) (hκ : κ < 4) (hκ' : κ' < 4) (hc : c < 148) (hg : g < 16 * its k c) (hg' : g' < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) (ne : a ≠ b) (hlt : g < g' ∨ g = g' ∧ κ < κ') : H.Cause a b := by
  obtain ⟨la, pa⟩ := Stg.lc W h
  obtain ⟨lb, pb⟩ := Stg.lc W h'
  have both (hbig : (κ = 0 ∨ κ = 3) ∧ (κ' = 0 ∨ κ' = 3)) (hp : H.BaseCause a b) : H.Cause a b := la.same lb ne ((pa.2 hbig.1).trans (pb.2 hbig.2).symm) hp
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · obtain ⟨q, t, xq, iq, v, hq, Dq, hct, hp, hf⟩ := Stg.after W h' hg' hc (by omega)
    rw [← hs] at hq Dq
    have h1 := Stg.before W h hκ hc hg hβ hq Dq hct (by omega)
    by_cases h4 : g' % 4 = 0
    · obtain ⟨x, i, f, Df, hf1, hf2⟩ := hf h4
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hct) (h1.path hf1) hf2
    · refine both ⟨?_, ?_⟩ (h1.path hp)
      · cases h <;> first | omega | simp
      · cases h' <;> first | omega | simp
  · cases h with
    | copy D h1 hw hl hn h4 he hf =>
      by_cases h3 : κ' = 3
      · subst h3
        cases h' with
        | use D' ha' h1' hw' hl' hn' h4' he' hne' hf' =>
          obtain ⟨q, hq, hp⟩ := W.used D' ha'.1 h1' hw' hg ⟨hn'.1, by omega⟩
          exact both (by simp) ((Stg.mt W (.copy D h1 hw hl hn h4 he hf) (by decide) hc hg hβ hq (by omega)).path (hp.trans (IssueEdge.base ⟨by simp [Exec.obj, acc?, he', Op.obj], by simp [issueOf, he']⟩)))
      · obtain ⟨hb, q, hq, hp⟩ : (β = 2 ∨ β = 3) ∧ ∃ q, Waits (.sf c (g % 8)) (g / 8 + 1) q ∧ H.BasePath q b := by
          cases h' with
          | load D' h1' hw' hb' hn' h4' => obtain ⟨hph, j, hj, hn'⟩ := hn'; exact ⟨hb', W.turned D' h1' hw' hg ⟨hph, by omega⟩ rfl⟩
          | turn D' h1' hw' hb' hn' h4' => exact ⟨hb', W.turned D' h1' hw' hg ⟨hn'.1, by omega⟩ rfl⟩
          | copy | use => omega
        obtain ⟨a', h3', hbk, hcb, ⟨_, hev⟩, h5⟩ := W.copy_sf D h1 hw hl hb hn (h4 (by omega)) he hq (by omega)
        refine .inl (.cross ne h3' (.inr (.inr (.inr ⟨hbk, hcb, .inr fun t r k n h => by rw [hev] at h; cases h⟩))) (.inl (lb.prox.resolve_right fun h => ?_)) (h5.trans hp))
        have := pb.1 h; omega
    | load D h1 hw hb hn h4 =>
      obtain ⟨hph, j, hj, hn⟩ := hn
      by_cases h3 : κ' = 3
      · subst h3; exact W.turned_use D rfl h1 hw ⟨hph, by omega⟩ hg la h' ne
      · cases h' with
        | @turn u x' i' _ o' n' D' h1' hw' hb' hn' h4' ho' =>
          have hm : (⟨1, 64 * g + (6 * β - 7), 6 + 2 * (g / 4) + (β - 2), .wbar (if β = 2 then pick [894, 946, 994, 1022] (g / 4 % 4) else pick [908, 962, 1000, 1028] (g / 4 % 4))⟩ : Entry) ∈ plan u := in2 k u.1 (wp u) _ hw' (g := g) (by rw [h1']; exact hg) (by rcases hb with rfl | rfl <;> unfold step2 <;> simp [h4])
          exact (W.across D D' (Fin.ext (h1.trans h1'.symm)) (hw.trans hw'.symm) hm rfl (lt_at hph rfl (by simp only; omega)) (lt_at rfl hn'.1 (by simp only; omega)) rfl rfl).reach.cause ne (la.prox.resolve_right fun h => by have := pa.1 h; omega) (lb.prox.resolve_right fun h => by have := pb.1 h; omega)
        | copy | load | use => omega
    | turn D h1 hw hb hn h4 =>
      obtain rfl : κ' = 3 := by omega
      exact W.turned_use D rfl h1 hw ⟨hn.1, by omega⟩ hg la h' ne
    | use => omega
end Play
end Lachesis.MoeGemmSecond
