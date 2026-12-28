import Kernels.MoeGemmSecond.Next

/-! # The bytes of a stage

A stage's tokens, weights and scales are copied in by the lane that has the copies made, the scales turned, and all used by the products. `Stg` says which of these a step's access is; two of them that meet at a byte are in order.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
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
theorem Lc.cross {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} {x y f : E} (hx : Lc G c x) (hy : Lc G c y) (ne : x ≠ y) {t r j} (hf : G.ev f = .own t r j (.fence (.proxy (.sp .shared)))) (hc : G.ctaOf f = c) (h1 : G.BaseCause x f) (h2 : G.Along x f y) : G.Cause x y := by
  have fence {z : E} (hz : Lc G c z) (ha : G.proxy z = .async) : G.ProxyFence f f z :=
    .shared hf ha ((hz.cta ha).trans hc.symm) fun l hl => by rw [hc]; exact hz.home l hl
  have ad : G.address x = G.address y := by simp
  exact .inl ⟨ne, .inr ⟨f, h1, hx.prox.elim .inl fun h => .inr (.inl (fence hx h)),
    hy.prox.imp (⟨·, .inl ⟨ad, h2⟩⟩) fun h => ⟨f, f, fence hy h, .inl ⟨ad, .refl⟩, .refl, h2⟩⟩⟩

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
  | copy {t x i i0 e fp q} (D : Do k d runs P ts H t x i 0 (.issue .bulkMb) i0) (hc : t.1.val = c) (hw : wp t = 0) (hl : Lead t) (hn : x.ph = 1 ∧ x.n = 64 * g + 3 + b) (h4 : b ≤ 3 → g % 4 = 0) (he : H.ev e = .unit i0 ⟨fp, .copy q⟩) (hf : ∀ l, l ∈ fp ↔ l ∈ by_ c (offB b (g % 8)) (lenB b)) : Stg k d runs P ts H c g b 0 e
  | load {t x i e o v} (D : Do k d runs P ts H t x i 0 (.acc ⟨by_ c o 4, .read .weak .ret v⟩) e) (hc : t.1.val = c) (hw : wp t = 2) (hb : b = 2 ∨ b = 3) (hn : x.ph = 1 ∧ ∃ j < 4, x.n = 64 * g + (6 * b - 11) + j) (h4 : g % 4 = 0) : Stg k d runs P ts H c g b 1 e
  | turn {t x i e o n} (D : Do k d runs P ts H t x i 0 (.acc ⟨by_ c o 4, .write .weak n⟩) e) (hc : t.1.val = c) (hw : wp t = 2) (hb : b = 2 ∨ b = 3) (hn : x.ph = 1 ∧ x.n = 64 * g + 6 * (b - 1)) (h4 : g % 4 = 0) (ho : ∃ j < 4, o = offB b (g % 8) + 16 * ln t + 4 * j) : Stg k d runs P ts H c g b 2 e
  | use {t x i i0 e a fp v} (D : Do k d runs P ts H t x i 0 (.issue a) i0) (ha : a.tcgen05 = true ∧ a.committed = true ∧ a.asyncProxy = true) (hc : t.1.val = ld c) (hw : wp t = 1) (hl : Lead t) (hn : x.ph = 1 ∧ 64 * g + 8 < x.n ∧ x.n < 64 * g + 17) (h4 : b ≤ 3 → g % 4 = 0) (he : H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) v⟩) (hne : fp ≠ []) (hf : ∀ l ∈ fp, ∃ p, l = sm c p) : Stg k d runs P ts H c g b 3 e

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

omit W in
theorem Stg.mem (h : Stg k d runs P ts H c g β κ e) : H.IsMemOp e := by
  cases h with
  | copy _ _ _ _ _ _ he => exact .inr (by simp [Exec.Writes, acc?, he, Op.writes])
  | load D => exact .inl (by simp [Exec.Reads, acc?, D.ev, Op.reads])
  | turn D => exact .inr (by simp [Exec.Writes, acc?, D.ev, Op.writes])
  | use _ _ _ _ _ _ _ he => exact .inl (by simp [Exec.Reads, acc?, he, Op.reads])

/-- The two lanes that stand for their warps. -/
theorem copier (c : Nat) (hc : c < 148) : ∃ u : Thread k, u.1.val = c ∧ wp u = 0 ∧ Lead u := by
  have h := elected_lt (k := k) c 0
  obtain ⟨u, h1, h2⟩ := W.thread c (Elected k c 0) hc (by omega)
  have hw : wp u = 0 := by change u.2.val / 32 = 0; omega
  exact ⟨u, h1, hw, by unfold Lead; rw [hw, h1]; change u.2.val % 32 = _; omega⟩
theorem turner (c : Nat) (hc : c < 148) : ∃ u : Thread k, u.1.val = c ∧ wp u = 2 := by
  obtain ⟨u, h1, h2⟩ := W.thread c 64 hc (by omega)
  exact ⟨u, h1, by change u.2.val / 32 = 2; omega⟩

theorem turned (D : Doo t x i j y e) (hc : t.1.val = c) (hw : wp t = 2) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g < x.n) (hy : tcEv y = false) : ∃ q, Waits (.sf c (g % 8)) (g / 8 + 1) q ∧ H.BasePath q e := by
  subst hc
  obtain ⟨q, iq, xq, rd, s, v, hq, hi, h1, h2, Dq⟩ := W.waited D (w := .sf t.1 (g % 8)) (m := g / 8 + 1) (Nat.mod_lt _ (by decide)) rfl (fun h => by omega) ⟨hw, g / 8, rfl, by omega⟩ fun x' h h' => lt_at h hn.1 (by simp only [Wd.step, Wd.skew] at h'; omega)
  exact ⟨q, hq, W.path Dq D (.inl hi) rfl hy⟩

/-- Every product takes its bytes from the FULL of their own block. For bytes of the second block this includes its lane's local acquire and the relay to the first block. -/
theorem used (D : Doo t x i 0 (.issue c') i0) (ht : c'.tcgen05 = true) (hc : t.1.val = ld c) (hw : wp t = 1) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ 64 * g + 7 < x.n)
    (hz : H.IsMemOp a) (la : Lc H c a) :
    ∃ q f, Waits (.full c (g % 8)) (g / 8 + 1) q ∧ Pickup H c (fullAt (g % 8)) q f ∧ H.Along a f i0 := by
  have h2 : t.1.val % 2 = 0 := by rw [hc]; unfold ld; omega
  have hi : its k t.1 = its k c := W.its_ld (by rw [hc, ld_idem])
  have hg1 : g < 16 * its k t.1 := by rw [hi]; exact hg
  have hs : g % 8 < 8 := by omega
  obtain ⟨i1, f, hif, Df⟩ := W.fence_ D (x' := ⟨1, 64 * g + 6, 6 + 8 * g + g / 16 + 2, .fence (.thread .acquire .cluster)⟩) (in1 k _ _ _ hw h2 hg1 (by unfold step1 step1b; simp)) rfl (lt_at rfl hn.1 (by simp only; omega))
  obtain ⟨q, iq, xq, rd, sc, v, hq, hi', h1, h3, Dq⟩ := W.waited Df (w := .full (ld c) (g % 8)) (m := g / 8 + 1) hs hc (fun h => by omega) ⟨hw, g / 8, rfl, by omega, by omega⟩ fun x' h h' => lt_at h rfl (by simp only [Wd.step, Wd.skew] at h'; simp only; omega)
  have hf : Pickup H c (fullAt (g % 8)) q f := .fenced Dq.ev Df.ev (by rw [hc, ld_idem]) hi'
  have hp := W.to_work (g := g) Df rfl ⟨rfl, by simp only; omega⟩ D ht hn hw h2 hg1
  by_cases hl : ld c = c
  · rw [hl] at hq
    exact ⟨q, f, hq, hf, hp.along a⟩
  obtain ⟨u, xa, i', b, v', hu, hw', hl', hph, hn', Da, ho⟩ := W.heard_relay (j := g / 8) hq (by omega) (by unfold ld; omega)
  have huc : u.1.val = c := by unfold ld at hu hl; omega
  have h2' : u.1.val % 2 = 1 := by unfold ld at hl; omega
  have hg' : g < 16 * its k u.1 := by rw [huc]; exact hg
  obtain ⟨i2, f', hif', Df'⟩ := W.fence_ Da (x' := ⟨1, 64 * g + 6, 7, .fence (.restricted (.sharedCta false))⟩) (inR k u.1 (wp u) (ln u = Elected k u.1 (wp u)) hw' h2' hl' hg' (by unfold stepR; simp)) rfl (lt_at rfl hph (by simp only; omega))
  obtain ⟨q', iq', xq', v'', hq', hiq, -, -, Dq'⟩ := W.waited_relay Df' hs h2' hw' hl' (j := g / 8) (by omega) fun x' h h' => lt_at h rfl (by simp only; omega)
  have hd : Pickup H u.1 (fullAt (g % 8)) q' q' := .direct Dq'.ev rfl
  rw [huc] at hd hq'
  have hrel := W.pickup_turn hf Df'.ev Da.ev hif' huc ho hz la.home
  exact ⟨q', q', hq', hd, ((W.path Dq' Df' (.inl hiq)).along a).trans (hrel.trans (hp.along a))⟩

/-- Each lane contributes its own scale reads and writes at the release before that lane's arrival. -/
theorem turn_ready (h1 : t.1.val = c) (hw : wp t = 2) (hg : g < 16 * its k c)
    (hq : Waits (.full c (g % 8)) m q) (hj : g / 8 < m) (hp : Pickup H c (fullAt (g % 8)) q f)
    (hz : H.IsMemOp a) (la : Lc H c a) :
    ∃ x i e, x.ph = 1 ∧ x.n = 64 * g + 14 ∧ Doo t x i 0 (.fence (.restricted (.sharedCta false))) e ∧ H.Along a e f := by
  obtain ⟨xa, i', b, v, hph, hn, Da, ho⟩ := W.heard_turn hq hj h1 hw
  obtain ⟨i, e, hi, De⟩ := W.fence_ Da (x' := ⟨1, 64 * g + 14, 6 + 2 * (g / 4) + 2, .fence (.restricted (.sharedCta false))⟩) (in2 k _ _ _ hw (g := g) (by rw [h1]; exact hg) (by unfold step2; simp)) rfl (lt_at rfl hph (by simp only; omega))
  exact ⟨_, i, e, rfl, rfl, De, W.pickup_turn hp De.ev Da.ev hi h1 ho hz la.home⟩

/-- For every use there is a loader event past both return waits, from which the earlier access `a` can reach that use. For a product we take the SF announcement, the turning warp and the local FULL. -/
theorem Stg.after (h : Stg k d runs P ts H c g β κ e) (hg : g < 16 * its k c) (hc : c < 148) (hβ : 2 ≤ β ∧ β ≤ 6) (hz : H.IsMemOp a) (la : Lc H c a) :
    ∃ t x i y b, t.1.val = c ∧ wp t = 0 ∧ Lead t ∧ x.ph = 1 ∧ 64 * g + 4 < x.n ∧ Doo t x i 0 y b ∧ tcEv y = false ∧ H.Along a b e := by
  have sf {t : Thread k} {x : Entry} {i : Nat} {y : Ev Loc} {b : E}
      (D : Doo t x i 0 y b) (h1 : t.1.val = c) (hw : wp t = 2) (hn : x.ph = 1 ∧ 64 * g < x.n) (hy : tcEv y = false) (hbe : H.Along a b e) :
      ∃ t x i y b, t.1.val = c ∧ wp t = 0 ∧ Lead t ∧ x.ph = 1 ∧ 64 * g + 4 < x.n ∧ Doo t x i 0 y b ∧ tcEv y = false ∧ H.Along a b e := by
    obtain ⟨q, hq, hp⟩ := W.turned D h1 hw hg hn hy
    obtain ⟨u, hu, hu2, hu3⟩ := W.copier c hc
    obtain ⟨xa, i', e', y', hph, hn', D', hy', hp'⟩ := W.heard_open (j := g / 8) hq (by omega) hu hu2 hu3
    exact ⟨u, xa, i', y', e', hu, hu2, hu3, hph, by omega, D', hy', (BasePath.along (hp'.trans hp) a).trans hbe⟩
  cases h with
  | copy D h1 hw hl hn h4 he hf =>
    exact ⟨_, _, _, _, _, h1, hw, hl, hn.1, by omega, D, rfl, (IssueEdge.base ⟨by simp [Exec.obj, acc?, he, Op.obj], by simp [issueOf, he]⟩).along a⟩
  | load D h1 hw hb hn h4 =>
    obtain ⟨hph, j, hj, hn⟩ := hn
    exact sf D h1 hw ⟨hph, by omega⟩ rfl .refl
  | turn D h1 hw hb hn h4 =>
    exact sf D h1 hw ⟨hn.1, by omega⟩ rfl .refl
  | use D ha h1 hw hl hn h4 he hne hf =>
    obtain ⟨q, f, hq, hp, he'⟩ := W.used D ha.1 h1 hw hg ⟨hn.1, by omega⟩ hz la
    obtain ⟨u, hu, hu2⟩ := W.turner c hc
    obtain ⟨xa, i', e', hph, hn', D', hp'⟩ := W.turn_ready hu hu2 hg hq (by omega) hp hz la
    exact sf D' hu hu2 ⟨hph, by omega⟩ rfl ((hp'.trans he').trans ((IssueEdge.base ⟨by simp [Exec.obj, acc?, he, Op.obj], by simp [issueOf, he]⟩).along a))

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
theorem copy_sf {fp : Fp} {q' : E} (D : Doo t x i 0 (.issue .bulkMb) i0) (hc : t.1.val = c) (hw : wp t = 0) (hl : Lead t) (hb : β = 2 ∨ β = 3) (hn : x.ph = 1 ∧ x.n = 64 * g + 3 + β) (h4 : g % 4 = 0) (he : H.ev e = .unit i0 ⟨fp, .copy q'⟩)
    (hq : Waits (.sf c (g % 8)) m q) (hj : g / 8 < m) : ∃ a, H.BaseCause e a ∧ H.IsBulk e ∧ H.CompletedBy e a ∧ (∃ b, H.ev a = .unit i0 b) ∧ H.BasePath a q := by
  obtain ⟨xa, i', i1, a, v, n, h1, h2, D', ha, hp⟩ := W.heard_scale hq hj hc hw hl (by omega) (b := β - 2) (by omega)
  obtain rfl := W.issue_eq D D' (by omega) (by omega)
  obtain ⟨a1, a2, a3⟩ := W.copied he ha rfl D.ev
  exact ⟨a, a1, a2, a3, ⟨_, ha⟩, hp⟩

/-- The local FULL reports the tile copies and each lane of the turning warp. -/
theorem Stg.mt (h : Stg k d runs P ts H c g β κ e) (hκ : κ < 3) (hc : c < 148) (hg : g < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) (hq : Waits (.full c (g % 8)) m q) (hj : g / 8 < m) (hp : Pickup H c (fullAt (g % 8)) q f) : H.BaseCause e f := by
  have hz := h.mem
  have le := (Stg.lc W h).1
  cases h with
  | @copy t x i i0 _ _ _ D h1 hw hl hn h4 he hf =>
    by_cases hb : β ≤ 3
    · obtain ⟨u, h1', h2⟩ := W.turner c hc
      obtain ⟨xa, i', a, hph, hn', Da, hp'⟩ := W.turn_ready h1' h2 hg hq hj hp hz le
      obtain ⟨q', hq', hp''⟩ := W.turned Da h1' h2 (g := g) hg ⟨hph, by omega⟩ rfl
      obtain ⟨a', h3, -, -, -, h4'⟩ := W.copy_sf D h1 hw hl (by omega) hn (h4 hb) he hq' (by omega)
      exact (h3.path (h4'.trans hp'')).trans hp'
    · obtain ⟨xa, i', i1, a, v, n, h1', h2, D', ha, ho⟩ := W.heard_tile hq hj h1 hw hl (b := β - 5) (by omega)
      obtain rfl := W.issue_eq D D' (by omega) (by omega)
      exact (W.copied he ha rfl D.ev).1.trans (W.pickup_unit hp ha rfl (W.cta_unit ha D.ev rfl) ho hc)
  | @load t x i _ o v D h1 hw hb hn h4 =>
    obtain ⟨xa, i', a, hph, hn', Da, hp'⟩ := W.turn_ready h1 hw hg hq hj hp hz le
    obtain ⟨hph', j, hj, hn⟩ := hn
    exact (W.path D Da (.inl ((W.idx D Da).2 (lt_at hph' hph (by omega))))).reach.trans hp'
  | @turn t x i _ o v D h1 hw hb hn h4 =>
    obtain ⟨xa, i', a, hph, hn', Da, hp'⟩ := W.turn_ready h1 hw hg hq hj hp hz le
    exact (W.path D Da (.inl ((W.idx D Da).2 (lt_at hn.1 hph (by omega))))).reach.trans hp'
  | use => omega

/-- The loader waits twice. The previous FULL covers the copies and scale work. The EMPTY signal covers just the work that its commit tracks. -/
theorem Stg.before (h : Stg k d runs P ts H c g β κ e) (hc : c < 148) (hg : g < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6)
    (D' : Doo u x' i' 0 y' b) (h1 : u.1.val = c) (hw : wp u = 0) (hl : Lead u) (hn : x'.ph = 1 ∧ 64 * g' + 3 < x'.n) (hy : tcEv y' = false)
    (hg' : g' < 16 * its k c) (hs : g % 8 = g' % 8) (hlt : g < g') : H.BaseCause e b := by
  subst h1
  have hj : g / 8 < g' / 8 := by omega
  obtain ⟨i, f, hi, Df⟩ := W.fence_ D' (x' := ⟨1, 64 * g' + 3, 6, .fence (.thread .acquire .cluster)⟩) (in0 k u.1 (wp u) (ln u = Elected k u.1 (wp u)) hw hl hg' (by unfold step0; simp)) rfl (lt_at rfl hn.1 hn.2)
  by_cases h3 : κ < 3
  · obtain ⟨q, iq, xq, v, hq, hiq, -, -, Dq⟩ := W.rewaited Df (s := g % 8) (m := g' / 8) (by omega) hw hl (by omega) fun x h h' => lt_at h rfl (by simp only; omega)
    exact (Stg.mt W h h3 hc hg hβ hq hj (.fenced Dq.ev Df.ev rfl hiq)).path (W.path Df D' (.inl hi) rfl hy)
  obtain ⟨q, iq, xq, rd, sc, v, hq, hiq, -, -, Dq⟩ := W.waited Df (w := .empty u.1 (g % 8)) (m := g' / 8) (Nat.mod_lt _ (by decide)) rfl (fun _ => hl) ⟨hw, by omega⟩ fun x h h' => lt_at h rfl (by simp only [Wd.step, Wd.skew] at h'; simp only; omega)
  obtain ⟨u', xa, ia, i1, a, v', hu, hw', hl', hph, hn', hlt', Da, ha, -, ho⟩ := W.heard_empty hq hj
  have hp : Pickup H u.1 (emptyAt (g % 8)) q f := .fenced Dq.ev Df.ev rfl hiq
  have hpath := W.pickup_unit (e := e) hp ha rfl (W.cta_unit ha Da.ev rfl) ho hc
  cases h with
  | @use t x i0' i0 _ a' fp v D ha' h1' hw1 hl1 hn1 h4 he hne hf =>
    obtain rfl : u' = t := W.lead_ext hl' hl1 (by omega) (by omega)
    have hpo : H.po i0 i1 := W.po D.ev Da.ev (.inl ((W.idx D Da).2 (lt_at hn1.1 hph (by omega))))
    have hcb : H.CompletedBy e a := Issued.reported ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩
      (by simp [Exec.obj, acc?, he, Op.obj]) ha'.2.1 hpo (by simp [asyncOp, Da.ev]) (by simp [issueOf, ha])
    exact (hcb.reach.trans hpath).path (W.path Df D' (.inl hi) rfl hy)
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
theorem turned_use (D : Doo t x i 0 y a) (hy : tcEv y = false) (h1 : t.1.val = c) (hw : wp t = 2) (hn : x.ph = 1 ∧ x.n < 64 * g + 13) (hg : g < 16 * its k c) (hz : H.IsMemOp a) (la : Lc H c a) (h' : Stg k d runs P ts H c g β 3 b) (ne : a ≠ b) : H.Cause a b := by
  obtain ⟨lb, -⟩ := Stg.lc W h'
  cases h' with
  | use D' ha' h1' hw' hl' hn' h4' he' hne' hf' =>
    obtain ⟨q, f', hq, hp, hu⟩ := W.used D' ha'.1 h1' hw' hg ⟨hn'.1, by omega⟩ hz la
    obtain ⟨xa, i', a', hph, hn2, Da, hp'⟩ := W.turn_ready h1 hw hg hq (by omega) hp hz la
    obtain ⟨jf, xf, f, hj, h3, h4, Df⟩ := W.fence_turn Da hw (g := g) (by rw [h1]; exact hg) ⟨hph, by omega⟩
    refine la.cross lb ne Df.ev ((W.cta_own Df.ev).trans h1) (BasePath.reach (W.path D Df (.inl ((W.idx D Df).2 (lt_at hn.1 h3 (by omega)))) hy rfl)) ?_
    exact ((((W.path Df Da (.inl hj)).along a).trans hp').trans hu).trans ((IssueEdge.base ⟨by simp [Exec.obj, acc?, he', Op.obj], by simp [issueOf, he']⟩).along a)

/-- **The earlier of two uses of a stage's bytes is caused before the later.** -/
theorem Stg.lt (h : Stg k d runs P ts H c g β κ a) (h' : Stg k d runs P ts H c g' β κ' b) (hs : g % 8 = g' % 8) (hκ : κ < 4) (hκ' : κ' < 4) (hc : c < 148) (hg : g < 16 * its k c) (hg' : g' < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) (ne : a ≠ b) (hlt : g < g' ∨ g = g' ∧ κ < κ') : H.Cause a b := by
  obtain ⟨la, pa⟩ := Stg.lc W h
  obtain ⟨lb, pb⟩ := Stg.lc W h'
  have both (hbig : (κ = 0 ∨ κ = 3) ∧ (κ' = 0 ∨ κ' = 3)) (hp : H.BaseCause a b) : H.Cause a b := la.same lb ne ((pa.2 hbig.1).trans (pb.2 hbig.2).symm) hp
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · obtain ⟨t, x, i, y, e, hct, hw, hl, hph, hn, D, hy, hp⟩ := Stg.after W h' hg' hc (by omega) h.mem la
    by_cases h4 : g' % 4 = 0
    · obtain ⟨jf, xf, f, hj, h3, h5, Df⟩ := W.fence_copy D hw hl (g := g') (by rw [hct]; exact hg') h4 ⟨hph, hn⟩
      have h1 := Stg.before W h hc hg hβ Df hct hw hl ⟨h3, by omega⟩ rfl hg' hs hlt
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hct) h1 (((W.path Df D (.inl hj) rfl hy).along a).trans hp)
    · have h1 := Stg.before W h hc hg hβ D hct hw hl ⟨hph, by omega⟩ hy hg' hs hlt
      refine both ⟨?_, ?_⟩ (h1.trans hp)
      · cases h <;> omega
      · cases h' <;> omega
  · have hz := h.mem
    cases h with
    | copy D h1 hw hl hn h4 he hf =>
      by_cases h3 : κ' = 3
      · subst h3
        cases h' with
        | use D' ha' h1' hw' hl' hn' h4' he' hne' hf' =>
          obtain ⟨q, f, hq, hp, hu⟩ := W.used D' ha'.1 h1' hw' hg ⟨hn'.1, by omega⟩ hz la
          exact both (by simp) ((Stg.mt W (.copy D h1 hw hl hn h4 he hf) (by decide) hc hg hβ hq (by omega) hp).trans hu |>.path (IssueEdge.base ⟨by simp [Exec.obj, acc?, he', Op.obj], by simp [issueOf, he']⟩))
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
      · subst h3; exact W.turned_use D rfl h1 hw ⟨hph, by omega⟩ hg hz la h' ne
      · cases h' with
        | @turn u x' i' _ o' n' D' h1' hw' hb' hn' h4' ho' =>
          have hm : (⟨1, 64 * g + (6 * β - 7), 6 + 2 * (g / 4) + (β - 2), .wbar (if β = 2 then 1008 else 1025)⟩ : Entry) ∈ plan u := in2 k u.1 (wp u) _ hw' (g := g) (by rw [h1']; exact hg) (by rcases hb with rfl | rfl <;> unfold step2 <;> simp [h4])
          exact (W.across D D' (Fin.ext (h1.trans h1'.symm)) (hw.trans hw'.symm) hm rfl (lt_at hph rfl (by simp only; omega)) (lt_at rfl hn'.1 (by simp only; omega)) rfl rfl).reach.cause ne (la.prox.resolve_right fun h => by have := pa.1 h; omega) (lb.prox.resolve_right fun h => by have := pb.1 h; omega)
        | copy | load | use => omega
    | turn D h1 hw hb hn h4 =>
      obtain rfl : κ' = 3 := by omega
      exact W.turned_use D rfl h1 hw ⟨hn.1, by omega⟩ hg hz la h' ne
    | use => omega
end Play
end Lachesis.MoeGemmSecond
