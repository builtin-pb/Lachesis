import Kernels.SparseScores.Paths

/-! # The bytes of a stage

A stage's queries, weights and keys, and the scales of either, are copied in by one lane; the scales are turned by warp 14; and all are used, by the products, by the copies of scales into Tensor Memory, or, the weights, by the warps that score. `Stg` says which of these a task's or a split's access is; two of them that meet at a byte are in order.
-/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

/-- The asynchronous operation that an action issues. -/
def Act.op : Act → Option AsyncOp
  | .load .. => some .bulkMb | .cp .. => some (.tcCp true) | .mma _ _ g _ => some (.mma (128 * g) (128, 128)) | .commit _ => some .commit | .tcld .. => some .tcLd | _ => none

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

/-- Where a kind of bytes lies in stage `s`: 0 the queries, 1 their scales, 2 the weights, 3 the keys, 4 their scales, the last two in three tiles. -/
def offK (β a s : Nat) : Nat := if β = 0 then qAt s else if β = 1 then sfqAt s else if β = 2 then wtAt s else if β = 3 then kvAt s + 16384 * a else sfkAt s + 512 * a
def lenK (β : Nat) : Nat := if β = 0 ∨ β = 3 then 16384 else if β = 2 then 256 else 512
/-- Which byte is of which kind, tile and stage. -/
def Rg (β a s p : Nat) : Prop := s < 3 ∧ β < 5 ∧ a < (if β < 3 then 1 else 3) ∧ offK β a s ≤ p ∧ p < offK β a s + lenK β
theorem five {β : Nat} (h : β < 5) : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 := by omega
theorem Rg.inj {β a s β' a' s' p : Nat} (h : Rg β a s p) (h' : Rg β' a' s' p) : β = β' ∧ a = a' ∧ s = s' := by
  obtain ⟨h1, h2, h0, h3, h4⟩ := h; obtain ⟨h1', h2', h0', h3', h4'⟩ := h'
  rcases five h2 with rfl | rfl | rfl | rfl | rfl <;> rcases five h2' with rfl | rfl | rfl | rfl | rfl <;> simp [offK, lenK, qAt, sfqAt, wtAt, kvAt, sfkAt] at h0 h0' h3 h4 h3' h4' <;> omega

/-- The place `B` where round `g` of a kind begins: task `g`'s head, or split `g`. -/
def RdB (k : KLaunch) (c β g B : Nat) : Prop := (β < 3 ∧ g < its k c ∧ B = 128 * hd k c g) ∨ (3 ≤ β ∧ ∃ i < its k c, Of k c i g ∧ B = 128 * sj i g)
theorem RdB.inj {k : KLaunch} {c β g B B' : Nat} (h : RdB k c β g B) (h' : RdB k c β g B') : B = B' := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, i, h2, ho, h3⟩ <;> rcases h' with ⟨h1', h2', h3'⟩ | ⟨h1', i', h2', ho', h3'⟩ <;> try omega
  rw [h3, h3', ho.unique ho']
/-- The place of a copy among its round's entries. -/
def fslot (β a : Nat) : Nat := if β = 0 then 6 else if β = 1 then 4 else if β = 2 then 7 else 4 + a

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Waits" => Plan.wait (bars k d runs P ts H)

/-- Event `e` is, in round `g`, a use of tile `a` of block `c`'s bytes of kind `β`: 0 the copy that fills them (with zeros beyond the keys' end), 1 a read and 2 a write of the warp that turns scales, 3 a read of Tensor Memory's operations, 4 a load of a warp that scores. -/
inductive Stg (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c g β a : Nat) : Nat → E → Prop
  | fill {t x i i0 e fp op B} (D : Do k d runs P ts H t x i 0 (.issue .bulkMb) i0) (hc : t.1.val = c) (hw : wp t = if β = 3 then 13 else 12) (hl : Lead t) (hB : RdB k c β g B) (hn : x.ph = 1 ∧ x.n = B + fslot β a) (he : H.ev e = .unit i0 ⟨fp, op⟩)
      (ho : (∃ q, op = .copy q) ∨ op = .write .weak 0) (hf : ∀ l ∈ fp, l ∈ by_ c (offK β a (g % 3)) (lenK β)) (hne : fp ≠ []) : Stg k d runs P ts H c g β a 0 e
  | load {t x i e o v B b} (D : Do k d runs P ts H t x i 0 (.acc ⟨by_ c o 4, .read .weak .ret v⟩) e) (hc : t.1.val = c) (hw : wp t = 14) (hβ : β = 1 ∨ β = 4) (hB : RdB k c β g B) (hn : x.ph = 1 ∧ b < 4 ∧ x.n = B + 6 * a + 1 + b) : Stg k d runs P ts H c g β a 1 e
  | turn {t x i e o n B} (D : Do k d runs P ts H t x i 0 (.acc ⟨by_ c o 4, .write .weak n⟩) e) (hc : t.1.val = c) (hw : wp t = 14) (hβ : β = 1 ∨ β = 4) (hB : RdB k c β g B) (hn : x.ph = 1 ∧ x.n = B + 6 * a + 6) (ho : ∃ j < 4, o = offK β a (g % 3) + 16 * ln t + 4 * j) : Stg k d runs P ts H c g β a 2 e
  | use {t x i i0 e a' fp v B} (D : Do k d runs P ts H t x i 0 (.issue a') i0) (ha : a'.tcgen05 = true ∧ a'.committed = true ∧ a'.asyncProxy = true) (hc : t.1.val = c) (hw : wp t = 15) (hl : Lead t) (hβ : β ≠ 2) (hB : RdB k c β g B) (hph : x.ph = 1)
      (hn : (β < 3 ∧ B + 1 < x.n ∧ ∃ j g0, g0 < 3 ∧ Of k c g j ∧ x.n < 128 * sj g j + 10 * g0 + 10) ∨ (3 ≤ β ∧ B + 2 < x.n ∧ x.n < B + 31)) (he : H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) v⟩) (hne : fp ≠ []) (hf : ∀ l ∈ fp, ∃ p, l = sm c p) : Stg k d runs P ts H c g β a 3 e
  | weigh {t x i e o v b} (D : Do k d runs P ts H t x i 0 (.acc ⟨by_ c o 4, .read .weak .ret v⟩) e) (hc : t.1.val = c) (hw : wp t < 12) (hβ : β = 2) (hg : g < its k c) (hn : x.ph = 1 ∧ b < 64 ∧ x.n = 128 * hd k c g + 1 + b) : Stg k d runs P ts H c g β a 4 e

variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g g' κ κ' B : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {w w' : Wd} {y y' : Ev Loc} {s β α : Nat}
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

theorem Stg.lc (h : Stg k d runs P ts H c g β α κ e) : Lc H c e ∧ (H.proxy e = .async ↔ κ = 0 ∨ κ = 3) := by
  cases h with
  | fill D hc hw hl hB hn he ho hf hne =>
    obtain ⟨h1, h2⟩ := W.lc_unit (a := .bulkMb) D.ev rfl he hne (fun l hl => by obtain ⟨p, h, -⟩ := mem_by.1 (hf l hl); exact ⟨p, h⟩) (by rcases ho with ⟨q, rfl⟩ | rfl <;> exact ⟨rfl, by simp [Op.operand?]⟩)
    exact ⟨h1, by simp [h2]⟩
  | load D => exact ⟨W.lc_own D rfl (by decide) (by simp), by rw [proxy_own D.ev]; simp⟩
  | turn D => exact ⟨W.lc_own D rfl (by decide) (by simp), by rw [proxy_own D.ev]; simp⟩
  | weigh D => exact ⟨W.lc_own D rfl (by decide) (by simp), by rw [proxy_own D.ev]; simp⟩
  | use D ha hc hw hl hβ hB hph hn he hne hf =>
    obtain ⟨h1, h2⟩ := W.lc_unit D.ev ha.2.2 he hne hf ⟨rfl, by simp [Op.operand?]⟩
    exact ⟨h1, by simp [h2]⟩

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

/-- What the issue of an operation comes before, among its unit's accesses. -/
theorem from_issue {b' : Access Loc E .unit} (he : H.ev e = .unit i0 b') (ho : b'.op.obj = false) : H.BasePath i0 e := IssueEdge.base ⟨by simp [Exec.obj, acc?, he, ho], by simp [issueOf, he]⟩

/-- A copy is over at its own signal. -/
theorem copied {fp : Fp} {op : Op E .unit} {o' : Nat} {up : Upd} {v : Val} (he : H.ev e = .unit i0 ⟨fp, op⟩) (hop : op.obj = false) (ha : H.ev a = .unit i0 (.signal (mb c o') up v)) (hu : up.obj) (hi : H.ev i0 = .own t (t, i) j (.issue .bulkMb)) :
    H.BaseCause e a ∧ H.IsBulk e ∧ H.CompletedBy e a := by
  have h : H.CompletedBy e a := ⟨by simp [Exec.obj, acc?, he, hop], .inl ⟨⟨i0, by simp [issueOf, he], by simp [issueOf, ha]⟩, by simp [Exec.obj, acc?, ha, Access.signal, Op.obj, hu]⟩⟩
  exact ⟨h.reach, ⟨i0, by simp [issueOf, he], by simp [asyncOp, hi, AsyncOp.bulk]⟩, h⟩

/-- Work of Tensor Memory is over at the signal of a commit behind it. -/
theorem committed {b1 : Access Loc E .unit} {c' : AsyncOp} {o' : Nat} {v : Val} (D : Doo t x i 0 (.issue c') i0) (hcm : c'.committed = true) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (D' : Doo t x' i' 0 (.issue .commit) i1) (ha : H.ev a = .unit i1 (.signal (mb c o') (.mb 1 0) v))
    (hlt : x.at_ k t.1 < x'.at_ k t.1) : H.CompletedBy e a := by
  refine ⟨by simp [Exec.obj, acc?, he, ho], .inr ⟨i0, c', ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩, ?_⟩⟩
  simp only [TrackedByArm, ha]
  exact ⟨W.po D.ev D'.ev (.inl ((W.idx D D').2 hlt)), .inl ⟨by simp [asyncOp, D'.ev], hcm⟩⟩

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


/-- A fence of a lane before its warp's barrier comes before what another lane does past it. -/
theorem across_fence (D' : Doo u x' i' j' y' e') (hc : t.1 = u.1) (hw : wp t = wp u) {xf x0 : Entry} {fk : Fence} {l : Nat} (hf : xf ∈ plan t) (h0 : x0 ∈ plan u) (haf : xf.act = .fence fk) (ha : x0.act = .wbar l) (h1 : xf.at_ k t.1 < x0.at_ k t.1) (h2 : x0.at_ k u.1 < x'.at_ k u.1) (hy' : tcEv y' = false) (hfk : tcEv (.fence fk) = false := by rfl) :
    ∃ jf f, True ∧ Doo t xf jf 0 (.fence fk) f ∧ H.BasePath f e' := by
  obtain ⟨⟨r', hs'⟩, hev'⟩ := id D'
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs' h0 h2
  have hd := hsb.is
  unfold Is at hd; rw [ha] at hd
  obtain ⟨v, hv⟩ : ∃ v, (rb.own[1]?).bind (·[0]?) = some (.acc ⟨[.meet u.1 (wp u) full x0.m], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩) := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := W.there hsb hev' (.inl hlt) hv
  obtain ⟨a, ia, ka, s', v', hea, hca, -, -, -⟩ := W.met_all (u := t) hsb hb (by rw [ha]; rfl) hc hw
  obtain ⟨i2, r2, h3, hs2⟩ := W.came_past hca hf h1
  have hd2 := hs2.is
  unfold Is at hd2; rw [haf] at hd2
  obtain ⟨f, hf'⟩ := W.there hs2 hea (.inl h3) (k1 := 0) (j1 := 0) (y1 := .fence fk) (by cases hd2; rfl)
  exact ⟨i2, f, trivial, ⟨⟨_, hs2⟩, hf'⟩, W.across ⟨⟨_, hs2⟩, hf'⟩ D' hc hw h0 ha h1 h2 hfk hy'⟩

/-! ## What a round's waits come before -/

omit W in
theorem lt3 (g : Nat) : g % 3 < 3 := Nat.mod_lt _ (by decide)
omit W in
theorem eq3 (g : Nat) : 3 * (g / 3) + g % 3 = g := Nat.div_add_mod g 3

/-- The scales' warp, past its wait in a task's head or in a split. -/
theorem turned_q (D : Doo t x i j y e) (hc : t.1.val = c) (hw : wp t = 14) (hg : g < its k c) (hn : x.ph = 1 ∧ 128 * hd k c g < x.n) (hy : tcEv y = false) : ∃ q, Waits (.qScale c (g % 3)) (g / 3 + 1) q ∧ H.BasePath q e := by
  obtain ⟨q, iq, xq, v, hq, hi, -, -, Dq, -⟩ := W.waited D (w := .qScale c (g % 3)) (m := g / 3 + 1) (y0 := ⟨1, 128 * hd k c g, 0, .ptr⟩) (lt3 g) (fun _ h => (h hw).elim) ⟨rfl, hc, hw, g / 3, rfl, by rw [eq3]; exact ⟨hg, rfl⟩⟩ (fun _ => hn.2) (by omega)
  exact ⟨q, hq, W.path Dq D (.inl hi) rfl hy⟩
theorem turned_k (D : Doo t x i j y e) (hc : t.1.val = c) (hw : wp t = 14) (hi : i' < its k c) (ho : Of k c i' g) (hn : x.ph = 1 ∧ 128 * sj i' g < x.n) (hy : tcEv y = false) : ∃ q, Waits (.kScale c (g % 3)) (g / 3 + 1) q ∧ H.BasePath q e := by
  obtain ⟨q, iq, xq, v, hq, hi, -, -, Dq, -⟩ := W.waited D (w := .kScale c (g % 3)) (m := g / 3 + 1) (y0 := ⟨1, 128 * sj i' g, 0, .ptr⟩) (lt3 g) (fun _ h => (h hw).elim) ⟨rfl, hc, hw, g / 3, rfl, i', hi, by rw [eq3]; exact ⟨ho, rfl⟩⟩ (fun _ => hn.2) (by omega)
  exact ⟨q, hq, W.path Dq D (.inl hi) rfl hy⟩
/-- A warp that scores, past its wait in a task's head. -/
theorem read_q (D : Doo t x i j y e) (hc : t.1.val = c) (hw : wp t < 12) (hg : g < its k c) (hn : x.ph = 1 ∧ 128 * hd k c g < x.n) (hy : tcEv y = false) : ∃ q, Waits (.qFull c (g % 3)) (g / 3 + 1) q ∧ H.BasePath q e := by
  obtain ⟨q, iq, xq, v, hq, hi, -, -, Dq, -⟩ := W.waited D (w := .qFull c (g % 3)) (m := g / 3 + 1) (y0 := ⟨1, 128 * hd k c g, 0, .ptr⟩) (lt3 g) (fun h => by omega) ⟨rfl, hc, .inl hw, g / 3, rfl, by rw [eq3]; exact ⟨hg, rfl⟩⟩ (fun _ => hn.2) (by omega)
  exact ⟨q, hq, W.path Dq D (.inl hi) rfl hy⟩
/-- The products' lane, past the fence behind its wait. -/
theorem used_q (D : Doo t x i 0 (.issue c') i0) (ht : c'.tcgen05 = true) (hc : t.1.val = c) (hw : wp t = 15) (hl : Lead t) (hg : g < its k c) (hn : x.ph = 1 ∧ 128 * hd k c g + 1 < x.n) : ∃ q, Waits (.qFull c (g % 3)) (g / 3 + 1) q ∧ H.BasePath q i0 := by
  subst hc
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (x' := ⟨1, 128 * hd k t.1 g + 1, 5, .fence .tcAfter⟩) (in15h hw hl hg (by unfold head15; simp)) rfl (lt_at rfl hn.1 (by dsimp only; omega))
  obtain ⟨q, iq, xq, v, hq, hi, -, -, Dq, -⟩ := W.waited Df (w := .qFull t.1 (g % 3)) (m := g / 3 + 1) (y0 := ⟨1, 128 * hd k t.1 g, 0, .ptr⟩) (lt3 g) (fun _ _ => hl) ⟨rfl, rfl, .inr hw, g / 3, rfl, by rw [eq3]; exact ⟨hg, rfl⟩⟩ (fun _ => by dsimp only; omega) (by dsimp only; omega)
  exact ⟨q, hq, W.to_tc Dq Df D hi hj ht⟩
theorem used_k (D : Doo t x i 0 (.issue c') i0) (ht : c'.tcgen05 = true) (hc : t.1.val = c) (hw : wp t = 15) (hl : Lead t) (hi : i' < its k c) (ho : Of k c i' g) (hn : x.ph = 1 ∧ 128 * sj i' g + 2 < x.n) : ∃ q, Waits (.kFull c (g % 3)) (g / 3 + 1) q ∧ H.BasePath q i0 := by
  subst hc
  obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (fence15 hw hl hi ho (g := 0) (by decide)) rfl (lt_at rfl hn.1 (by dsimp only; omega))
  obtain ⟨q, iq, xq, v, hq, hi, -, -, Dq, -⟩ := W.waited Df (w := .kFull t.1 (g % 3)) (m := g / 3 + 1) (y0 := ⟨1, 128 * sj i' g, 0, .ptr⟩) (lt3 g) (fun _ _ => hl) ⟨rfl, rfl, .inl ⟨hw, g / 3, rfl, i', hi, by rw [eq3]; exact ⟨ho, rfl⟩⟩⟩ (fun _ => by dsimp only; omega) (by dsimp only; omega)
  exact ⟨q, hq, W.to_tc Dq Df D hi hj ht⟩

/-! ### The filling lane's waits -/

/-- Before `e` stands the filling lane's wait of round `g`: for the queries' stage to be let go, -/
def FilledQ (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c g : Nat) (e : E) : Prop :=
  ∃ q, Plan.wait (bars k d runs P ts H) (.qFree c (g % 3)) (g / 3) q ∧ H.BasePath q e
/-- for the keys' to be let go and to be full before; and, where it is warp 12, the fence behind both. -/
def FilledK (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c g : Nat) (w : Nat) (e : E) : Prop :=
  ∃ q1 q2, Plan.wait (bars k d runs P ts H) (.kFree c (g % 3)) (g / 3) q1 ∧ Plan.wait (bars k d runs P ts H) (.kFull c (g % 3)) (g / 3) q2 ∧ H.BasePath q1 e ∧ H.BasePath q2 e ∧
    (w = 12 → ∃ t x i f, Do k d runs P ts H t x i 0 (.fence (.proxy (.sp .shared))) f ∧ t.1.val = c ∧ H.BasePath q1 f ∧ H.BasePath q2 f ∧ H.BasePath f e)
omit W in
theorem FilledQ.go (h : FilledQ k d runs P ts H c g a) (hp : H.BasePath a b) : FilledQ k d runs P ts H c g b := let ⟨q, h1, h2⟩ := h; ⟨q, h1, h2.trans hp⟩
omit W in
theorem FilledK.go {w : Nat} (h : FilledK k d runs P ts H c g w a) (hp : H.BasePath a b) : FilledK k d runs P ts H c g w b := by
  obtain ⟨q1, q2, h1, h2, h3, h4, h5⟩ := h
  exact ⟨q1, q2, h1, h2, h3.trans hp, h4.trans hp, fun h => by obtain ⟨t, x, i, f, a1, a2, a3, a4, a5⟩ := h5 h; exact ⟨t, x, i, f, a1, a2, a3, a4, a5.trans hp⟩⟩

theorem filledQ_12 (D : Doo t x i j y e) (hc : t.1.val = c) (hw : wp t = 12) (hl : Lead t) (hg : g < its k c) (hn : x.ph = 1 ∧ 128 * hd k c g + 1 < x.n) (hy : tcEv y = false) : FilledQ k d runs P ts H c g e := by
  obtain ⟨q, iq, xq, v, hq, hi, -, -, Dq, -⟩ := W.waited D (w := .qFree c (g % 3)) (m := g / 3) (y0 := ⟨1, 128 * hd k c g + 1, 0, .ptr⟩) (lt3 g) (fun _ _ => hl) ⟨rfl, hc, hw, by rw [eq3]; exact ⟨hg, rfl⟩⟩ (fun _ => hn.2) (by omega)
  exact ⟨q, hq, W.path Dq D (.inl hi) rfl hy⟩
theorem filledK_ {w : Nat} (hw' : w = 12 ∨ w = 13) (D : Doo t x i j y e) (hc : t.1.val = c) (hw : wp t = w) (hl : Lead t) (hi : i' < its k c) (ho : Of k c i' g) (hn : x.ph = 1 ∧ 128 * sj i' g + 3 < x.n) (hy : tcEv y = false) : FilledK k d runs P ts H c g w e := by
  have w1 {x : Entry} {i j : Nat} {y : Ev Loc} {e : E} (D : Doo t x i j y e) (hn : x.ph = 1 ∧ 128 * sj i' g + 2 < x.n) (hy : tcEv y = false) :
      ∃ q1 q2, Waits (.kFree c (g % 3)) (g / 3) q1 ∧ Waits (.kFull c (g % 3)) (g / 3) q2 ∧ H.BasePath q1 e ∧ H.BasePath q2 e := by
    obtain ⟨q, iq, xq, v, hq, hi1, -, -, Dq, -⟩ := W.waited D (w := .kFree c (g % 3)) (m := g / 3) (y0 := ⟨1, 128 * sj i' g + 1, 0, .ptr⟩) (lt3 g) (fun _ _ => hl) ⟨rfl, hc, by omega, i', hi, by rw [eq3]; exact ⟨ho, rfl⟩⟩ (fun _ => by dsimp only; omega) (by omega)
    obtain ⟨q', iq', xq', v', hq', hi2, -, -, Dq', -⟩ := W.waited D (w := .kFull c (g % 3)) (m := g / 3) (y0 := ⟨1, 128 * sj i' g + 2, 0, .ptr⟩) (lt3 g) (fun _ _ => hl) ⟨rfl, hc, .inr ⟨by omega, i', hi, by rw [eq3]; exact ⟨ho, rfl⟩⟩⟩ (fun _ => by dsimp only; omega) (by omega)
    exact ⟨q, q', hq, hq', W.path Dq D (.inl hi1) rfl hy, W.path Dq' D (.inl hi2) rfl hy⟩
  by_cases h12 : w = 12
  · subst h12
    have hld : ln t = Elected k t.1 (wp t) := hl
    obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (x' := ⟨1, 128 * sj i' g + 3, 4 + 3 * (i' + 1) + 2 * g + 1, .fence (.proxy (.sp .shared))⟩) (in12s hw (by rw [hc]; exact hi) (by rw [hc]; exact ho) (by unfold split12 Pf.only; simp [hld])) rfl (lt_at rfl hn.1 hn.2)
    obtain ⟨q1, q2, h1, h2, h3, h4⟩ := w1 Df ⟨rfl, by dsimp only; omega⟩ rfl
    have hp := W.path Df D (.inl hj) rfl hy
    exact ⟨q1, q2, h1, h2, h3.trans hp, h4.trans hp, fun _ => ⟨t, _, jf, f, Df, hc, h3, h4, hp⟩⟩
  · obtain ⟨q1, q2, h1, h2, h3, h4⟩ := w1 D ⟨hn.1, by omega⟩ hy
    exact ⟨q1, q2, h1, h2, h3, h4, fun h => (h12 h).elim⟩

theorem filledQ_scale (hq : Waits (.qScale c (g % 3)) m q) (hj : g / 3 < m) : FilledQ k d runs P ts H c g q := by
  obtain ⟨u, xa, i, a, y, h1, h2, h3, h4, h5, h6, D, hy, hp⟩ := W.heard_s12 hq hj
  rw [eq3] at h5 h6
  exact (W.filledQ_12 D h1 h2 h3 h6 ⟨h4, by omega⟩ hy).go hp
theorem filledQ_full (hq : Waits (.qFull c (g % 3)) m q) (hj : g / 3 < m) : FilledQ k d runs P ts H c g q := by
  obtain ⟨u, xa, i, a, y, h1, h2, h3, h4, h5, D, hy, hp⟩ := W.heard_q14 hq hj
  rw [eq3] at h4 h5
  obtain ⟨q', hq', hp'⟩ := W.turned_q D h1 h2 h5 ⟨h3, by omega⟩ hy
  exact ((W.filledQ_scale hq' (by omega)).go hp').go hp
theorem filledK_scale (hq : Waits (.kScale c (g % 3)) m q) (hj : g / 3 < m) : FilledK k d runs P ts H c g 12 q := by
  obtain ⟨u, xa, i, i', a, y, h1, h2, h3, h4, h5, h6, h7, D, hy, hp⟩ := W.heard_ks12 hq hj
  rw [eq3] at h6 h7
  exact (W.filledK_ (.inl rfl) D h1 h2 h3 h5 h6 ⟨h4, by omega⟩ hy).go hp
theorem filledK_full (hq : Waits (.kFull c (g % 3)) m q) (hj : g / 3 < m) {w : Nat} (hw : w = 12 ∨ w = 13) : FilledK k d runs P ts H c g w q := by
  rcases hw with rfl | rfl
  · obtain ⟨u, xa, i, i', a, y, h1, h2, h3, h4, h5, h6, h7, D, hy, hp⟩ := W.heard_kown hq hj (b := 1) (by decide)
    rw [eq3] at h6 h7
    obtain ⟨q', hq', hp'⟩ := W.turned_k D h1 h2 h5 h6 ⟨h4, by omega⟩ hy
    exact ((W.filledK_scale hq' (by omega)).go hp').go hp
  · obtain ⟨u, xa, i, i', a, y, h1, h2, h3, h4, h5, h6, h7, D, hy, hp⟩ := W.heard_kown hq hj (b := 0) (by decide)
    rw [eq3] at h6 h7
    exact (W.filledK_ (.inr rfl) D h1 h2 h3 h5 h6 ⟨h4, by omega⟩ hy).go hp

/-- **Every use of a stage's bytes comes after its round's filling was waited for.** -/
theorem Stg.afterQ (h : Stg k d runs P ts H c g β α κ e) (hβ : β < 3) : FilledQ k d runs P ts H c g e := by
  cases h with
  | fill D hc hw hl hB hn he ho hf hne =>
    rcases hB with ⟨-, hg, rfl⟩ | ⟨h, -⟩
    · rw [ite_eq_right (by omega)] at hw
      refine (W.filledQ_12 D hc hw hl hg ⟨hn.1, ?_⟩ rfl).go (W.from_issue he (by rcases ho with ⟨q, rfl⟩ | rfl <;> rfl))
      have : 4 ≤ fslot β α := by unfold fslot; split <;> (try split) <;> (try split) <;> omega
      omega
    · omega
  | load D hc hw hb hB hn =>
    rcases hB with ⟨-, hg, rfl⟩ | ⟨h, -⟩
    · obtain ⟨q, hq, hp⟩ := W.turned_q D hc hw hg ⟨hn.1, by omega⟩ rfl
      exact (W.filledQ_scale hq (by omega)).go hp
    · omega
  | turn D hc hw hb hB hn =>
    rcases hB with ⟨-, hg, rfl⟩ | ⟨h, -⟩
    · obtain ⟨q, hq, hp⟩ := W.turned_q D hc hw hg ⟨hn.1, by omega⟩ rfl
      exact (W.filledQ_scale hq (by omega)).go hp
    · omega
  | use D ha hc hw hl hb hB hph hn he hne hf =>
    rcases hB with ⟨-, hg, rfl⟩ | ⟨h, -⟩
    · obtain ⟨q, hq, hp⟩ := W.used_q D ha.1 hc hw hl hg ⟨hph, by omega⟩
      exact ((W.filledQ_full hq (by omega)).go hp).go (W.from_issue he rfl)
    · omega
  | weigh D hc hw hb hg hn =>
    obtain ⟨q, hq, hp⟩ := W.read_q D hc hw hg ⟨hn.1, by omega⟩ rfl
    exact (W.filledQ_full hq (by omega)).go hp
theorem Stg.afterK (h : Stg k d runs P ts H c g β α κ e) (hβ : 3 ≤ β) (hβ' : β < 5) : FilledK k d runs P ts H c g (if β = 3 then 13 else 12) e := by
  have hw' : (if β = 3 then 13 else 12) = 12 ∨ (if β = 3 then 13 else 12) = 13 := by split <;> omega
  cases h with
  | fill D hc hw hl hB hn he ho hf hne =>
    rcases hB with ⟨h, -⟩ | ⟨-, i', hi, hg, rfl⟩
    · omega
    · refine (W.filledK_ hw' D hc hw hl hi hg ⟨hn.1, ?_⟩ rfl).go (W.from_issue he (by rcases ho with ⟨q, rfl⟩ | rfl <;> rfl))
      have : fslot β α = 4 + α := by unfold fslot; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  | load D hc hw hb hB hn =>
    rcases hB with ⟨h, -⟩ | ⟨-, i', hi, hg, rfl⟩
    · omega
    · obtain ⟨q, hq, hp⟩ := W.turned_k D hc hw hi hg ⟨hn.1, by omega⟩ rfl
      rw [ite_eq_right (by omega)]; exact (W.filledK_scale hq (by omega)).go hp
  | turn D hc hw hb hB hn =>
    rcases hB with ⟨h, -⟩ | ⟨-, i', hi, hg, rfl⟩
    · omega
    · obtain ⟨q, hq, hp⟩ := W.turned_k D hc hw hi hg ⟨hn.1, by omega⟩ rfl
      rw [ite_eq_right (by omega)]; exact (W.filledK_scale hq (by omega)).go hp
  | use D ha hc hw hl hb hB hph hn he hne hf =>
    rcases hB with ⟨h, -⟩ | ⟨-, i', hi, hg, rfl⟩
    · omega
    · obtain ⟨q, hq, hp⟩ := W.used_k D ha.1 hc hw hl hi hg ⟨hph, by omega⟩
      exact ((W.filledK_full hq (by omega) hw').go hp).go (W.from_issue he rfl)
  | weigh D hc hw hb hg hn => omega

/-! ## What a round's uses come before -/

/-- The copy of the queries' scales, told to the warp that turns them; -/
theorem copy_q14 {fp : Fp} {op : Op E .unit} (D : Doo t x i 0 (.issue .bulkMb) i0) (hn : x.ph = 1 ∧ x.n = 128 * hd k c g + 4) (he : H.ev e = .unit i0 ⟨fp, op⟩) (hop : op.obj = false) (hc : t.1.val = c) (hw : wp t = 12) (hl : Lead t)
    (hq : Waits (.qScale c (g % 3)) m q) (hj : g / 3 < m) : ∃ a, H.BaseCause e a ∧ H.IsBulk e ∧ H.CompletedBy e a ∧ (∃ b, H.ev a = .unit i0 b) ∧ H.BasePath a q := by
  obtain ⟨u, xa, i', i1, a, v, n, h1, h2, h3, h4, h5, h6, D', ha, hp⟩ := W.heard_scopy hq hj
  rw [eq3] at h5
  obtain rfl := lead_ext hl h3 (hc.trans h1.symm) (hw.trans h2.symm)
  obtain rfl := W.issue_eq D D' (hn.1.trans h4.symm) (by omega)
  obtain ⟨a1, a2, a3⟩ := W.copied he hop ha rfl D.ev
  exact ⟨a, a1, a2, a3, ⟨_, ha⟩, hp⟩
/-- of the queries and the weights, told to all who use them; -/
theorem copy_q {fp : Fp} {op : Op E .unit} {b : Nat} (hb : b < 2) (D : Doo t x i 0 (.issue .bulkMb) i0) (hn : x.ph = 1 ∧ x.n = 128 * hd k c g + 6 + b) (he : H.ev e = .unit i0 ⟨fp, op⟩) (hop : op.obj = false) (hc : t.1.val = c) (hw : wp t = 12) (hl : Lead t)
    (hq : Waits (.qFull c (g % 3)) m q) (hj : g / 3 < m) : ∃ a, H.BaseCause e a ∧ H.IsBulk e ∧ H.CompletedBy e a ∧ (∃ b, H.ev a = .unit i0 b) ∧ H.BasePath a q := by
  obtain ⟨u, xa, i', i1, a, v, n, h1, h2, h3, h4, h5, h6, D', ha, hp⟩ := W.heard_qcopy hq hj hb
  rw [eq3] at h5
  obtain rfl := lead_ext hl h3 (hc.trans h1.symm) (hw.trans h2.symm)
  obtain rfl := W.issue_eq D D' (hn.1.trans h4.symm) (by omega)
  obtain ⟨a1, a2, a3⟩ := W.copied he hop ha rfl D.ev
  exact ⟨a, a1, a2, a3, ⟨_, ha⟩, hp⟩
/-- of the keys; -/
theorem copy_k {fp : Fp} {op : Op E .unit} {b : Nat} (hb : b < 3) (D : Doo t x i 0 (.issue .bulkMb) i0) (ho : Of k c i' g) (hn : x.ph = 1 ∧ x.n = 128 * sj i' g + 4 + b) (he : H.ev e = .unit i0 ⟨fp, op⟩) (hop : op.obj = false) (hc : t.1.val = c) (hw : wp t = 13) (hl : Lead t)
    (hq : Waits (.kFull c (g % 3)) m q) (hj : g / 3 < m) : ∃ a, H.BaseCause e a ∧ H.IsBulk e ∧ H.CompletedBy e a ∧ (∃ b, H.ev a = .unit i0 b) ∧ H.BasePath a q := by
  obtain ⟨u, xa, i2, i3, i1, a, v, n, h1, h2, h3, h4, h5, h6, h7, D', ha, hp⟩ := W.heard_kcopy hq hj hb
  rw [eq3] at h6 h7
  obtain rfl := ho.unique h6
  obtain rfl := lead_ext hl h3 (hc.trans h1.symm) (hw.trans h2.symm)
  obtain rfl := W.issue_eq D D' (hn.1.trans h4.symm) (by omega)
  obtain ⟨a1, a2, a3⟩ := W.copied he hop ha rfl D.ev
  exact ⟨a, a1, a2, a3, ⟨_, ha⟩, hp⟩
/-- of their scales. -/
theorem copy_k14 {fp : Fp} {op : Op E .unit} {b : Nat} (hb : b < 3) (D : Doo t x i 0 (.issue .bulkMb) i0) (ho : Of k c i' g) (hn : x.ph = 1 ∧ x.n = 128 * sj i' g + 4 + b) (he : H.ev e = .unit i0 ⟨fp, op⟩) (hop : op.obj = false) (hc : t.1.val = c) (hw : wp t = 12) (hl : Lead t)
    (hq : Waits (.kScale c (g % 3)) m q) (hj : g / 3 < m) : ∃ a, H.BaseCause e a ∧ H.IsBulk e ∧ H.CompletedBy e a ∧ (∃ b, H.ev a = .unit i0 b) ∧ H.BasePath a q := by
  obtain ⟨u, xa, i2, i3, i1, a, v, n, h1, h2, h3, h4, h5, h6, h7, D', ha, hp⟩ := W.heard_kscopy hq hj hb
  rw [eq3] at h6 h7
  obtain rfl := ho.unique h6
  obtain rfl := lead_ext hl h3 (hc.trans h1.symm) (hw.trans h2.symm)
  obtain rfl := W.issue_eq D D' (hn.1.trans h4.symm) (by omega)
  obtain ⟨a1, a2, a3⟩ := W.copied he hop ha rfl D.ev
  exact ⟨a, a1, a2, a3, ⟨_, ha⟩, hp⟩

/-- What a lane of warp 14 did before its warp's last barrier of a round comes before the arrival of the one that tells of the round. -/
theorem told_q (D : Doo t x i j y e) (hy : tcEv y = false) (hc : t.1.val = c) (hw : wp t = 14) (hg : g < its k c) (hn : x.ph = 1 ∧ x.n < 128 * hd k c g + 20) (hq : Waits (.qFull c (g % 3)) m q) (hj : g / 3 < m) : H.BasePath e q := by
  obtain ⟨u, xa, i, a, y', h1, h2, h3, h4, h5, D', hy', hp⟩ := W.heard_q14 hq hj
  rw [eq3] at h4
  refine (W.across D D' (Fin.ext (hc.trans h1.symm)) (hw.trans h2.symm) (x0 := ⟨1, 128 * hd k u.1 g + 20, 5 + 3 * g + 5 * Pf.pre k u.1 g + 1, .wbar 696⟩) (in14h h2 (by rw [h1]; exact hg) (by unfold head14; simp)) rfl (lt_at hn.1 rfl (by dsimp only; rw [h1]; exact hn.2)) (lt_at rfl h3 (by dsimp only; rw [h1]; omega)) hy hy').trans hp
theorem told_k (D : Doo t x i j y e) (hy : tcEv y = false) (hc : t.1.val = c) (hw : wp t = 14) (hi : i' < its k c) (ho : Of k c i' g) (hn : x.ph = 1 ∧ x.n < 128 * sj i' g + 20) (hq : Waits (.kFull c (g % 3)) m q) (hj : g / 3 < m) : H.BasePath e q := by
  obtain ⟨u, xa, i, i2, a, y', h1, h2, h3, h4, h5, h6, h7, D', hy', hp⟩ := W.heard_kown hq hj (b := 1) (by decide)
  rw [eq3] at h6 h7
  obtain rfl := ho.unique h6
  refine (W.across D D' (Fin.ext (hc.trans h1.symm)) (hw.trans h2.symm) (x0 := ⟨1, 128 * sj i' g + 20, 5 + 3 * (i' + 1) + 5 * g + 3, .wbar 778⟩) (in14s h2 (by rw [h1]; exact hi) (by rw [h1]; exact ho) (by unfold split14; simp)) rfl (lt_at hn.1 rfl (by dsimp only; exact hn.2)) (lt_at rfl h4 (by dsimp only; omega)) hy hy').trans hp

/-- Whatever is done to a stage's bytes before the products has been told to them. -/
theorem Stg.mtQ (h : Stg k d runs P ts H c g β α κ e) (hβ : β < 3) (hα : α < 3) (hκ : κ < 3) (hq : Waits (.qFull c (g % 3)) m q) (hj : g / 3 < m) : H.BaseCause e q := by
  cases h with
  | @fill t x i i0 _ fp op B D hc hw hl hB hn he ho hf hne =>
    have hop : op.obj = false := by rcases ho with ⟨q, rfl⟩ | rfl <;> rfl
    rcases hB with ⟨-, hg, rfl⟩ | ⟨h, -⟩
    swap; · omega
    rw [ite_eq_right (by omega)] at hw
    obtain rfl | rfl | rfl : β = 0 ∨ β = 1 ∨ β = 2 := by omega
    · obtain ⟨a, h1, -, -, -, h2⟩ := W.copy_q (b := 0) (by decide) D ⟨hn.1, by simpa [fslot] using hn.2⟩ he hop hc hw hl hq hj
      exact h1.path h2
    · obtain ⟨u, xa, i', a, y', h1, h2, h3, h4, h5, D', hy', hp⟩ := W.heard_q14 hq hj
      rw [eq3] at h4
      obtain ⟨q', hq', hp'⟩ := W.turned_q D' h1 h2 hg ⟨h3, by omega⟩ hy'
      obtain ⟨a, h1, -, -, -, h2⟩ := W.copy_q14 D ⟨hn.1, by simpa [fslot] using hn.2⟩ he hop hc hw hl hq' (by omega)
      exact h1.path ((h2.trans hp').trans hp)
    · obtain ⟨a, h1, -, -, -, h2⟩ := W.copy_q (b := 1) (by decide) D ⟨hn.1, by simpa [fslot] using hn.2⟩ he hop hc hw hl hq hj
      exact h1.path h2
  | load D hc hw hb hB hn =>
    rcases hB with ⟨-, hg, rfl⟩ | ⟨h, -⟩
    · exact (W.told_q D rfl hc hw hg ⟨hn.1, by omega⟩ hq hj).reach
    · omega
  | turn D hc hw hb hB hn =>
    rcases hB with ⟨-, hg, rfl⟩ | ⟨h, -⟩
    · exact (W.told_q D rfl hc hw hg ⟨hn.1, by omega⟩ hq hj).reach
    · omega
  | use | weigh => omega
theorem Stg.mtK (h : Stg k d runs P ts H c g β α κ e) (hβ : 3 ≤ β) (hβ' : β < 5) (hα : α < 3) (hκ : κ < 3) (hq : Waits (.kFull c (g % 3)) m q) (hj : g / 3 < m) : H.BaseCause e q := by
  cases h with
  | @fill t x i i0 _ fp op B D hc hw hl hB hn he ho hf hne =>
    have hop : op.obj = false := by rcases ho with ⟨q, rfl⟩ | rfl <;> rfl
    rcases hB with ⟨h, -⟩ | ⟨-, i', hi, hg, rfl⟩
    · omega
    obtain rfl | rfl : β = 3 ∨ β = 4 := by omega
    · obtain ⟨a, h1, -, -, -, h2⟩ := W.copy_k hα D hg ⟨hn.1, by have := hn.2; simp only [fslot] at this; simpa [Nat.add_assoc] using this⟩ he hop hc hw hl hq hj
      exact h1.path h2
    · obtain ⟨u, xa, i2, i3, a, y', h1, h2, h3, h4, h5, h6, h7, D', hy', hp⟩ := W.heard_kown hq hj (b := 1) (by decide)
      rw [eq3] at h6 h7
      obtain rfl := hg.unique h6
      obtain ⟨q', hq', hp'⟩ := W.turned_k D' h1 h2 hi hg ⟨h4, by omega⟩ hy'
      obtain ⟨a, h1, -, -, -, h2⟩ := W.copy_k14 hα D hg ⟨hn.1, by have := hn.2; simp only [fslot] at this; simpa [Nat.add_assoc] using this⟩ he hop hc hw hl hq' (by omega)
      exact h1.path ((h2.trans hp').trans hp)
  | load D hc hw hb hB hn =>
    rcases hB with ⟨h, -⟩ | ⟨-, i', hi, hg, rfl⟩
    · omega
    · exact (W.told_k D rfl hc hw hi hg ⟨hn.1, by omega⟩ hq hj).reach
  | turn D hc hw hb hB hn =>
    rcases hB with ⟨h, -⟩ | ⟨-, i', hi, hg, rfl⟩
    · omega
    · exact (W.told_k D rfl hc hw hi hg ⟨hn.1, by omega⟩ hq hj).reach
  | use | weigh => omega

/-- **The queries' stage is filled again only when all that a task does to its bytes is over**, and then a fence of the block's shared memory stands between. -/
theorem Stg.beforeQ (h : Stg k d runs P ts H c g β α κ e) (hβ : β < 3) (hα : α < 3) (hc : c < 148) (hg : g < its k c) (hq : Waits (.qFree c (g % 3)) m q) (hj : g / 3 < m) :
    ∃ (u : Thread k) (x : Entry) (i : Nat) (f : E), Doo u x i 0 (.fence (.proxy (.sp .shared))) f ∧ u.1.val = c ∧ H.BaseCause e f ∧ H.BasePath f q := by
  -- the fence of a warp that scores, at the task's end
  have fen (u : Thread k) (hu : u.1.val = c) (hw : wp u < 12) : ∃ (x : Entry) (i : Nat) (f : E), x.ph = 1 ∧ x.n = 128 * tl k c g ∧ Doo u x i 0 (.fence (.proxy (.sp .shared))) f ∧ H.BasePath f q := by
    obtain ⟨xa, i, a, y, h1, h2, h3, D, hy, hp⟩ := W.heard_free hq hj hu hw
    rw [eq3] at h2
    obtain ⟨jf, f, hj, Df⟩ := W.fence_ D (x' := ⟨1, 128 * tl k u.1 g, 4 + 16 * Pf.pre k u.1 (g + 1), .fence (.proxy (.sp .shared))⟩) (in0t hw (by rw [hu]; exact hg) (.head _)) rfl (lt_at rfl h1 (by dsimp only; rw [hu]; omega))
    exact ⟨_, jf, f, rfl, by dsimp only; rw [hu], Df, (W.path Df D (.inl hj) rfl hy).trans hp⟩
  have ht := hd_tl (k := k) (c := c) (i := g)
  by_cases h3 : κ < 3
  · obtain ⟨u, hu1, hu2⟩ := W.thread c 0 hc (by decide)
    obtain ⟨x, i, f, h1, h2, Df, hp⟩ := fen u hu1 (by change u.2.val / 32 < 12; omega)
    obtain ⟨q', hq', hp'⟩ := W.read_q Df hu1 (by change u.2.val / 32 < 12; omega) hg ⟨h1, by omega⟩ rfl
    exact ⟨u, x, i, f, Df, hu1, (Stg.mtQ W h hβ hα h3 hq' (by omega)).path hp', hp⟩
  cases h with
  | @use t x i i0 _ a' fp v B D ha hc' hw hl hb hB hph hn he hne hf =>
    rcases hB with ⟨-, -, rfl⟩ | ⟨h, -⟩
    swap; · omega
    obtain ⟨-, -, j1, g0, hg0, ho, hlt⟩ | h := hn
    swap; · omega
    obtain ⟨u, hu1, hu2⟩ := W.thread c (128 * g0) hc (by omega)
    have hwu : wp u = 4 * g0 := by change u.2.val / 32 = _; omega
    obtain ⟨x', i', f, h1, h2, Df, hp⟩ := fen u hu1 (by omega)
    have hs := hd_sj ho
    have hsj : sj g j1 = 2 * g + 1 + j1 := rfl
    obtain ⟨qs, iq, xq, v, hqs, hi, -, -, Dq, -⟩ := W.waited Df (w := .sFull c g0) (m := j1 + 1) (y0 := ⟨1, 128 * sj g j1, 0, .ptr⟩) hg0 (fun h => by omega) ⟨rfl, hu1, by omega, by omega, j1, rfl, g, hg, ho, rfl⟩ (fun _ => by dsimp only; omega) (by omega)
    obtain ⟨t2, xa, i2, i3, i1, a, v', h1', h2', h3', h4', h5', h6', h7', D', ha', -, hp'⟩ := W.heard_sum hqs (Nat.lt_succ_self _)
    obtain rfl := ho.unique h6'
    obtain rfl := lead_ext hl h3' (hc'.trans h1'.symm) (hw.trans h2'.symm)
    exact ⟨u, x', i', f, Df, hu1, ((W.committed D ha.2.1 he rfl D' ha' (lt_at hph h4' (by omega))).reach.path hp').path (W.path Dq Df (.inl hi)), hp⟩
  | @weigh t x i _ o v b D hc' hw hb hg' hn =>
    obtain ⟨x', i', f, h1, h2, Df, hp⟩ := fen t hc' hw
    have : tl k c g = 2 * g + 1 + Pf.pre k c (g + 1) := rfl
    have : hd k c g = 2 * g + Pf.pre k c g := rfl
    have := pre_mono k (c := c) (Nat.le_succ g)
    exact ⟨t, x', i', f, Df, hc', (W.path D Df (.inl ((W.idx D Df).2 (lt_at hn.1 h1 (by omega))))).reach, hp⟩
  | fill | load | turn => omega
/-- The same of the keys'. -/
theorem Stg.beforeK {q1 q2 : E} (h : Stg k d runs P ts H c g β α κ e) (hβ : 3 ≤ β) (hβ' : β < 5) (hα : α < 3) (hq1 : Waits (.kFree c (g % 3)) m q1) (hq2 : Waits (.kFull c (g % 3)) m q2) (hj : g / 3 < m) : H.BaseCause e q1 ∨ H.BaseCause e q2 := by
  by_cases h3 : κ < 3
  · exact .inr (Stg.mtK W h hβ hβ' hα h3 hq2 hj)
  left
  cases h with
  | @use t x i i0 _ a' fp v B D ha hc' hw hl hb hB hph hn he hne hf =>
    rcases hB with ⟨h, -⟩ | ⟨-, i', hi, ho, rfl⟩
    · omega
    obtain ⟨t2, xa, i2, i3, i1, a, v', h1', h2', h3', h4', h5', h6', h7', D', ha', -, hp'⟩ := W.heard_kfree hq1 hj
    rw [eq3] at h6' h7'
    obtain rfl := ho.unique h6'
    obtain rfl := lead_ext hl h3' (hc'.trans h1'.symm) (hw.trans h2'.symm)
    exact (W.committed D ha.2.1 he rfl D' ha' (lt_at hph h4' (by omega))).reach.path hp'
  | weigh => omega
  | fill | load | turn => omega

/-! ## The order of two uses -/

/-- What the turning warp does to scales comes before their copy into Tensor Memory. -/
theorem turned_use (D : Doo t x i 0 y a) (hy : tcEv y = false) (hc : t.1.val = c) (hw : wp t = 14) (hB : RdB k c β g B) (hn : x.ph = 1 ∧ x.n < B + 19) (la : Lc H c a) (h' : Stg k d runs P ts H c g β α 3 b) (hβ : β < 5) (ne : a ≠ b) : H.Cause a b := by
  obtain ⟨lb, -⟩ := Stg.lc W h'
  cases h' with
  | use D' ha' hc' hw' hl' hb' hB' hph' hn' he' hne' hf' =>
    obtain rfl := hB.inj hB'
    rcases hB with ⟨h3, hg, rfl⟩ | ⟨h3, i', hi, ho, rfl⟩
    · obtain ⟨q, hq, hp⟩ := W.used_q D' ha'.1 hc' hw' hl' hg ⟨hph', by omega⟩
      -- the fence of the lane, behind its last store
      obtain ⟨u, xa, i2, a', y', h1, h2, h4, h5, h6, Da, hy', hp'⟩ := W.heard_q14 hq (Nat.lt_succ_self _)
      rw [eq3] at h5
      have hm : (⟨1, 128 * hd k t.1 g + 19, 5 + 3 * g + 5 * Pf.pre k t.1 g + 1, .fence (.proxy (.sp .shared))⟩ : Entry) ∈ plan t := in14h hw (by rw [hc]; exact hg) (by unfold head14; simp)
      have hm2 : (⟨1, 128 * hd k u.1 g + 20, 5 + 3 * g + 5 * Pf.pre k u.1 g + 1, .wbar 696⟩ : Entry) ∈ plan u := in14h h2 (by rw [h1]; exact hg) (by unfold head14; simp)
      obtain ⟨jf, f, -, Df, hp2⟩ := W.across_fence Da (Fin.ext (hc.trans h1.symm)) (hw.trans h2.symm) hm hm2 rfl rfl (lt_at rfl rfl (by dsimp only; rw [hc, h1]; omega)) (lt_at rfl h4 (by dsimp only; rw [h1]; omega)) hy'
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hc) (W.path D Df (.inl ((W.idx D Df).2 (lt_at hn.1 rfl (by dsimp only; rw [hc]; omega)))) hy rfl).reach (((hp2.trans hp').trans hp).trans (W.from_issue he' rfl))
    · obtain ⟨q, hq, hp⟩ := W.used_k D' ha'.1 hc' hw' hl' hi ho ⟨hph', by omega⟩
      obtain ⟨u, xa, i2, i3, a', y', h1, h2, h3', h4, h5, h6, h7, Da, hy', hp'⟩ := W.heard_kown hq (Nat.lt_succ_self _) (b := 1) (by decide)
      rw [eq3] at h6 h7
      obtain rfl := ho.unique h6
      have hm : (⟨1, 128 * sj i' g + 19, 5 + 3 * (i' + 1) + 5 * g + 3, .fence (.proxy (.sp .shared))⟩ : Entry) ∈ plan t := in14s hw (by rw [hc]; exact hi) (by rw [hc]; exact ho) (by unfold split14; simp)
      have hm2 : (⟨1, 128 * sj i' g + 20, 5 + 3 * (i' + 1) + 5 * g + 3, .wbar 778⟩ : Entry) ∈ plan u := in14s h2 (by rw [h1]; exact hi) (by rw [h1]; exact ho) (by unfold split14; simp)
      obtain ⟨jf, f, -, Df, hp2⟩ := W.across_fence Da (Fin.ext (hc.trans h1.symm)) (hw.trans h2.symm) hm hm2 rfl rfl (lt_at rfl rfl (by dsimp only; omega)) (lt_at rfl h4 (by dsimp only; omega)) hy'
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hc) (W.path D Df (.inl ((W.idx D Df).2 (lt_at hn.1 rfl (by dsimp only; omega)))) hy rfl).reach (((hp2.trans hp').trans hp).trans (W.from_issue he' rfl))

/-- **The earlier of two uses of a stage's bytes is caused before the later.** -/
theorem Stg.lt (h : Stg k d runs P ts H c g β α κ a) (h' : Stg k d runs P ts H c g' β α κ' b) (hs : g % 3 = g' % 3) (hκ : κ < 5) (hκ' : κ' < 5) (hc : c < 148) (hβ : β < 5) (hα : α < 3) (hα0 : β < 3 → α = 0) (hg : β < 3 → g < its k c) (ne : a ≠ b) (hlt : g < g' ∨ g = g' ∧ κ < κ' ∧ κ' ≠ 4 ∨ g = g' ∧ κ = 0 ∧ κ' = 4) : H.Cause a b := by
  obtain ⟨la, pa⟩ := Stg.lc W h
  obtain ⟨lb, pb⟩ := Stg.lc W h'
  have both (hbig : (κ = 0 ∨ κ = 3) ∧ (κ' = 0 ∨ κ' = 3)) (hp : H.BaseCause a b) : H.Cause a b := la.same lb ne ((pa.2 hbig.1).trans (pb.2 hbig.2).symm) hp
  have gen (h : ¬(κ' = 0 ∨ κ' = 3)) : H.proxy b = .generic := lb.prox.resolve_right fun h' => h (pb.1 h')
  by_cases hgg : g < g'
  · by_cases h3 : β < 3
    · obtain ⟨q, hq, hp⟩ := Stg.afterQ W h' h3
      rw [← hs] at hq
      obtain ⟨u, x, i, f, Df, hu, h1, h2⟩ := Stg.beforeQ W h h3 hα hc (hg h3) hq (by omega)
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hu) h1 (h2.trans hp)
    · obtain ⟨q1, q2, hq1, hq2, hp1, hp2, hf⟩ := Stg.afterK W h' (by omega) hβ
      rw [← hs] at hq1 hq2
      have h1 := Stg.beforeK W h (by omega) hβ hα hq1 hq2 (by omega)
      by_cases h4 : β = 4
      · subst h4
        obtain ⟨u, x, i, f, Df, hu, hf1, hf2, hf3⟩ := hf rfl
        exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hu) (h1.elim (·.path hf1) (·.path hf2)) hf3
      · refine both ⟨?_, ?_⟩ (h1.elim (·.path hp1) (·.path hp2))
        · cases h <;> first | omega | simp
        · cases h' <;> first | omega | simp
  obtain rfl : g = g' := by omega
  cases h with
  | @fill t x i i0 _ fp op B D hc' hw hl hB hn he ho hf hne =>
    have hop : op.obj = false := by rcases ho with ⟨q, rfl⟩ | rfl <;> rfl
    have h0 : Stg k d runs P ts H c g β α 0 a := .fill D hc' hw hl hB hn he ho hf hne
    have bulk {a' q : E} (h1 : H.BaseCause a a') (h2 : H.IsBulk a) (h3 : H.CompletedBy a a') (h4 : ∃ b, H.ev a' = .unit i0 b) (h5 : H.BasePath a' q) (hp : H.BasePath q b) (hk : ¬(κ' = 0 ∨ κ' = 3)) : H.Cause a b := by
      obtain ⟨_, hev⟩ := h4
      exact .inl (.cross ne h1 (.inr (.inr (.inr ⟨h2, h3, .inr fun t r k n h => by rw [hev] at h; cases h⟩))) (.inl (gen hk)) (h5.trans hp))
    cases h' with
    | fill => omega
    | use D' ha' h1' hw' hl' hb' hB' hph' hn' he' hne' hf' =>
      obtain rfl := hB.inj hB'
      rcases hB with ⟨h3, hg', rfl⟩ | ⟨h3, i', hi, ho', rfl⟩
      · obtain ⟨q, hq, hp⟩ := W.used_q D' ha'.1 h1' hw' hl' hg' ⟨hph', by omega⟩
        exact both (by simp) ((Stg.mtQ W h0 h3 hα (by decide) hq (by omega)).path (hp.trans (W.from_issue he' rfl)))
      · obtain ⟨q, hq, hp⟩ := W.used_k D' ha'.1 h1' hw' hl' hi ho' ⟨hph', by omega⟩
        exact both (by simp) ((Stg.mtK W h0 h3 hβ hα (by decide) hq (by omega)).path (hp.trans (W.from_issue he' rfl)))
    | weigh D' h1' hw' hb' hg' hn' =>
      subst hb'
      rcases hB with ⟨-, -, rfl⟩ | ⟨h, -⟩
      swap; · omega
      obtain ⟨q, hq, hp⟩ := W.read_q D' h1' hw' hg' ⟨hn'.1, by omega⟩ rfl
      obtain ⟨a', a1, a2, a3, a4, a5⟩ := W.copy_q (b := 1) (by decide) D ⟨hn.1, by simpa [fslot] using hn.2⟩ he hop hc' hw hl hq (by omega)
      exact bulk a1 a2 a3 a4 a5 hp (by omega)
    | load D' h1' hw' hb' hB' hn' =>
      obtain rfl := hB.inj hB'
      rcases hB with ⟨h3, hg', rfl⟩ | ⟨h3, i', hi, ho', rfl⟩
      · obtain rfl : β = 1 := by omega
        obtain ⟨q, hq, hp⟩ := W.turned_q D' h1' hw' hg' ⟨hn'.1, by omega⟩ rfl
        obtain ⟨a', a1, a2, a3, a4, a5⟩ := W.copy_q14 D ⟨hn.1, by simpa [fslot] using hn.2⟩ he hop hc' hw hl hq (by omega)
        exact bulk a1 a2 a3 a4 a5 hp (by omega)
      · obtain rfl : β = 4 := by omega
        obtain ⟨q, hq, hp⟩ := W.turned_k D' h1' hw' hi ho' ⟨hn'.1, by omega⟩ rfl
        obtain ⟨a', a1, a2, a3, a4, a5⟩ := W.copy_k14 hα D ho' ⟨hn.1, by have := hn.2; simp only [fslot] at this; simpa [Nat.add_assoc] using this⟩ he hop hc' hw hl hq (by omega)
        exact bulk a1 a2 a3 a4 a5 hp (by omega)
    | turn D' h1' hw' hb' hB' hn' =>
      obtain rfl := hB.inj hB'
      rcases hB with ⟨h3, hg', rfl⟩ | ⟨h3, i', hi, ho', rfl⟩
      · obtain rfl : β = 1 := by omega
        obtain ⟨q, hq, hp⟩ := W.turned_q D' h1' hw' hg' ⟨hn'.1, by omega⟩ rfl
        obtain ⟨a', a1, a2, a3, a4, a5⟩ := W.copy_q14 D ⟨hn.1, by simpa [fslot] using hn.2⟩ he hop hc' hw hl hq (by omega)
        exact bulk a1 a2 a3 a4 a5 hp (by omega)
      · obtain rfl : β = 4 := by omega
        obtain ⟨q, hq, hp⟩ := W.turned_k D' h1' hw' hi ho' ⟨hn'.1, by omega⟩ rfl
        obtain ⟨a', a1, a2, a3, a4, a5⟩ := W.copy_k14 hα D ho' ⟨hn.1, by have := hn.2; simp only [fslot] at this; simpa [Nat.add_assoc] using this⟩ he hop hc' hw hl hq (by omega)
        exact bulk a1 a2 a3 a4 a5 hp (by omega)
  | @load t x _ _ _ _ B1 _ D h1 hw hb hB hn =>
    by_cases h3 : κ' = 3
    · subst h3; exact W.turned_use D rfl h1 hw hB ⟨hn.1, by omega⟩ la h' hβ ne
    · cases h' with
      | @turn u x' i' _ o' n' B' D' h1' hw' hb' hB' hn' ho' =>
        obtain rfl := hB.inj hB'
        have go {x0 : Entry} {l : Nat} (hm : x0 ∈ plan u) (hx0 : x0.act = .wbar l) (h2 : x0.ph = 1 ∧ x0.n = B1 + 6 * α + 5) : H.Cause a b :=
          (W.across D D' (Fin.ext (h1.trans h1'.symm)) (hw.trans hw'.symm) hm hx0 (lt_at hn.1 h2.1 (by omega)) (lt_at h2.1 hn'.1 (by omega)) rfl rfl).reach.cause ne (la.prox.resolve_right fun h => by have := pa.1 h; omega) (gen (by omega))
        rcases hB with ⟨h3, hg', rfl⟩ | ⟨h3, i', hi, ho', rfl⟩
        · obtain rfl := hα0 h3
          exact go (x0 := ⟨1, 128 * hd k u.1 g + 1 + 4, 5 + 3 * g + 5 * Pf.pre k u.1 g, .wbar 690⟩) (in14h hw' (by rw [h1']; exact hg') (by unfold head14 Pf.turn; simp)) rfl ⟨rfl, by dsimp only; rw [h1']⟩
        · refine go (x0 := ⟨1, 128 * sj i' g + (6 * α + 1) + 4, 5 + 3 * (i' + 1) + 5 * g + α, .wbar (if α = 0 then 742 else if α = 1 then 757 else 773)⟩) (in14s hw' (by rw [h1']; exact hi) (by rw [h1']; exact ho') ?_) rfl ⟨rfl, by dsimp only; omega⟩
          obtain rfl | rfl | rfl : α = 0 ∨ α = 1 ∨ α = 2 := by omega
          all_goals unfold split14 Pf.turn; simp
      | fill | load | use | weigh => omega
  | turn D h1 hw hb hB hn =>
    obtain rfl : κ' = 3 := by omega
    exact W.turned_use D rfl h1 hw hB ⟨hn.1, by omega⟩ la h' hβ ne
  | use | weigh => omega
end Play
end Lachesis.SparseScores.Pf
