import Kernels.MoeGemmSecond.Eight
import Kernels.MoeGemmSecond.Stage

/-! # The two store buffers

In a round the four warps that store write a buffer of 4,096 bytes, and the lane that stores sends its halves. Each byte is one lane's in a round, and rounds of one buffer are apart.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

/-- Where in the buffer lane `l` of warp `w` stores its `j`-th two bytes of half `h`. -/
def cellAt (w l h j : Nat) : Nat := 1024 * h + rowAt w (8 * (j / 2) + 2 * (l % 4) + j % 2) + 2 * (l / 4)

theorem xor_inj {x x' c : Nat} (h : x ^^^ c = x' ^^^ c) : x = x' := by
  have := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using this
theorem xor_onto : ∀ X < 8, ∀ q < 8, ∃ a < 2, ∃ b < 4, (4 * a + b) ^^^ q = X := by decide +kernel

theorem cellAt_eq {w l h j : Nat} (hl : l < 32) (hj : j < 8) : ∃ X Q, X < 8 ∧ Q = 2 * (l % 4) + j % 2 ∧ X = ((4 * (w % 2) + j / 2) ^^^ Q) ∧ cellAt w l h j = 1024 * h + 16 * X + 128 * Q + 2048 * (w / 2 % 2) + 2 * (l / 4) := by
  refine ⟨(4 * (w % 2) + j / 2) ^^^ (2 * (l % 4) + j % 2), _, Nat.xor_lt_two_pow (n := 3) (by omega) (by omega), rfl, rfl, ?_⟩
  unfold cellAt rowAt
  rw [show (8 * (j / 2) + 2 * (l % 4) + j % 2) / 8 = j / 2 by omega, show (8 * (j / 2) + 2 * (l % 4) + j % 2) % 8 = 2 * (l % 4) + j % 2 by omega]
  omega

theorem cellAt_inj {w l h j w' l' h' j' p : Nat} (hw : 3 < w ∧ w < 8) (hw' : 3 < w' ∧ w' < 8) (hl : l < 32) (hl' : l' < 32) (hh : h < 2) (hh' : h' < 2) (hj : j < 8) (hj' : j' < 8) (h1 : cellAt w l h j ≤ p ∧ p < cellAt w l h j + 2) (h2 : cellAt w' l' h' j' ≤ p ∧ p < cellAt w' l' h' j' + 2) : w = w' ∧ l = l' ∧ h = h' ∧ j = j' := by
  obtain ⟨X, Q, hX, hQ, hXe, e⟩ := cellAt_eq (w := w) (h := h) hl hj
  obtain ⟨X', Q', hX', hQ', hXe', e'⟩ := cellAt_eq (w := w') (h := h') hl' hj'
  rw [e] at h1; rw [e'] at h2
  obtain ⟨a1, a2, a3, a4, a5⟩ : h = h' ∧ X = X' ∧ Q = Q' ∧ w / 2 % 2 = w' / 2 % 2 ∧ l / 4 = l' / 4 := by
    have b1 : Q < 8 := by omega
    have b2 : Q' < 8 := by omega
    have b3 : l / 4 < 8 := by omega
    have b4 : l' / 4 < 8 := by omega
    have b5 : w / 2 % 2 < 2 := by omega
    have b6 : w' / 2 % 2 < 2 := by omega
    generalize l / 4 = A at *; generalize l' / 4 = A' at *; generalize w / 2 % 2 = B at *; generalize w' / 2 % 2 = B' at *
    clear hXe hXe' e e' hQ hQ' hw hw' hl hl'
    omega
  have := xor_inj (hXe.symm.trans (a2.trans (a3 ▸ hXe')))
  clear hXe hXe' e e' h1 h2
  omega

theorem cellAt_onto {p : Nat} (hp : p < 4096) : ∃ w, 3 < w ∧ w < 8 ∧ ∃ l < 32, ∃ h < 2, ∃ j < 8, cellAt w l h j ≤ p ∧ p < cellAt w l h j + 2 := by
  obtain ⟨B, h, Q, X, A, z, hB, hh, hQ, hX, hA, hz, e⟩ : ∃ B h Q X A z, B < 2 ∧ h < 2 ∧ Q < 8 ∧ X < 8 ∧ A < 8 ∧ z < 2 ∧ p = 2048 * B + 1024 * h + 128 * Q + 16 * X + 2 * A + z :=
    ⟨p / 2048, p / 1024 % 2, p / 128 % 8, p / 16 % 8, p / 2 % 8, p % 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨a, ha, b, hb, hXe⟩ := xor_onto X hX Q hQ
  have hl : 4 * A + Q / 2 < 32 := by omega
  have hj : 2 * b + Q % 2 < 8 := by omega
  refine ⟨4 + 2 * B + a, by omega, by omega, _, hl, h, hh, _, hj, ?_⟩
  obtain ⟨X', Q', hX', hQ', hXe', e'⟩ := cellAt_eq (w := 4 + 2 * B + a) (h := h) hl hj
  obtain rfl : Q = Q' := by omega
  rw [show (4 + 2 * B + a) % 2 = a by omega, show (2 * b + Q % 2) / 2 = b by omega, hXe] at hXe'
  subst hXe'
  rw [e', show (4 + 2 * B + a) / 2 % 2 = B by omega, show (4 * A + Q / 2) / 4 = A by omega]
  omega

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}

/-- Event `e` is, in round `r`, a use of block `c`'s store buffer: 0 a lane's store of two bytes, 1 the read of a half that is sent. -/
inductive Buf (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c r p : Nat) : Nat → E → Prop
  | mat {t x i e n rc h j} (D : Do k d runs P ts H t x i 2 (.acc ⟨by_ c (4096 * (r % 2) + cellAt (wp t) (ln t) h j) 2, .write .weak n⟩) e) (hs : Seen k d runs P ts t i x rc) (hj : (rc.own[2]?).bind (·[j]?) = some (.acc ⟨by_ c (4096 * (r % 2) + cellAt (wp t) (ln t) h j) 2, .write .weak n⟩))
      (hc : t.1.val = c) (hw : 3 < wp t) (hn : x.ph = 1 ∧ x.n = 64 * r + 9 + 6 * h) (hb : h < 2 ∧ j < 8) (hp : 4096 * (r % 2) + cellAt (wp t) (ln t) h j ≤ p ∧ p < 4096 * (r % 2) + cellAt (wp t) (ln t) h j + 2) : Buf k d runs P ts H c r p 0 e
  | send {t x i i0 e fp v h} (D : Do k d runs P ts H t x i 0 (.issue .bulkGroup) i0) (hc : t.1.val = c) (hw : wp t = 4) (hl : Lead t) (hn : x.ph = 1 ∧ x.n = 64 * r + 19 + h) (he : H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) v⟩) (hf : ∀ l, l ∈ fp ↔ l ∈ by_ c (4096 * (r % 2) + 2048 * h) 2048)
      (hp : h < 2 ∧ 4096 * (r % 2) + 2048 * h ≤ p ∧ p < 4096 * (r % 2) + 2048 * h + 2048) : Buf k d runs P ts H c r p 1 e

variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g κ κ' : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

theorem Buf.lc (h : Buf k d runs P ts H c r p κ e) : Lc H c e ∧ H.In e (sm c p) := by
  cases h with
  | mat D hs hj hc hw hn hb hp => exact ⟨W.lc_own D rfl (by decide) (by simp), by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using mem_by.2 ⟨_, rfl, hp.1, hp.2⟩⟩
  | @send _ _ _ _ _ fp _ _ D hc hw hl hn he hf hp =>
    have h1 : sm c p ∈ fp := (hf _).2 (mem_by.2 ⟨_, rfl, hp.2.1, hp.2.2⟩)
    exact ⟨(W.lc_unit (a := .bulkGroup) D.ev rfl he (List.ne_nil_of_mem h1) (fun l hl => by obtain ⟨p, h, -⟩ := mem_by.1 ((hf l).1 hl); exact ⟨p, h⟩) ⟨rfl, by simp [Op.operand?]⟩).1, by simpa [Exec.In, Exec.fp, he] using h1⟩

/-- Distinct events of one stage are distinct in its list. -/
theorem index_eq {rc : Rec} (hs : Seen k d runs P ts t i x rc) (h1 : H.ev e = .own t (t, i) k' y) (h2 : H.ev e' = .own t (t, i) k' y') : ∃ j j' : Nat, (rc.own[k']?).bind (·[j]?) = some y ∧ (rc.own[k']?).bind (·[j']?) = some y' ∧ (j = j' → e = e') := by
  obtain ⟨name, inj, -, hn, -⟩ := id W.he
  obtain ⟨n, j, a, b, c⟩ := Prog.own_name hn h1
  obtain ⟨n', j', a', b', c'⟩ := Prog.own_name hn h2
  cases a; cases a'
  simp only [ownAt, W.in_runs hs.rec_, Option.bind_some] at c c'
  exact ⟨j, j', c, c', fun h => inj (b.trans (h ▸ b'.symm))⟩

theorem fence_filled (D : Doo t x i j y e) (hw : 3 < wp t) (hg : r < 8 * its k t.1) (hx : x.ph = 1 ∧ 64 * r + 16 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * r + 16 ∧ Doo t x' i' 0 (.fence (.proxy (.sp .shared))) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * r + 16, 5 + (if wp t = 4 then 12 else 11) * r + 9, .fence (.proxy (.sp .shared))⟩) (in3 k _ _ _ hw hg (by unfold step3; simp)) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩
theorem fence_sent (D : Doo t x i j y e) (hw : wp t = 4) (hg : r < 8 * its k t.1) (hx : x.ph = 1 ∧ 64 * r + 4 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * r + 4 ∧ Doo t x' i' 0 (.fence (.proxy (.sp .shared))) f := by
  obtain ⟨i', f, hi, hf⟩ := W.fence_ D (x' := ⟨1, 64 * r + 4, 5 + (if wp t = 4 then 12 else 11) * r, .fence (.proxy (.sp .shared))⟩) (in3 k _ _ _ (by omega) hg (by unfold step3; simp [hw])) rfl (lt_at rfl hx.1 hx.2)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩
theorem wait_sent (D : Doo t x i j y e) (hw : wp t = 4) (hg : r < 8 * its k t.1) (hx : x.ph = 1 ∧ 64 * r + 3 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * r + 3 ∧ Doo t x' i' 0 (.asyncWait (.groupRead 1)) f := by
  obtain ⟨i', f, hi, hf⟩ := W.earlier D (x' := ⟨1, 64 * r + 3, 5 + (if wp t = 4 then 12 else 11) * r, .waitRead 1⟩) (in3 k _ _ _ (by omega) hg (by unfold step3; simp [hw])) (lt_at rfl hx.1 hx.2) (j' := 0) (p := 0) (y' := .asyncWait (.groupRead 1)) (fun r' h => by unfold Is at h; cases h; rfl)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩
theorem group_sent (D : Doo t x i j y e) (hw : wp t = 4) (hl : Lead t) (hg : r < 8 * its k t.1) (hx : x.ph = 1 ∧ 64 * r + 21 < x.n) : ∃ i' x' f, i' < i ∧ x'.ph = 1 ∧ x'.n = 64 * r + 21 ∧ Doo t x' i' 0 (.commitGroup true) f := by
  obtain ⟨i', f, hi, hf⟩ := W.earlier D (x' := ⟨1, 64 * r + 21, 5 + (if wp t = 4 then 12 else 11) * r + 11, .commitG⟩) (in3 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) (by omega) hg (by have hl' : ln t = Elected k t.1 (wp t) := hl; unfold step3 MoeGemmSecond.only; simp only [hw] at hl' ⊢; simp [hl'])) (lt_at rfl hx.1 hx.2) (j' := 0) (p := 0) (y' := .commitGroup true) (fun r' h => by unfold Is at h; cases h; rfl)
  exact ⟨i', _, f, hi, rfl, rfl, hf⟩

omit W in
theorem past_at (h : x.ph = 1) (hn : n < x.n) : x.at_ k c > past k c + n := by unfold Entry.at_ Entry.key; rw [h]; omega

/-- **The earlier of two uses of a store buffer's byte is caused before the later.** -/
theorem Buf.lt (h : Buf k d runs P ts H c r p κ a) (h' : Buf k d runs P ts H c r' p κ' b) (hg : r' < 8 * its k c) (ne : a ≠ b) (hlt : r < r' ∨ r = r' ∧ κ = 0 ∧ κ' = 1) (hne : κ = 0 ∨ κ' = 0) : H.Cause a b := by
  obtain ⟨la, -⟩ := Buf.lc W h
  obtain ⟨lb, -⟩ := Buf.lc W h'
  have hr2 : r % 2 = r' % 2 := by
    have (κ : Nat) (e : E) (r : Nat) (h : Buf k d runs P ts H c r p κ e) : r % 2 = p / 4096 := by
      cases h with
      | @mat t _ _ _ _ _ h j D hs hj hc hw hn hb hp =>
        have h1 := rowAt_le (w := wp t) (q := 8 * (j / 2) + 2 * (ln t % 4) + j % 2) (by omega)
        have h2 : ln t < 32 := Nat.mod_lt _ (by decide)
        unfold cellAt at hp; omega
      | send D hc hw hl hn he hf hp => omega
    rw [this _ _ _ h, this _ _ _ h']
  cases h with
  | mat D hs hj hc hw hn hb hp =>
    cases h' with
    | mat D' hs' hj' hc' hw' hn' hb' hp' =>
      exact (W.eighth (N := 2 * r + 1) D D' (Fin.ext (hc.trans hc'.symm)) hw hw' ⟨hn.1, by unfold eightAt; omega⟩ (past_at hn'.1 (by unfold eightAt; omega)) (by rw [hc']; omega) rfl rfl).reach.cause ne (proxy_own D.ev) (proxy_own D'.ev)
    | send D' hc' hw' hl' hn' he' hf' hp' =>
      obtain ⟨x2, i2, y2, a', h1, h2, D2, h3, hpa⟩ := W.eight_heard (N := 2 * r + 1) D' (Fin.ext (hc.trans hc'.symm)) hw (by omega) (past_at hn'.1 (by unfold eightAt; omega)) (by rw [hc']; omega) rfl
      unfold eightAt at h2
      obtain ⟨jf, xf, f, hj, h4, h5, Df⟩ := W.fence_filled D2 hw (r := r) (by rw [hc]; omega) ⟨h1, by omega⟩
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hc) (BasePath.reach (W.path D Df (.inl ((W.idx D Df).2 (lt_at hn.1 h4 (by omega)))) rfl rfl)) (BasePath.along (((W.path Df D2 (.inl hj) rfl h3).trans hpa).trans (IssueEdge.base ⟨by simp [Exec.obj, acc?, he', Op.obj], by simp [issueOf, he']⟩)) a)
  | @send t _ _ ia _ _ _ _ D hc hw hl hn he hf hp =>
    cases h' with
    | send => omega
    | mat D' hs' hj' hc' hw' hn' hb' hp' =>
      have h4 : 3 < wp t := by omega
      obtain ⟨x2, i2, y2, a', h1, h2, D2, h3, hpa⟩ := W.eight_heard (t := t) (N := 2 * r') D' (Fin.ext (hc.trans hc'.symm)) h4 hw' (past_at hn'.1 (by unfold eightAt; omega)) (by rw [hc']; omega) rfl
      unfold eightAt at h2
      obtain ⟨jf, xf, f, hj, h5, h6, Df⟩ := W.fence_sent D2 hw (r := r') (by rw [hc]; omega) ⟨h1, by omega⟩
      obtain ⟨js, xs, s, hjs, h7, h8, Ds⟩ := W.wait_sent Df hw (r := r') (by rw [hc]; omega) ⟨h5, by omega⟩
      obtain ⟨j2, x3, c2, hj2, h9, h10, Dc2⟩ := W.group_sent Ds hw hl (r := r' - 1) (by rw [hc]; omega) ⟨h7, by omega⟩
      obtain ⟨j1, x4, c1, hj1, h11, h12, Dc1⟩ := W.group_sent Dc2 hw hl (r := r) (by rw [hc]; omega) ⟨h9, by omega⟩
      have hcb : H.CompletedBy a s := by
        refine ⟨by simp [Exec.obj, acc?, he, Op.obj], .inr ⟨ia, .bulkGroup, ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩, ?_⟩⟩
        simp only [TrackedByArm, Ds.ev]
        exact ⟨.inl trivial, ⟨c1, W.po D.ev Dc1.ev (.inl ((W.idx D Dc1).2 (lt_at hn.1 h11 (by omega)))), ⟨_, _, _, Dc1.ev⟩, c2, W.po Dc1.ev Dc2.ev (.inl hj1), ⟨_, _, _, Dc2.ev⟩, W.po Dc2.ev Ds.ev (.inl hj2)⟩, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hc) (hcb.reach.path (W.path Ds Df (.inl hjs) rfl rfl)) (BasePath.along ((W.path Df D2 (.inl hj) rfl h3).trans hpa) a)
end Play
end Lachesis.MoeGemmSecond
