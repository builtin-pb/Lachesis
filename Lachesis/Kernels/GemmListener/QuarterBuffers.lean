import Kernels.GemmListener.QuarterUses
import Kernels.GemmListener.Place

/-! # The store buffers and the scales are used in order

A quarter's results are put into its buffer by the 128 storing threads, four bytes at a time, each byte by one of them, and read by 32 copies, all behind a meeting. The copies of a quarter are known to be over only behind the next quarter's, so the buffer is safe to use anew two quarters later; it is used anew four quarters later.
-/

namespace Lachesis.GemmListener.Quarter
open Front Exec

attribute [local irreducible] outPairs

/-- Records of plain numbers at one place, in order or alike. -/
theorem held_plain {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {T : E → Prop} {done : Prop} (ha : G.Admitted)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → T e)
    (initial : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false)
    (data : ∀ {e}, T e → G.Data e)
    (num : ∀ {e}, T e → G.Writes e → ∃ n, G.wv e = .num n)
    (order : ∀ {e x}, T e → T x → G.Writes e → e ≠ x → ¬G.SameUnit e x → G.Cause e x ∨ G.Cause x e ∨ G.SameWrite e x)
    (cover : ∀ {e}, T e → G.Reads e → (∀ w, G.Writes w → G.In w l → ∃ n, G.wv w = .num n) ∨ ∃ x, T x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e) : Held G l done := by
  refine ⟨fun hne hw hm hi hi' hl hl' hu => .inr (order (classify hi (.inr hw) hl) (classify hi' hm hl') hw hne hu), ?_, ?_, ?_, ?_, ?_⟩
  · intro r w hr hi _ hl hw hl'
    by_cases h : G.IsInit w
    · rcases cover (classify hi (.inl hr) hl) hr with hn | ⟨x, hx, hxw, hxl, hne, hc⟩
      · exact .inl (hn w hw hl')
      by_cases he : w = x
      · subst w; exact .inl (num hx hxw)
      exact .inr (.inr ⟨x, hxw, hxl, ha.wf.co_init _ _ h hxw ⟨l, hl', hxl⟩ he, hne, hc⟩)
    exact .inl (num (classify h (.inr hw) hl') hw)
  · intro hf e hi hm hl op hop
    obtain ⟨ho, _, hd⟩ := data (classify hi hm hl)
    exact hd op hop (fun hr => hf.value ha hr ho)
  · intro a b hc _ ho hw hi' hl hl'
    by_cases hi : G.IsInit a
    · rw [initial hi hl] at ho; cases ho
    have hw := (ha.wf.co_wf _ _ hc).1
    obtain ⟨_, hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv] at ho; cases ho
  · intro _ e hi hm hl hs
    exact ((data (classify hi hm hl)).2.1 hs).elim
  · intro _ _ a hw hi hl _
    obtain ⟨_, hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv]; rfl

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i j : Nat} {x x' : Entry} {y : Ev Loc} {e a b : E} {l : Loc} {c p v v' q n : Nat}

/-! ## Numbers -/

/-- Entry `x` stands at line `i` of square `v`. -/
def On (v i : Nat) (x : Entry) : Prop := x.v = v + 1 ∧ x.j = 0 ∧ x.i = i
theorem Sits.on {i : Nat} {A : Act} (h : Sits v i A x) : On v i x := ⟨h.1, h.2.1, h.2.2.1⟩
theorem On.lt {i i' : Nat} (h : On v i x) (h' : On v' i' x') (hl : v < v' ∨ v = v' ∧ i < i') : x.lt x' := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨h4, h5, h6⟩ := h'; unfold Entry.lt; omega

theorem xor_four : ∀ a < 4, ∀ j < 4, a ^^^ j < 4 ∧ a ^^^ (a ^^^ j) = j := by decide
/-- A byte of a buffer is one thread's, in one of its stores. -/
theorem putAt_inj {s s' j' n' : Nat} (hs : s < 128) (hs' : s' < 128) (hj : j < 4) (hj' : j' < 4) (hn : n < 4) (hn' : n' < 4) (h : putAt s q j + 4 * n ≤ p ∧ p < putAt s q j + 4 * n + 4) (h' : putAt s' q j' + 4 * n' ≤ p ∧ p < putAt s' q j' + 4 * n' + 4) : s = s' ∧ j = j' ∧ n = n' := by
  unfold putAt at h h'
  obtain ⟨h1, e1⟩ := xor_four (s / 2 % 4) (Nat.mod_lt _ (by decide)) j hj
  obtain ⟨h2, e2⟩ := xor_four (s' / 2 % 4) (Nat.mod_lt _ (by decide)) j' hj'
  generalize hX : s / 2 % 4 ^^^ j = X at *; generalize hX' : s' / 2 % 4 ^^^ j' = X' at *
  obtain ⟨rfl, rfl, rfl⟩ : s = s' ∧ X = X' ∧ n = n' := by clear hX hX' e1 e2; omega
  exact ⟨rfl, e1.symm.trans e2, rfl⟩
theorem putAt_range {s : Nat} (hs : s < 128) (hj : j < 4) (hn : n < 4) : bufAt q ≤ putAt s q j + 4 * n ∧ putAt s q j + 4 * n + 4 ≤ bufAt q + 8192 := by
  have := (xor_four (s / 2 % 4) (Nat.mod_lt _ (by decide)) j hj).1
  unfold putAt; omega
theorem putAt_onto (h : bufAt q ≤ p ∧ p < bufAt q + 8192) : ∃ s < 128, ∃ j < 4, ∃ n < 4, putAt s q j + 4 * n ≤ p ∧ p < putAt s q j + 4 * n + 4 := by
  obtain ⟨r, rfl⟩ : ∃ r, p = bufAt q + r := ⟨p - bufAt q, by omega⟩
  obtain ⟨h1, e1⟩ := xor_four (r / 64 / 2 % 4) (Nat.mod_lt _ (by decide)) (r / 16 % 4) (Nat.mod_lt _ (by decide))
  refine ⟨r / 64, by omega, r / 64 / 2 % 4 ^^^ r / 16 % 4, h1, r / 4 % 4, Nat.mod_lt _ (by decide), ?_⟩
  unfold putAt; rw [e1]; omega

/-- A square's next two quarters: the commit of the next one's copy and its wait, then the fence and the meeting of the one behind it, all before the buffer is used anew. -/
theorem next (hq : q < 4) (h : v < v') : ∃ v1 q1 v2 q2, q1 < 4 ∧ q2 < 4 ∧ v1 ≤ v' ∧ v2 ≤ v' ∧ (v < v1 ∨ v = v1 ∧ cpL q + 1 < cpL q1 + 1) ∧ (v1 < v2 ∨ v1 = v2 ∧ cpL q1 + 2 < putL q2 + 4) ∧ (v2 < v' ∨ v2 = v' ∧ barL q2 < putL q) := by
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  · exact ⟨v, 1, v, 2, by decide, by decide, by omega, by omega, .inr ⟨rfl, by decide⟩, .inr ⟨rfl, by decide⟩, .inl h⟩
  · exact ⟨v, 2, v, 3, by decide, by decide, by omega, by omega, .inr ⟨rfl, by decide⟩, .inr ⟨rfl, by decide⟩, .inl h⟩
  · exact ⟨v, 3, v + 1, 0, by decide, by decide, by omega, by omega, .inr ⟨rfl, by decide⟩, .inl (by omega), (Nat.lt_or_eq_of_le (show v + 1 ≤ v' from h)).imp_right fun h => ⟨h, by decide⟩⟩
  · exact ⟨v + 1, 0, v + 1, 1, by decide, by decide, by omega, by omega, .inl (by omega), .inr ⟨rfl, by decide⟩, (Nat.lt_or_eq_of_le (show v + 1 ≤ v' from h)).imp_right fun h => ⟨h, by decide⟩⟩

theorem lines : ∀ q < 4, putL q + 4 < barL q ∧ barL q < cpL q ∧ scL q + 8 ≤ putL q ∧ putL q + 4 < 1804 ∧ 1324 < scL q ∧ scL q + 8 < 1804 := by decide

/-- A copy's bytes lie in its buffer. -/
theorem pairs_fst {o X Y Z : Nat} (h : l ∈ (outPairs k c o X Y Z).map (·.1)) : ∃ p, l = sm c p ∧ o ≤ p ∧ p < o + 8192 := by
  unfold outPairs at h
  simp only [List.mem_map, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨u, hu, l', -, rfl⟩, rfl⟩ := h
  refine ⟨_, rfl, by omega, ?_⟩
  have h1 : u / 64 * 64 + u / 2 % 32 * 2 + u % 2 < 2 ^ 13 := by omega
  have := Nat.xor_lt_two_pow (n := 13) h1 (show (u / 64 * 64 + u / 2 % 32 * 2 + u % 2) / 128 % 4 * 16 < 2 ^ 13 by omega)
  exact Nat.add_lt_add_left this o
theorem pairs_snd {o X Y Z : Nat} (h : l ∈ (outPairs k c o X Y Z).map (·.2)) : ∃ u < 8192, Arr.out.at k X Y Z (u / 64) (u / 2 % 32) (u % 2) = some l := by
  unfold outPairs at h
  simp only [List.mem_map, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨u, hu, l', h, rfl⟩, rfl⟩ := h
  exact ⟨u, hu, h⟩

/-! ## The uses of a buffer -/

/-- Event `e` is, for quarter `q` of square `v`, a use of byte `p` of block `c`: 0 a thread's store, 1 a copy's read. -/
inductive Buf (W : World k d E) (c p v q : Nat) : Nat → E → Prop
  | put {t : Thread k} {i x own j n v0 e} (D : W.Do t i x 0 (.acc ⟨by_ t.1 (putAt (seat t) q j + 4 * n) 4, .write .weak v0⟩) e) (hx : x.act = .put (putAt (seat t) q j) q j own) (hc : t.1.val = c) (hw : 4 ≤ wp t) (hv : v < W.sq (World.clu t))
      (hj : j < 4) (hn : n < 4) (hp : On v (putL q + j) x) (hb : putAt (seat t) q j + 4 * n ≤ p ∧ p < putAt (seat t) q j + 4 * n + 4) : Buf W c p v q 0 e
  | copy {t : Thread k} {i x X Y Z i0 v0 e} (D : W.Do t i x 0 (.issue .bulkGroup) i0) (hx : x.act = .store q X Y Z) (he : W.H.ev e = .unit i0 ⟨(outPairs k t.1 (bufAt q) X Y Z).map (·.1), .read .weak (.feed .src) v0⟩) (hc : t.1.val = c) (hw : wp t = 4) (hv : v < W.sq (World.clu t))
      (hp : On v (cpL q) x) (hb : sm c p ∈ (outPairs k t.1 (bufAt q) X Y Z).map (·.1)) : Buf W c p v q 1 e

theorem buf_of (R : W.Right) (hp : 512 ≤ p ∧ p < 33280) (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) : ∃ v q κ, q < 4 ∧ Buf W c p v q κ e := by
  have fpo {r j fp op} {t : Thread k} (h : W.H.ev e = .own t r j (.acc ⟨fp, op⟩)) : sm c p ∈ fp := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl
  have fpu {i0 fp op} (h : W.H.ev e = .unit i0 ⟨fp, op⟩) : sm c p ∈ fp := by simpa [Exec.In, Exec.fp, h] using hl
  cases use R (.inl ⟨c, p, hp.1, by omega, rfl⟩) hi hl with
  | put D ha hn =>
    have S := stands (R.mem D).1
    unfold Stands at S; rw [ha] at S
    obtain ⟨hw, -, hq, hj, rfl, v, hv, h1, h2, h3⟩ := S
    obtain ⟨h4, h5⟩ := sm_mem.1 (fpo D.ev)
    exact ⟨v, _, 0, hq, .put D ha h4.symm hw hv hj hn ⟨h1, h2, h3⟩ h5⟩
  | stage D ha => obtain ⟨-, h, -⟩ := sm_mem.1 (fpo D.ev); unfold scaleAt at h; omega
  | cols D ha hn => obtain ⟨-, h, -⟩ := sm_mem.1 (fpo D.ev); unfold scaleAt at h; omega
  | read _ h => rcases h with ⟨_, h⟩ | h; exacts [(par_ne h.symm).elim, (given_sm h rfl).elim]
  | src _ h => exact (given_sm h rfl).elim
  | @buf t i x q X Y Z i0 v0 D ha he =>
    have S := stands (R.mem D).1
    unfold Stands at S; rw [ha] at S
    obtain ⟨hw, -, hq, v, hv, h1, h2, h3, -⟩ := S
    obtain ⟨_, h4, -⟩ := pairs_fst (fpu he)
    exact ⟨v, q, 1, hq, .copy D ha he (sm_inj h4).1.symm hw hv ⟨h1, h2, h3⟩ (fpu he)⟩
  | out D ha he =>
    obtain ⟨_, -, h⟩ := pairs_snd (fpu he)
    unfold Arr.at at h; split at h
    · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; rw [sm_eq] at h; cases h
    · cases h

theorem Buf.quarter {κ : Nat} (h : Buf W c p v q κ e) : bufAt q ≤ p ∧ p < bufAt q + 8192 := by
  cases h with
  | @put t _ _ _ _ _ _ _ _ _ _ _ _ hj hn _ hb => have := putAt_range (q := q) (seat_lt W t) hj hn; omega
  | copy _ _ _ _ _ _ _ hb => obtain ⟨_, h, h1⟩ := pairs_fst hb; rw [(sm_inj h).2]; exact h1

theorem Buf.data {κ : Nat} (h : Buf W c p v q κ e) : W.H.Data e ∧ (W.H.Writes e → κ = 0 ∧ ∃ n, W.H.wv e = .num n) ∧ (W.H.Reads e → κ = 1) ∧ W.H.In e (sm c p) ∧ Lc W.H c e := by
  cases h with
  | put D _ hc _ _ _ _ _ hb => exact ⟨.write D.ev, fun _ => ⟨rfl, _, by simp [Exec.wv, acc?, D.ev]; rfl⟩, by simp [Exec.Reads, acc?, D.ev, Op.reads], by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using mem_by.2 ⟨p, by rw [hc], hb⟩, hc ▸ lc_own D rfl (by decide) (by simp)⟩
  | copy D _ he hc _ _ _ hb =>
    exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], fun _ => rfl, by simpa only [Exec.In, Exec.fp, he] using hb,
      hc ▸ lc_unit D.ev rfl he (List.ne_nil_of_mem hb) (fun l hl => by obtain ⟨p, h, -⟩ := pairs_fst hl; exact ⟨p, h⟩) ⟨rfl, by simp [Op.operand?]⟩⟩

theorem sq_eq (W : World k d E) (h : t.1 = u.1) : W.sq (World.clu t) = W.sq (World.clu u) := by unfold World.clu; rw [h]

/-- The fence of quarter `q` of square `v` lies between what its thread did before it and the meeting behind it. -/
theorem fenced (R : W.Right) {v2 : Val} (hq : q < 4) (hw : 4 ≤ wp t) (hv : v < W.sq (World.clu t)) (D2 : W.Do t i x 2 (barA t.1 v2) a) (hx : On v (barL q) x) :
    ∃ i' x' f, On v (putL q + 4) x' ∧ W.Do t i' x' 0 (.fence (.proxy (.sp .shared))) f ∧ W.H.BasePath f a := by
  obtain ⟨-, ⟨z, hz, hs⟩, -⟩ := in_quarter W t hv hw hq
  obtain ⟨i', r, hi, o⟩ := before R D2 hz hs.2.2.2.2 (hs.on.lt hx (.inr ⟨rfl, (lines q hq).1⟩))
  obtain ⟨f, Df⟩ := over_one o (.inl ⟨_, hs.2.2.2.1, rfl⟩)
  exact ⟨i', z, f, hs.on, Df, W.path Df.ev D2.ev (.inl hi)⟩

/-- **The earlier of two uses of a buffer's byte is caused before the later.** -/
theorem Buf.lt {κ κ' : Nat} (R : W.Right) (hq : q < 4) (h : Buf W c p v q κ a) (h' : Buf W c p v' q κ' b) (ne : a ≠ b) (hlt : v < v' ∨ v = v' ∧ κ = 0 ∧ κ' = 1) (hk : κ = 0 ∨ κ' = 0) : W.H.Cause a b := by
  have la := h.data.2.2.2.2; have lb := h'.data.2.2.2.2
  obtain ⟨n1, n2, -⟩ := lines q hq
  cases h with
  | @put t i x own j n v0 _ D hx hc hw hv hj hn hp hb =>
    cases h' with
    | @put t' i' x' own' j' n' v0' _ D' hx' hc' hw' hv' hj' hn' hp' hb' =>
      obtain ⟨h1, rfl, rfl⟩ := putAt_inj (seat_lt W t) (seat_lt W t') hj hj' hn hn' hb hb'
      obtain rfl := seat_ext (Fin.ext (hc.trans hc'.symm)) hw hw' h1
      exact W.ha.base_cause (W.path D.ev D'.ev (.inl ((R.order D D').2 (hp.lt hp' (by omega))))) (proxy_own D.ev) (proxy_own D'.ev)
    | @copy u i' x' X Y Z i0 v0' _ D' hx' he hc' hw' hv' hp' hb' =>
      have htu : t.1 = u.1 := Fin.ext (hc.trans hc'.symm)
      obtain ⟨-, -, ⟨z, hz, hs⟩, -⟩ := in_quarter W u (v := v) (q := q) (by rw [← sq_eq W htu]; exact hv) (by omega) hq
      obtain ⟨i2, x2, v2, m, h1, h2, h3, D2, hpa⟩ := heard R D' htu hw (by omega) hz hs.2.2.2.1 (hs.on.lt hp' (by omega))
      obtain ⟨i3, x3, f, h4, Df, hpf⟩ := fenced R hq hw hv D2 ⟨h1.trans hs.1, h2.trans hs.2.1, h3.trans hs.2.2.1⟩
      have hlt : x.lt x3 := hp.lt h4 (.inr ⟨rfl, by omega⟩)
      have hie : W.H.IssueEdge i0 b := ⟨by simp [Exec.obj, acc?, he, Op.obj], by simp [issueOf, he]⟩
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hc) (W.path D.ev Df.ev (.inl ((R.order D Df).2 hlt))).reach ((hpf.trans hpa).trans hie.base)
  | @copy t i x X Y Z i0 v0 _ D hx he hc hw hv hp hb =>
    cases h' with
    | copy => omega
    | @put u i' x' own' j' n' v0' _ D' hx' hc' hw' hv' hj' hn' hp' hb' =>
      have htu : t.1 = u.1 := Fin.ext (hc.trans hc'.symm)
      have hsq := sq_eq W htu
      obtain ⟨v1, q1, v2, q2, hq1, hq2, l1, l2, o1, o2, o3⟩ := next (v := v) (v' := v') hq (by omega)
      obtain ⟨-, -, ⟨z, hz, hs⟩, -⟩ := in_quarter W u (v := v2) (q := q2) (by omega) hw' hq2
      obtain ⟨i2, x2, w2, m, h1, h2, h3, D2, hpa⟩ := heard R D' htu (by omega) hw' hz hs.2.2.2.1 (hs.on.lt hp' (by omega))
      obtain ⟨i3, x3, f, h4, Df, hpf⟩ := fenced R hq2 (by omega) (by omega) D2 ⟨h1.trans hs.1, h2.trans hs.2.1, h3.trans hs.2.2.1⟩
      -- the next copy's commit and wait, and this copy's commit
      obtain ⟨-, ⟨zc, hzc, hsc⟩, ⟨zs, hzs, hss⟩⟩ := (in_quarter W t (v := v1) (q := q1) (by omega) (by omega) hq1).2.2.2 hw
      obtain ⟨-, ⟨z1, hz1, hs1⟩, -⟩ := (in_quarter W t (v := v) (q := q) hv (by omega) hq).2.2.2 hw
      obtain ⟨js, _, ls, os⟩ := before R Df hzs hss.2.2.2.2 (hss.on.lt h4 o2)
      obtain ⟨s, Ds⟩ := over_one os (.inr (.inr ⟨hss.2.2.2.1, rfl⟩))
      obtain ⟨jc, _, lc, oc⟩ := before R Ds hzc hsc.2.2.2.2 (hsc.on.lt hss.on (.inr ⟨rfl, by omega⟩))
      obtain ⟨c2, Dc⟩ := over_one oc (.inr (.inl ⟨hsc.2.2.2.1, rfl⟩))
      obtain ⟨j1, _, lc1, o1'⟩ := before R Dc hz1 hs1.2.2.2.2 (hs1.on.lt hsc.on o1)
      obtain ⟨c1, D1⟩ := over_one o1' (.inr (.inl ⟨hs1.2.2.2.1, rfl⟩))
      have hcb : W.H.CompletedBy a s := by
        refine ⟨by simp [Exec.obj, acc?, he, Op.obj], .inr ⟨i0, .bulkGroup, ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩, ?_⟩⟩
        simp only [TrackedByArm, Ds.ev]
        exact ⟨.inl trivial, ⟨c1, W.po D.ev D1.ev (.inl ((R.order D D1).2 (hp.lt hs1.on (.inr ⟨rfl, by omega⟩)))), ⟨_, _, _, D1.ev⟩, c2, W.po D1.ev Dc.ev (.inl lc1), ⟨_, _, _, Dc.ev⟩, W.po Dc.ev Ds.ev (.inl lc)⟩, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
      exact la.cross lb ne Df.ev ((W.cta_own Df.ev).trans hc) (hcb.reach.path (W.path Ds.ev Df.ev (.inl ls))) (hpf.trans hpa)

theorem by_inj {c c' o o' n : Nat} (hn : 0 < n) (h : by_ c o n = by_ c' o' n) : o = o' := by
  have h1 : sm c o ∈ by_ c' o' n := by rw [← h]; exact mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
  have h2 : sm c' o' ∈ by_ c o n := by rw [h]; exact mem_by.2 ⟨o', rfl, le_rfl, by omega⟩
  have a := sm_mem.1 h1; have b := sm_mem.1 h2; omega

/-- The stores of one entry, by their number. -/
theorem put_rec {r : Rec} {o q j : Nat} {own : Bool} (h : W.Rcd t i x r) (hx : x.act = .put o q j own) :
    (∀ m < 4, ∃ v : Nat, (r.own[0]?).bind (·[m]?) = some (.acc ⟨by_ t.1 (o + 4 * m) 4, .write .weak v⟩)) ∧ ∀ m n v : Nat, (r.own[0]?).bind (·[m]?) = some (.acc ⟨by_ t.1 (o + 4 * n) 4, .write .weak v⟩) → m = n := by
  obtain ⟨_, hd⟩ := h.did
  rw [hx] at hd
  generalize W.told t i = s at hd; generalize W.told t (i + 1) = s' at hd
  cases hd with
  | bad hs => cases hs
  | loose _ ha => simp at ha
  | put hl =>
    rename_i vs _ _
    refine ⟨fun m hm => ⟨vs[m]'(by omega), ?_⟩, fun m n v h => ?_⟩
    · have h1 : ((List.range 4).zip vs)[m]? = some (m, vs[m]'(by omega)) := List.getElem?_zip_eq_some.2 ⟨List.getElem?_range hm, List.getElem?_eq_getElem (by omega)⟩
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, h1, Option.map_some]
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨⟨m', w⟩, h1, h2⟩ := h
    have h3 := (List.getElem?_zip_eq_some.1 h1).1
    obtain ⟨_, h3⟩ := List.getElem?_eq_some_iff.1 h3
    simp only [List.getElem_range] at h3; subst h3
    simp only [Ev.acc.injEq, Access.mk.injEq] at h2
    have := by_inj (by decide) h2.1; omega

theorem Buf.inj (R : W.Right) (h : Buf W c p v q 0 a) (h' : Buf W c p v q 0 b) : a = b := by
  cases h with
  | @put t i x own j n v0 _ D hx hc hw hv hj hn hp hb =>
    cases h' with
    | @put t' i' x' own' j' n' v0' _ D' hx' hc' hw' hv' hj' hn' hp' hb' =>
      obtain ⟨h1, rfl, rfl⟩ := putAt_inj (seat_lt W t) (seat_lt W t') hj hj' hn hn' hb hb'
      obtain rfl := seat_ext (Fin.ext (hc.trans hc'.symm)) hw hw' h1
      obtain ⟨rfl, rfl⟩ := R.once D D' ⟨hp.1.trans hp'.1.symm, hp.2.1.trans hp'.2.1.symm, hp.2.2.trans hp'.2.2.symm⟩
      obtain ⟨r, _, hr, -⟩ := D.rcd R fun _ => by_meet
      obtain ⟨n1, n2, e1, e2, e3⟩ := W.number hr.rec_ D.ev D'.ev
      have hr0 := (put_rec hr hx).2
      exact e3 ((hr0 _ _ _ e1).trans (hr0 _ _ _ e2).symm)

theorem thread_at (W : World k d E) {u : Thread k} {s : Nat} (hs : s < 128) : ∃ t : Thread k, t.1 = u.1 ∧ 4 ≤ wp t ∧ seat t = s := by
  have h1 : (128 + s) / 32 - 4 = s / 32 := by omega
  refine ⟨(u.1, ⟨128 + s, by rw [W.set.nthreads]; omega⟩), rfl, ?_, ?_⟩
  · change 4 ≤ (128 + s) / 32; omega
  · change 32 * ((128 + s) / 32 - 4) + (128 + s) % 32 = s; omega

/-- **What a copy reads has been stored in its square.** -/
theorem Buf.source (R : W.Right) (hq : q < 4) (h : Buf W c p v q 1 e) : ∃ a, Buf W c p v q 0 a := by
  have hr := h.quarter
  cases h with
  | @copy u i x X Y Z i0 v0 _ D hx he hc hw hv hp hb =>
    obtain ⟨s, hs, j, hj, n, hn, h1, h2⟩ := putAt_onto hr
    obtain ⟨t, htu, hwt, rfl⟩ := thread_at W (u := u) hs
    obtain ⟨-, -, ⟨z, hz, hsz⟩, -⟩ := in_quarter W u hv (by omega) hq
    obtain ⟨i2, x2, v2, m, g1, g2, g3, D2, -⟩ := heard R D htu hwt (by omega) hz hsz.2.2.2.1 (hsz.on.lt hp (.inr ⟨rfl, (lines q hq).2.1⟩))
    have hvt : v < W.sq (World.clu t) := by rw [sq_eq W htu]; exact hv
    obtain ⟨own, y, hy, hsy⟩ := (in_quarter W t hvt hwt hq).1 j hj
    obtain ⟨i3, r, -, o⟩ := before R D2 hy hsy.2.2.2.2 (hsy.on.lt ⟨g1.trans hsz.1, g2.trans hsz.2.1, g3.trans hsz.2.2.1⟩ (.inr ⟨rfl, by have := (lines q hq).1; omega⟩))
    obtain ⟨w, hw'⟩ := (put_rec o.toRcd hsy.2.2.2.1).1 n hn
    obtain ⟨a, ha⟩ := o.all hw'
    exact ⟨a, .put ⟨o.tag, ha⟩ hsy.2.2.2.1 ((congrArg Fin.val htu).trans hc) hwt hvt hj hn hsy.on ⟨h1, h2⟩⟩

/-- The store buffers. -/
theorem _root_.Lachesis.GemmListener.held_buffers (R : W.Right) (_ : c < k.nctas) (hp : 512 ≤ p ∧ p < 33280) : Held W.H (sm c p) W.Done := by
  have hq {v q v' q' κ κ' : Nat} {a b : E} (h : Buf W c p v q κ a) (h' : Buf W c p v' q' κ' b) : q = q' := by have := h.quarter; have := h'.quarter; unfold bufAt at *; omega
  refine held_plain (T := fun e => ∃ v q κ, q < 4 ∧ Buf W c p v q κ e) W.ha (fun hi _ hl => buf_of R hp hi hl) (fun hi hl => ?_) (fun ⟨_, _, _, _, h⟩ => h.data.1) (fun ⟨_, _, _, _, h⟩ hw => (h.data.2.1 hw).2) ?_ ?_
  · rw [W.init_sm hi hl]; rfl
  · rintro a b ⟨v, q, κ, h4, h⟩ ⟨v', q', κ', -, h'⟩ hw hne -
    obtain rfl := hq h h'
    obtain rfl := (h.data.2.1 hw).1
    rcases Nat.lt_trichotomy v v' with hlt | rfl | hlt
    · exact .inl (h.lt R h4 h' hne (.inl hlt) (.inl rfl))
    · by_cases hκ : κ' = 0
      · subst hκ; exact (hne (h.inj R h')).elim
      · obtain rfl : κ' = 1 := by cases h' <;> simp at hκ ⊢
        exact .inl (h.lt R h4 h' hne (.inr ⟨rfl, rfl, rfl⟩) (.inl rfl))
    · exact .inr (.inl (h'.lt R h4 h hne.symm (.inl hlt) (.inr rfl)))
  · rintro e ⟨v, q, κ, h4, h⟩ hr
    obtain rfl := h.data.2.2.1 hr
    obtain ⟨a, ha⟩ := h.source R h4
    have hne : a ≠ e := by rintro rfl; cases ha with | put D => cases h with | copy _ _ he => rw [D.ev] at he; cases he
    exact .inr ⟨a, ⟨v, q, 0, h4, ha⟩, by cases ha with | put D => simp [Exec.Writes, acc?, D.ev, Op.writes], ha.data.2.2.2.1, hne, ha.lt R h4 h hne (.inr ⟨rfl, rfl, rfl⟩) (.inl rfl)⟩

end Lachesis.GemmListener.Quarter
