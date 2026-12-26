import Kernels.GemmListener.BuildUse

/-! # A request is made once, and heard by all who wait for it

The slot's words count: a reader of round `m` has behind it the signals of the requests up to its own, each once; and the lane that asks in round `m` has behind it all readers' returns of the rounds before.
-/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

/-- The asking warp has the same meetings whatever it was told, if it goes as far. -/
theorem meets_asking {c l l' W V V' : Nat} {a a' : Nat → Nat} {x : Entry} (hr : rk k c = 0) (hV : V ≤ V') (hx : x ∈ acts k c 1 l W a V) (hs : x.act.isMeet = true) : x ∈ acts k c 1 l' W a' V' := by
  by_cases hv : x.v = 0
  · exact same_open hx hv hs
  have one (v l l' : Nat) (h : x ∈ asking 1 l v) : x ∈ asking 1 l' v := by
    unfold asking at h ⊢
    simp only [List.mem_append] at h ⊢
    rcases h with ((h | h) | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> cases hs
    · split at h
      · obtain rfl := List.mem_singleton.1 h; cases hs
      · cases h
    · exact .inl (.inr h)
    · exact .inr h
  have vis (l W a v) : visit k c 1 l W a v = asking 1 l v := by unfold visit; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, hr⟩]
  rcases parts hx with h | h | ⟨v, hv', h⟩ | h
  · have := (run_opening k c 1 l W).at h; unfold Spot.le at this; dsimp only at this; omega
  · cases h
  · exact of_visit (Nat.lt_of_lt_of_le hv' hV) (vis .. ▸ one v l l' (vis .. ▸ h))
  · unfold closing at h; dsimp only at h
    rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, hr⟩] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> cases hs

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {t u : Thread k} {i i' j n c o L s m v : Nat} {x y : Entry} {r : Rec} {e e' f i0 : E} {p : Reader}
include V hh

theorem same_asking (T : Track k d runs st a N) : Same T H fun c w => w = 1 ∧ rk k c = 0 := same_of V hh fun {u u'} hu hc hw x y hx hy h1 h2 hm => by
  obtain ⟨hu, hr⟩ := hu
  have hu' : wp u' = 1 := hw.symm.trans hu
  unfold plan el at hx hy
  rw [hu] at hx; rw [hu', ← hc] at hy
  exact meet_uniq (meets_asking (l' := 0) (a' := a u) (V' := max (N u) (N u')) hr (le_max_left _ _) hx h1) (meets_asking hr (le_max_right _ _) hy h2) h1 h2 hm

/-- The lane that asks is the one elected. -/
theorem ask_lane (ht : T.tag t i = some (askE v)) (hf : Nears runs H t i) : wp t = 1 ∧ rk k t.1 = 0 ∧ v < N t ∧ ln t = chosen k t.1 1 := by
  obtain ⟨hw, hr, v', hv, h⟩ : wp t = 1 ∧ rk k t.1 = 0 ∧ ∃ v' < N t, askE v = askE v' := only (Track.mem ht)
  obtain rfl : v = v' := by simpa [askE] using congrArg Entry.v h
  have := lead_at V hh (same_asking V hh T) ht hf (.inr ⟨hw, hr⟩) rfl
  unfold el at this; rw [hw] at this; exact ⟨hw, hr, hv, this⟩
theorem ask_same (hc : t.1.val = u.1.val) (ht : T.tag t i = some (askE v)) (hf : Nears runs H t i) (ht' : T.tag u i' = some (askE v)) (hf' : Nears runs H u i') : t = u ∧ i = i' := by
  obtain ⟨h1, -, -, h2⟩ := ask_lane V hh ht hf
  obtain ⟨h1', -, -, h2'⟩ := ask_lane V hh ht' hf'
  obtain rfl := thread_ext hc (h1.trans h1'.symm) (by rw [h2, h2', hc])
  exact ⟨rfl, Track.tag_eq V ht ht'⟩

omit hh in
/-- What a request's unit does, by names. -/
theorem ask_unit {name : E → Name (Thread k) Loc} (hn : ∀ e, (k.prog d).evAt runs (name e) = some ((H.ev e).mapE name)) {b : Access Loc E .unit} {y : Ev Loc} (ht : T.tag t i = some (askE v)) (hi : H.ev i0 = .own t (t, i) 0 y) (he : H.ev e = .unit i0 b) :
    ∃ r < 4, ∃ n n', y = .issue (.tryCancel n) ∧ name i0 = .own t i 0 r ∧ name e = .unit t i r n' ∧
      (n' = 0 ∧ b = ⟨by_ (bl k t.1 r) (respAt (v % 2)) 16, .write .weak n⟩ ∨ n' = 1 ∧ ∃ z, b = .signal (mb (bl k t.1 r) (ansAt (v % 2))) (.mb 0 (-16)) z) := by
  obtain ⟨t', i', u, m, r, b0, h1, hr, hb, h4, h5⟩ := Prog.unit_name hn he
  obtain ⟨_, _, h2, h3, h6⟩ := Prog.own_name hn hi
  rw [h4] at h3; cases h3; cases h2
  obtain ⟨n, z, rfl⟩ := Track.ask_rec ht hr rfl
  have hu : u < 4 := by
    by_contra hn
    simp [List.getElem?_eq_none (show (List.range 4).length ≤ u by simpa using hn)] at hb
  have hy : y = .issue (.tryCancel n) := by
    simp only [ownAt, hr, Option.bind_some, List.getElem?_cons_zero, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at h6
    exact h6.symm
  refine ⟨u, hu, n, m, hy, h4, h1, ?_⟩
  simp only [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.bind_some] at hb
  obtain ⟨fp, op⟩ := b
  simp only [Access.mk.injEq] at h5
  obtain ⟨hf, ho⟩ := h5
  rcases m with _ | _ | m <;> simp at hb <;> subst hb
  · refine .inl ⟨rfl, ?_⟩; simp only at hf ho; subst hf
    cases op <;> simp [Op.mapR] at ho
    obtain ⟨rfl, rfl⟩ := ho; rfl
  · refine .inr ⟨rfl, ?_⟩; simp only [Access.signal] at hf ho; subst hf
    cases op <;> simp [Op.mapR] at ho
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ho; exact ⟨_, rfl⟩

omit V hh in
theorem mb_block {c c' o o' : Nat} (h : mb c o = mb c' o') : c = c' := by
  obtain ⟨_, h, -⟩ := mem_by.1 (h ▸ mem_by.2 ⟨o, rfl, le_rfl, by omega⟩ : sm c o ∈ mb c' o')
  exact (sm_inj h).1
/-- A request signals once in each block. -/
theorem sig_one {r : Nat} (hL : L < k.nctas) (hr : r < 4) (hs : s < 2) (h : SigP H T L s r m e) (h' : SigP H T L s r m e') : e = e' := by
  obtain ⟨u, i, n, i0, v, hu, -, ht, hi, he⟩ := h
  obtain ⟨u', i', n', i0', v', hu', -, ht', hi', he'⟩ := h'
  obtain ⟨rfl, rfl⟩ := ask_same V hh (hu.trans hu'.symm) ht (.of hi) ht' (.of hi')
  obtain ⟨name, inj, -, hn, -⟩ := id V.he
  obtain ⟨r1, h1, _, _, -, -, h2, h3⟩ := ask_unit V hn ht hi he
  obtain ⟨r2, h1', _, _, -, -, h2', h3'⟩ := ask_unit V hn ht' hi' he'
  have key {r1 : Nat} {v z : Val} (h1 : r1 < 4) (h : (Access.signal (mb (bl k L r) (ansAt s)) (.mb 0 (-16)) v : Access Loc E .unit) = .signal (mb (bl k u.1 r1) (ansAt ((2 * m + s) % 2))) (.mb 0 (-16)) z) : r1 = r := by
    have := mb_block (congrArg Access.fp h :)
    rw [hu] at this
    rw [← V.set.rk_bl hL h1, ← this, V.set.rk_bl hL hr]
  rcases h3 with ⟨-, h3⟩ | ⟨rfl, _, h3⟩; · simp [Access.signal] at h3
  rcases h3' with ⟨-, h3'⟩ | ⟨rfl, _, h3'⟩; · simp [Access.signal] at h3'
  obtain rfl := key h1 h3
  obtain rfl := key h1' h3'
  exact inj (h2.trans h2'.symm)
omit hh in
theorem got_one {q q' : E} (hs : s < 2) (h : GotP H T L s p m q) (h' : GotP H T L s p m q') : q = q' := by
  obtain ⟨u, i, z, hu, ht, he⟩ := h
  obtain ⟨u', i', z', hu', ht', he'⟩ := h'
  obtain rfl := hu.eq hu'
  obtain rfl := Track.tag_eq V ht ht'
  exact wait_one V ht (got_act hs) he he'

/-- Before a request's signal its lane has waited for the slot. -/
theorem sig_ask {r : Nat} (hrk : rk k L = 0) (hs : s < 2) (h : SigP H T L s r m e) : ∃ l q, AskP H T L s l m q ∧ l.val = chosen k L 1 ∧ H.Before q e := by
  obtain ⟨u, i, n, i0, v, hu, hw, ht, hi, he⟩ := h
  obtain ⟨-, -, hv, hl⟩ := ask_lane V hh ht (.of hi)
  obtain ⟨i', hi', ht'⟩ := Track.Came.all V (.inl ht) (asks_on V hw (hu ▸ hrk) hv).1 (.inr ⟨rfl, .inr ⟨rfl, show 713 < 730 by decide⟩⟩) rfl
  obtain ⟨z', q', hq⟩ := wait_ev V ht' (ask_act hs) (.of hi) hi'
  refine ⟨⟨ln u, Nat.mod_lt _ (by decide)⟩, q', ⟨u, i', z', hu, hw, rfl, hv, ht', hu ▸ hq⟩, by rw [← hu]; exact hl, (before_wait V hq rfl hi (.inl hi') (.inr ⟨.inr (.inr (.inl ⟨e, by simp [issueOf, he]⟩)), .inl fun h => ?_⟩)).trans (.single (.inl (.inr (.inl (by simp [issueOf, he])))))⟩
  simp [WriteOnly, Exec.Writes, acc?, hi] at h

variable (T) (hL : L < k.nctas) (hL0 : bl k L 0 = L) (hs : s < 2) {zb : E} (hb : Zeroed T H L (backAt s) 928 zb) {zr : Reader → E} (hr : ∀ p : Reader, Zeroed T H (bl k L p.1.1) (ansAt s) 1 (zr p))
include hL hL0 hs hb hr

/-- **Who waits for a request has heard it.** -/
theorem got_sig {q : E} (hq : GotP H T L s p m q) : ∃ b, SigP H T L s p.1.1 m b ∧ H.Before b q ∧ Ring.Chain H b q := by
  classical
  have hrk : rk k L = 0 := by have := V.set.rk_bl hL (r := 0) (by decide); rwa [hL0] at this
  let S := slot V hh T hL hL0 hs hb hr
  obtain ⟨h1, h2, -⟩ := S.got_wait hq
  have hf := (S.ans p).floor V.ha (finite V) le_rfl (w := S.got p) S.got_wait hq
  obtain ⟨B, hB, hc⟩ := (S.ans p).paid V.ha (finite V) h1 fun b hb => (ans_upd V hh p.1.1.isLt hL hL0 hs (hr p) hb).imp And.left And.left
  have ex b (hb : b ∈ B) : ∃ m', SigP H T L s p.1.1 m' b := by
    obtain ⟨h3, h4, -⟩ := hB b hb
    rcases ans_upd V hh p.1.1.isLt hL hL0 hs (hr p) h3 with ⟨h5, -⟩ | ⟨-, h5⟩
    · rw [h4] at h5; cases h5
    · exact h5
  choose! g hg using ex
  have sub : B.image g ⊆ Finset.range (m + 1) := fun m' hm => by
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_range]
    by_contra hn
    obtain ⟨l, q1, h3, -, h4⟩ := sig_ask V hh hrk hs (hg b hb')
    obtain ⟨b1, h5, h6⟩ := S.late V.ha (finite V) (m := m) (m' := g b) (by omega) (.inl ⟨l, h3⟩) p
    obtain ⟨q2, h7, h8⟩ := ret_got V hL hs h5
    obtain rfl := got_one V hs hq h7
    exact V.ha.noThinAir _ (((h8.trans h6).trans h4).trans (hB b hb').2.2.1)
  have card : (B.image g).card = B.card := Finset.card_image_of_injOn fun b hb b' hb' h => sig_one V hh hL p.1.1.isLt hs (hg b hb) (h ▸ hg b' hb')
  have := Finset.eq_of_subset_of_card_le sub (by rw [card, Finset.card_range]; exact hf.trans (by simpa using hc))
  have hm : m ∈ B.image g := by rw [this]; simp
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hm
  exact ⟨b, hg b hb', (hB b hb').2.2.1, (hB b hb').2.2.2 h2⟩

/-- **The lane that asks again has heard every reader's return.** -/
theorem ask_ret {q : E} {l : Fin 32} {m' : Nat} (hq : AskP H T L s l m q) (hl : l.val = chosen k L 1) (hm : m' < m) (p : Reader) : ∃ b, RetP H T L s p m' b ∧ Ring.Chain H b q := by
  classical
  have hrk : rk k L = 0 := by have := V.set.rk_bl hL (r := 0) (by decide); rwa [hL0] at this
  let S := slot V hh T hL hL0 hs hb hr
  obtain ⟨h1, h2, -⟩ := S.ask_wait hq
  have hf := S.back.floor V.ha (finite V) (Nat.zero_le _) (w := S.ask l) S.ask_wait hq
  obtain ⟨B, hB, hc⟩ := S.back.came_chain V.ha (finite V) h1 fun h hn => (S.ret_all h hn).1
  have ex b (hb' : b ∈ B) : ∃ g : Reader × Nat, RetP H T L s g.1 g.2 b := by
    obtain ⟨-, p, m, h⟩ := S.ret_all (hB b hb').1 (hB b hb').2.1; exact ⟨(p, m), h⟩
  have : Nonempty (Reader × Nat) := ⟨(p, 0)⟩
  choose! g hg using ex
  have sub : B.image g ⊆ Finset.univ ×ˢ Finset.range m := Finset.image_subset_iff.2 fun b hb' => by
    rw [Finset.mem_product, Finset.mem_range]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hn
    obtain ⟨q2, h3, h4⟩ := ret_got V hL hs (hg b hb')
    obtain ⟨q3, h5, h6⟩ : ∃ q3, GotP H T L s (g b).1 m q3 ∧ H.Before q3 b := by
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 hn) with h | h
      · obtain ⟨q3, h5, -, h6⟩ := got_prev V hL hs h3 h; exact ⟨q3, h5, h6.trans h4⟩
      · exact ⟨q2, h ▸ h3, h4⟩
    obtain ⟨b1, h7, h8, -⟩ := got_sig T V hh hL hL0 hs hb hr h5
    obtain ⟨l', q4, h9, h10, h11⟩ := sig_ask V hh hrk hs h7
    obtain rfl : l' = l := Fin.ext (h10.trans hl.symm)
    obtain rfl : q4 = q := by
      obtain ⟨u, i, z, hu, hw, hl, hv, ht, he⟩ := hq
      obtain ⟨u', i', z', hu', hw', hl', hv', ht', he'⟩ := h9
      obtain rfl := thread_ext (hu.trans hu'.symm) (hw.trans hw'.symm) (hl.trans hl'.symm)
      obtain rfl := Track.tag_eq V ht ht'
      exact wait_one V ht (ask_act hs) he' he
    exact V.ha.noThinAir _ (((h11.trans h8).trans h6).trans (hB b hb').2.2.1)
  have card : (B.image g).card = B.card := Finset.card_image_of_injOn fun b hb b' hb' h => S.ret_one (hg b hb) (h ▸ hg b' hb')
  have := Finset.eq_of_subset_of_card_le sub (by
    rw [card, Finset.card_product, Finset.card_range, Finset.card_univ, Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hf).trans hc)
  have hm : (p, m') ∈ B.image g := by
    rw [this, Finset.mem_product, Finset.mem_range]; exact ⟨Finset.mem_univ _, hm⟩
  obtain ⟨b, hb', h⟩ := Finset.mem_image.1 hm
  exact ⟨b, by have := hg b hb'; rwa [h] at this, (hB b hb').2.2.2 h2⟩
end
end Lachesis.GemmListener
