import Kernels.MegaMoeEightGpus.OthersC
import Kernels.MegaMoeEightGpus.CellsF
import Proofs.Kit.Launches

/-! # Nobody halts at the allocation -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j n : Nat} {a : Access Loc Empty .thread} {l : Loc}

theorem cmp_eq0 : (Cond.cmp .eq 8 false 0 false).eval (.num 0) = some true ∧ (Cond.cmp .ne 8 false 0 false).eval (.num 1) = some true ∧ (Cond.cmp .ne 8 false 0 false).eval (.num 0) = some false := by decide

namespace World
theorem not_init_last {w w' : W.E} {l : Loc} (h : W.LastW w l) (hw : W.H.Writes w') (hl : W.H.In w' l) (hi : ¬W.H.IsInit w') : ¬W.H.IsInit w := fun hi' =>
  h.2.2 w' hw hl (W.ha.wf.co_init w w' hi' hw ⟨l, h.2.1, hl⟩ fun e => by subst e; exact hi hi')
/-- Who waits at a byte is not answered by its last write. -/
theorem Halts.byte (S : W.Stopped) {l : Loc} [hL : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l] {sm : Strength Rd} {c : Cond} {v : Val} (h : W.Halts t i j ⟨[l], .read sm (.wait c) v⟩) (h8 : (W.H.space l).bits = 8) {w : W.E} {n : Nat} (hw : W.LastW w l) (hf : W.H.fp w = [l]) (hv : W.H.wv w = .num n) (hn : n < 256) : c.eval (.num n) ≠ some true := by
  have key : ∀ w', W.LastW w' l → w' = w := fun w' h' => by
    by_contra hne
    rcases W.ha.wf.co_total w' w h'.1 hw.1 ⟨l, h'.2.1, hw.2.1⟩ hne with hc | hc
    · exact h'.2.2 w hw.1 hw.2.1 hc
    · exact hw.2.2 w' h'.1 h'.2.1 hc
  exact h.number S (fp := [l]) (map_lone fun l' h => by rw [List.mem_singleton.1 h]; exact hL) (fun l' h => by rw [List.mem_singleton.1 h]; exact h8) (by simp) hf hv (by simpa using hn) fun w' l' h1 h2 => by rw [List.mem_singleton] at h1; subst h1; exact key w' h2

theorem hand_init {w : W.E} {c : Nat} (hi : W.H.IsInit w) (hl : W.H.In w (k.own (.hand c))) : W.H.fp w = [k.own (.hand c)] ∧ W.H.wv w = .num 0 := by
  obtain ⟨l', z, hz⟩ := hi
  obtain rfl : k.own (.hand c) = l' := by simpa [Exec.In, Exec.fp, hz] using hl
  refine ⟨by simp [Exec.fp, hz], ?_⟩
  simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]
  show (((some k.κ.val).bind (k.S.launches[·]?)).elim _ _ : Val) = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
theorem give_is {w : W.E} {c x : Nat} {r : k.Th × Nat} (h : W.H.ev w = .own t r j (.acc (giveA k c x))) : W.H.fp w = [k.own (.hand c)] ∧ W.H.wv w = .num x ∧ W.H.Writes w ∧ W.H.In w (k.own (.hand c)) ∧ ¬W.H.IsInit w :=
  ⟨fp_own_lone h (by intro l hl; rw [List.mem_singleton.1 hl]; infer_instance), by simp [Exec.wv, h, Exec.acc?, Op.mapR], by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], (in_own h).2 (List.mem_singleton_self _), not_init_own h⟩

theorem read_one {r w : W.E} {c x : Nat} (h : W.H.rf w (k.own (.hand c)) r) (hr : W.H.fp r = [k.own (.hand c)]) (hw : W.H.fp w = [k.own (.hand c)]) (hv : W.H.wv w = .num x) (hx : x < 256) : W.H.rv r = .num x := by
  rw [← hv]
  refine W.ha.rv_eq (W.ha.wf.rf_wf _ _ _ h).2.1 (fun l hl => ?_) (hw.trans hr.symm) (.inr ⟨x, 8, hv, fun l hl => ?_, by rw [hr]; simpa using hx⟩)
  · have : l ∈ W.H.fp r := hl
    rw [hr] at this; rw [List.mem_singleton.1 this]; exact h
  · rw [hr] at hl; rw [List.mem_singleton.1 hl]; exact hand_bits W c

/-- What a first block's grant finds in the allocator before any other block has been there: room for all. -/
theorem no_grant (S : W.Stopped) {b : Nat} {v : Val} (h : W.Halts t i 2 (grantA k (ld t.1) b v)) (hpc : W.pc t i = 146) (h0 : ln t = 0) (hr0 : rk t = 0) : False := by
  have hw := warp146 h.lt h.past hpc
  have := h.obj S (v0 := .tmem [TmemState.init, TmemState.init]) rfl (l0 := k.own (.alloc (ld t.1) 2)) (by show _ ∈ [k.own (.alloc (ld t.1) 2)].map k.byte; rw [map_lone (by intro l hl; rw [List.mem_singleton.1 hl]; infer_instance)]; exact List.mem_singleton_self _) fun w l hl hl1 => by
    have hl : l ∈ [k.own (.alloc (ld t.1) 2)].map k.byte := hl
    rw [map_lone (by intro l hl; rw [List.mem_singleton.1 hl]; infer_instance), List.mem_singleton] at hl
    subst hl
    by_cases hi : W.H.IsInit w
    · obtain ⟨l', z, hz⟩ := hi
      obtain rfl : k.own (.alloc (ld t.1) 2) = l' := by simpa [Exec.In, Exec.fp, hz] using hl1.2.1
      simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]
      show (((some k.κ.val).bind (k.S.launches[·]?)).elim _ _ : Val) = _
      rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
    exfalso
    obtain ⟨t', i', j', e1, ⟨e2, e3, e4, rfl, ⟨_, _, e5, -⟩⟩ | ⟨e2, e3⟩⟩ := alloc_use hl1.2.1 hi
    · obtain rfl := lead_is (warp146 (in_runs e5) (past_of e5) e2) hw e3 h0 e1 (e4.trans hr0.symm)
      obtain rfl := once146 (in_runs e5) h.lt e2 hpc
      obtain ⟨-, -, rc, hr, -⟩ := h.wait (fun ⟨_, _, h⟩ => by cases h)
      obtain ⟨rc', rest, hr', hA, hown⟩ := alloc_at h.lt h.past hpc (.inr ⟨_, _, h, fun ⟨_, _, h⟩ => by cases h⟩)
      obtain ⟨m, hm⟩ := h.at_
      have hm := (own_of hr').1 hm
      cases hA with
      | lane _ hn => exact hn h0
      | odd _ _ _ _ hr1 => omega
      | even =>
        have h6 := hown 0 (by simp)
        rw [h6] at hm
        rcases m with _ | m <;> simp at hm
        exact h.absent hr' (by rw [h6]; simp [hm]) e5
    · obtain ⟨f, x, hf⟩ : ∃ j x, W.H.ev w = .own t' (t', i') j x := by rcases e3 with ⟨-, -, _, h⟩ | ⟨_, h⟩ <;> exact ⟨_, _, h⟩
      obtain ⟨a', b', iu, it, v, v', g1, g2, g3, g4, -⟩ := dawned hf (by rw [e2]; decide) (u := t) e1.symm
      have hlt : iu < (W.runs t).length := in_runs g4
      have h7 := lt277 h.lt hpc g2 hlt
      rcases h.last g4 with h8 | ⟨rfl, -⟩
      · omega
      · rw [hpc] at g2; cases g2
  revert this
  show ¬((Cond.room 16).eval (.tmem [TmemState.init, TmemState.init]) == some true) = false
  decide
/-- Two accesses of a pair's threads to its byte of the hand-over are atomic with each other. -/
theorem hand_strong {a b : W.E} {t u : Thread k} {r r' : k.Th × Nat} {j j' c : Nat} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨[k.own (.hand c)], x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨[k.own (.hand c)], y⟩)) (hx : x.scope? = some .cluster) (hy : y.scope? = some .cluster) (hc : ld t.1 = ld u.1) : W.H.AtomicWith a b := by
  refine .inl (.of_acc ha hb (.inr ⟨?_, ?_⟩) (by rintro v rfl; cases hx) (by rintro v rfl; cases hy))
  · simp [ScopeIncludes, scope?, acc?, ha, hx, clu_own ha, clu_own hb, hc]
  · simp [ScopeIncludes, scope?, acc?, hb, hy, clu_own ha, clu_own hb, hc]

/-- **The pair's first block has handed the place over**, and the second has taken it. -/
theorem handed (S : W.Stopped) (hw : wp t = 3) (h0 : ln t = 0) (hr0 : rk t = 0) (hw' : wp u = 3) (h0' : ln u = 0) (hr1 : rk u = 1) (hc : ld t.1 = ld u.1) :
    ∃ (i i' : Nat) (e e' : W.E) (j j' : Nat) (v v' : Val), 2 ≤ j ∧ 2 ≤ j' ∧ W.pc t i = 146 ∧ W.pc u i' = 146 ∧ W.H.ev e = .own t (t, i) j (.acc (lastA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v)) ∧ W.H.ev e' = .own u (u, i') j' (.acc (lastA (k.own (.meet u.1 (wp u) full (W.st u i').meets)) v')) ∧
      (∀ rc, (W.runs t)[i]? = some rc → rc.own[j]? = some [.acc (lastA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v)]) ∧ (∀ rc, (W.runs u)[i']? = some rc → rc.own[j']? = some [.acc (lastA (k.own (.meet u.1 (wp u) full (W.st u i').meets)) v')]) := by
  obtain ⟨i, rc, rest, N, hi, hp, hpc, hr, hA, hown, hev, hN⟩ := lead_at (come_146 S hw)
  obtain ⟨i', rc', rest', N', hi', hp', hpc', hr', hA', hown', hev', hN'⟩ := lead_at (come_146 S hw')
  obtain ⟨c, hcd⟩ : ∃ c, c = ld t.1 := ⟨_, rfl⟩
  cases hA with
  | lane v h => exact absurd h0 h
  | odd _ _ _ _ h => omega
  | even b v0 v2 v3 v4 v5 cs m _ _ hfit _ hcs hm =>
  cases hA' with
  | lane v h => exact absurd h0' h
  | even _ _ _ _ _ _ _ _ _ h => omega
  | odd w0 w1 w2 _ _ =>
  rw [← hc] at hev' hN' hown'
  rw [← hcd] at hev hN hown hev' hN' hown' hm
  have hand8 : (W.H.space (k.own (.hand c))).bits = 8 := hand_bits W c
  -- who writes the byte
  have giver : ∀ {w : W.E}, W.H.In w (k.own (.hand c)) → W.H.Writes w → W.H.IsInit w ∨ W.H.ev w = .own u (u, i') 4 (.acc (giveA k c 0)) ∨ ∃ b', W.H.ev w = .own t (t, i) 5 (.acc (giveA k c (b' + 1))) := fun {w} hl hw1 => by
    by_cases hiw : W.H.IsInit w
    · exact .inl hiw
    have rd {t' : k.Th} {r j o} (h : ∃ v, W.H.ev w = .own t' r j (.acc (handA k c o v))) : False := by
      obtain ⟨v, h⟩ := h; simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw1
    obtain ⟨t', i2, j2, g3, g5, g4, ⟨g6, ⟨-, h⟩ | ⟨rfl, g7⟩⟩ | ⟨g6, ⟨-, h⟩ | ⟨rfl, b', g7⟩⟩⟩ := hand_use hl hiw
    · exact (rd h).elim
    · obtain rfl := lead_is (warp146 (in_runs g7) (past_of g7) g3) hw' g4 h0' (by rw [g5, hcd, hc]) (g6.trans hr1.symm)
      obtain rfl := once146 (in_runs g7) hi' g3 hpc'
      exact .inr (.inl g7)
    · exact (rd h).elim
    · obtain rfl := lead_is (warp146 (in_runs g7) (past_of g7) g3) hw g4 h0 (by rw [g5, hcd]) (g6.trans hr0.symm)
      obtain rfl := once146 (in_runs g7) hi g3 hpc
      exact .inr (.inr ⟨b', g7⟩)
  -- the first block does not halt before it gives
  have hN3 : 3 < N := by
    rcases hN with hN | ⟨a, ha, hh, hno⟩
    · exact lt_of_lt_of_le (by simp) hN
    by_contra hlt
    have hb := hh.blocks
    rcases even_at hm ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨h6, -⟩
    · rw [hcd] at hh; exact no_grant S hh hpc h0 hr0
    · cases hb
    · obtain ⟨w, hw1⟩ := S.last_ (k.own (.hand c))
      have zero : W.H.fp w = [k.own (.hand c)] ∧ W.H.wv w = .num 0 := by
        rcases giver hw1.2.1 hw1.1 with h1 | h1 | ⟨b', h1⟩
        · exact hand_init h1 hw1.2.1
        · exact ⟨(give_is h1).1, (give_is h1).2.1⟩
        · rcases hh.last h1 with h2 | ⟨-, h2⟩ <;> omega
      exact hh.byte S hand8 hw1 zero.1 zero.2 (by decide) cmp_eq0.1
    · cases hb
    · omega
    · omega
    · omega
  -- so it has given, and the place is 0
  obtain ⟨g, hg⟩ := hev hN3 (q := 3) (by rcases hm with rfl | ⟨v, rfl⟩ <;> rfl)
  obtain ⟨g0, hg0⟩ := hev (show 0 < N by omega) (q := 0) (by rcases hm with rfl | ⟨v, rfl⟩ <;> rfl)
  have hb0 : b = 0 := by
    exact (grant_val hg0 hpc h0 hr0 hcd.symm hfit).1
  subst hb0
  have last1 : ∀ {w}, W.LastW w (k.own (.hand c)) → w ≠ g → W.H.ev w = .own u (u, i') 4 (.acc (giveA k c 0)) ∧ W.H.co g w := fun {w} hw1 hne => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := give_is hg
    have hco : W.H.co g w := (W.ha.wf.co_total g w g3 hw1.1 ⟨_, g4, hw1.2.1⟩ (Ne.symm hne)).resolve_right (hw1.2.2 g g3 g4)
    rcases giver hw1.2.1 hw1.1 with h1 | h1 | ⟨b', h1⟩
    · exact absurd h1 (not_init_last hw1 g3 g4 g5)
    · exact ⟨h1, hco⟩
    · exact absurd (own_one hr (by rw [hown 3 (by simp)]; rcases hm with rfl | ⟨v, rfl⟩ <;> rfl) h1 hg) hne
  obtain ⟨w, hw1⟩ := S.last_ (k.own (.hand c))
  -- the second block does not halt before it has taken it
  have hN4 : 3 < N' := by
    rcases hN' with hN' | ⟨a, ha, hh, hno⟩
    · exact lt_of_lt_of_le (by simp) hN'
    by_contra hlt
    have hb := hh.blocks
    rcases odd_at ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · skip
      by_cases hwg : w = g
      · subst hwg
        exact hh.byte S hand8 hw1 (give_is hg).1 (give_is hg).2.1 (by decide) cmp_eq0.2.1
      · rcases hh.last (last1 hw1 hwg).1 with h2 | ⟨-, h2⟩ <;> omega
    · cases hb
    · cases hb
    · cases hb
    · omega
  obtain ⟨r, hrv⟩ := hev' (show 0 < N' by omega) (q := 0) rfl
  obtain ⟨g', hg'⟩ := hev' (show 2 < N' by omega) (q := 2) rfl
  obtain ⟨e', he'⟩ := hev' hN4 (q := 3) rfl
  -- the byte is 0 in the end
  have hwg : w ≠ g := by
    rintro rfl
    have hco : W.H.co g' w := (W.ha.wf.co_total g' w (give_is hg').2.2.1 hw1.1 ⟨_, (give_is hg').2.2.2.1, hw1.2.1⟩ (by rintro rfl; rw [hg] at hg'; cases hg')).resolve_right (hw1.2.2 g' (give_is hg').2.2.1 (give_is hg').2.2.2.1)
    have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
    have hrf0 : W.H.fp r = [k.own (.hand c)] := fp_own_lone hrv (by intro l hl; rw [List.mem_singleton.1 hl]; infer_instance)
    obtain ⟨s, hrf⟩ := W.ha.wf.rf_total r (k.own (.hand c)) hrd (by unfold Exec.In; rw [hrf0]; exact List.mem_singleton_self _)
    obtain ⟨s1, -, s2, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hans := W.ha.blocks_answers hrv rfl
    have hrr : W.H.rv r = w0 := by simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
    have bad : W.H.fp s = [k.own (.hand c)] → W.H.wv s = .num 0 → False := fun h1 h2 => by
      have h3 := read_one hrf hrf0 h1 h2 (by decide)
      rw [hrr] at h3; rw [h3] at hans; revert hans; decide
    have hs : s = w := by
      rcases giver s2 s1 with h1 | h1 | ⟨b', h1⟩
      · exact (bad (hand_init h1 s2).1 (hand_init h1 s2).2).elim
      · exact (bad (give_is h1).1 (give_is h1).2.1).elim
      · exact own_one hr (by rw [hown 3 (by simp)]; rcases hm with rfl | ⟨v, rfl⟩ <;> rfl) h1 hg
    subst hs
    let A : Set W.E := {r, g', s}
    have cc := hc
    have at_ : ∀ a b : A, W.H.AtomicWith a b := by
      rintro ⟨a, rfl | rfl | rfl⟩ ⟨b, rfl | rfl | rfl⟩ <;> first | exact hand_strong hrv hrv rfl rfl rfl | exact hand_strong hrv hg' rfl rfl rfl | exact hand_strong hrv hg rfl rfl cc.symm | exact hand_strong hg' hrv rfl rfl rfl | exact hand_strong hg' hg' rfl rfl rfl | exact hand_strong hg' hg rfl rfl cc.symm | exact hand_strong hg hrv rfl rfl cc | exact hand_strong hg hg' rfl rfl cc | exact hand_strong hg hg rfl rfl rfl
    have p1 : W.H.po ((⟨r, by simp [A]⟩ : A) : W.E) ((⟨g', by simp [A]⟩ : A) : W.E) ∨ W.H.Com ((⟨r, by simp [A]⟩ : A) : W.E) ((⟨g', by simp [A]⟩ : A) : W.E) := .inl (po hrv hg' (.inr ⟨rfl, by decide⟩))
    have p2 : W.H.po ((⟨g', by simp [A]⟩ : A) : W.E) ((⟨s, by simp [A]⟩ : A) : W.E) ∨ W.H.Com ((⟨g', by simp [A]⟩ : A) : W.E) ((⟨s, by simp [A]⟩ : A) : W.E) := .inr (.inr (.inl hco))
    have p3 : W.H.po ((⟨s, by simp [A]⟩ : A) : W.E) ((⟨r, by simp [A]⟩ : A) : W.E) ∨ W.H.Com ((⟨s, by simp [A]⟩ : A) : W.E) ((⟨r, by simp [A]⟩ : A) : W.E) := .inr (.inl ⟨_, hrf⟩)
    exact W.ha.scPerLoc A at_ _ (.tail (.tail (.single p1) p2) p3)
  -- so the first block does not halt before its last arrival
  have done : ∃ q e, W.H.ev e = .own t (t, i) (q + 2) (.acc (lastA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v4)) ∧ rc.own[q + 2]? = some [.acc (lastA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v4)] := by
    have hq : ∃ q, q = m.length + 5 ∧ q < ([[.acc (grantA k c 0 v0)], [.acc ⟨cs, .rmw .weak (.alloc 0 16) none v2⟩], [.acc (handA k c .eq v3)], [.acc (giveA k c (0 + 1))], [.acc (colA k t.1 0)]] ++ m ++ [[.acc (lastA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v4)], [.acc (allA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v5)]] : List (List (Ev Loc))).length ∧
        ([[.acc (grantA k c 0 v0)], [.acc ⟨cs, .rmw .weak (.alloc 0 16) none v2⟩], [.acc (handA k c .eq v3)], [.acc (giveA k c (0 + 1))], [.acc (colA k t.1 0)]] ++ m ++ [[.acc (lastA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v4)], [.acc (allA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v5)]] : List (List (Ev Loc)))[q]? = some [.acc (lastA (k.own (.meet t.1 (wp t) full (W.st t i).meets)) v4)] := by
      refine ⟨_, rfl, ?_, ?_⟩ <;> rcases hm with rfl | ⟨v, rfl⟩ <;> simp
    obtain ⟨q, hqe, hq1, hq2⟩ := hq
    have hqN : q < N := by
      rcases hN with hN | ⟨a, ha, hh, hno⟩
      · exact lt_of_lt_of_le hq1 hN
      by_contra hlt
      have hb := hh.blocks
      rcases even_at hm ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨h6, rfl | ⟨h7, rfl, h8⟩⟩
      · omega
      · omega
      · omega
      · omega
      · cases hb
      · skip
        have h1 := (last1 hw1 hwg).1
        exact hh.byte S hand8 hw1 (give_is h1).1 (give_is h1).2.1 (by decide) cmp_eq0.1
      · cases hb
      · omega
    obtain ⟨e, he⟩ := hev hqN hq2
    exact ⟨q, e, he, (hown q hq1).trans hq2⟩
  obtain ⟨q, e, he, h1⟩ := done
  exact ⟨i, i', e, e', _, _, _, _, by omega, by omega, hpc, hpc', he, he', fun rc1 h2 => by rw [hr] at h2; cases h2; exact h1, fun rc1 h2 => by rw [hr'] at h2; cases h2; exact hown' 3 (by simp)⟩
end World
end Lachesis.MegaMoeEightGpus
