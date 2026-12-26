import Kernels.MegaMoe.HaltP
import Kernels.MegaMoe.CountR
import Kernels.MegaMoe.Waits

/-! # Where everybody stands when a run has stopped -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

/-- The waits of the tasks: the loops' of warps 4 to 7 and of warps 8 to 15. -/
def taskLs : List Nat := [1270, 1377, 1437, 1443, 1483, 1500, 1564, 1606, 1649, 1686, 1759, 1798, 1838, 1878, 1951, 2066, 2096, 2135, 2234, 2343, 2356, 2386, 2416, 2444, 2473, 2500, 2527, 2554, 2674, 2677, 2725, 2918, 2940, 2965] ++ wgLs ++ [4903, 5393, 5879, 5889, 5899, 5909, 5919]

namespace World
/-- The thread halts at record `i`, at a wait other than its warp's meeting. -/
def Rests (W : World k d C) (t : Thread k) (i : Nat) : Prop := ∃ j a, W.Halts t i j a ∧ ¬W.AtMeet t i a
/-- The thread stands at record `i` for good: it halts there, or leaves by it. -/
def Stands (W : World k d C) (t : Thread k) (i : Nat) : Prop := W.Rests t i ∨ i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i = 5923
theorem Stands.lt (h : W.Stands t i) : i < (W.runs t).length := by
  rcases h with ⟨_, _, h, -⟩ | h
  · exact h.lt
  · exact h.1
theorem Stands.past (h : W.Stands t i) : W.Past t i := by
  rcases h with ⟨_, _, h, -⟩ | h
  · exact h.past
  · exact h.2.1

/-- What a thread that rests at a meeting line did before: its warp's meeting there is over. -/
theorem Halts.after (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) (hm : (line (W.pc t i)).2.mask.isSome) :
    ∃ (q : W.E) (j' : Nat) (s : Strength Rd) (x : Val), j' < j ∧ W.H.ev q = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full (W.st t i).meets], .read s (.wait (.reached 32)) x⟩) := by
  obtain ⟨m, hm'⟩ := h.at_
  have hlt := h.lt
  have hr := List.getElem?_eq_getElem hlt
  have N := W.nx hr
  replace hm' := (own_of hr).1 hm'
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · exfalso
      rw [(N.fails rfl h1).1] at hm'
      rcases j with _ | j
      · rcases m with _ | m <;> simp at hm'
      · simp at hm'
  have h4 := List.all_eq_true.1 meet_forms _ (List.mem_range.2 N.lt)
  obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st t i).pc = (g, i0) := ⟨_, _, rfl⟩
  rw [show line (W.pc t i) = _ from hl] at hm
  rw [hl] at h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h4
  obtain ⟨⟨h5, h6⟩, -⟩ := h4.resolve_left (by intro h; rw [h] at hm; cases hm)
  subst h6
  obtain ⟨pre, x, ord, told, rest, h7, h8⟩ := N.shape_any hl hm h5 hv
  have hpre : ∀ j' < pre.length, ∀ (m : Nat) (a' : Access Loc Empty .thread), ((pre[j']?).bind (·[m]?)) = some (Ev.acc a') → False := fun j' hj m a' he => by
    rcases h8 with rfl | ⟨c, rfl⟩
    · simp at hj
    · obtain rfl : j' = 0 := by simpa using hj
      rcases m with _ | m <;> simp at he
  have hj1 : pre.length ≤ j := by
    by_contra hc
    refine hpre j (by omega) m a ?_
    rcases h7 with h7 | h7 <;> rw [h7] at hm'
    · rwa [List.append_assoc, List.getElem?_append_left (by omega)] at hm'
    · rwa [List.getElem?_append_left (by omega)] at hm'
  obtain ⟨j0, rfl⟩ : ∃ j0, j = pre.length + j0 := ⟨j - pre.length, by omega⟩
  rcases h7 with h7 | h7
  · rw [h7, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hm'
    match j0, hm' with
    | 0, hm' =>
      exfalso
      rcases m with _ | _ | m <;> simp [syncEvs, meetEv] at hm'
      subst hm'; have := h.blocks; cases this
    | 1, hm' =>
      exfalso
      rcases m with _ | m <;> simp [syncEvs] at hm'
      subst hm'
      exact hno ⟨_, _, by rw [meet_word, W.set.peers]⟩
    | j0 + 2, hm' =>
      obtain ⟨q, hq⟩ := h.before (j' := pre.length + 1) (m := 0) (z := .acc ⟨[(env k d t).meet full (W.st t i).meets], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached ((env k d t).peers full))) (told.own 1)⟩) (by omega) ((own_of hr).2 (by
        rw [h7, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl))
      rw [W.set.peers, meet_word] at hq
      exact ⟨q, _, _, _, by omega, hq⟩
  · exfalso
    rw [h7, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hm'
    match j0, hm' with
    | 0, hm' => rcases m with _ | m <;> simp [meetEv] at hm'
    | 1, hm' => rcases m with _ | m <;> simp at hm'
    | j0 + 2, hm' => simp at hm'

/-- **Whoever rests at a line where its warp meets has all its mates at or behind that line**: a mate has been there for the same time, and does not wait there for the warp. -/
theorem Rests.mates (S : W.Stopped) (hu : Mate t u) {j : Nat} {au : Access Loc Empty .thread} (ht : W.Rests t i) (hK : (line (W.pc t i)).2.mask.isSome) {iu : Nat} (hh : W.Halts u iu j au) (hat : W.AtMeet u iu au) :
    ∃ i' < iu, W.pc u i' = W.pc t i ∧ ∀ K, together K = true → cnt (W.st u) K i' = cnt (W.st t) K i := by
  classical
  obtain ⟨j0, a, h, hno⟩ := ht
  obtain ⟨q, j', s, x, -, hq⟩ := h.after hno hK
  obtain ⟨z, hz, hrf, e, ⟨i', k', s1, u1, he, j1, o, ins, hme⟩, hco⟩ := World.has_joined hq (congrArg Fin.val hu.1.symm) hu.2.symm
  have hp' := past_of he
  have hlt : i' < (W.runs u).length := by obtain ⟨_, _, _, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hr := List.getElem?_eq_getElem hlt
  obtain ⟨m1, m2, -⟩ := meets_at hr ⟨k', j1, (own_of hr).1 hme⟩
  injection m2 with _ _ _ m2
  have hT := ((prem W).meet hu h.lt hlt h.past hp' (W.clean h.past) (W.clean hp') hK m1 trivial m2).1
  have hle : i' ≤ iu := by rcases hh.last he with h1 | h1 <;> omega
  rcases Nat.lt_or_eq_of_le hle with h1 | h1
  · exact ⟨i', h1, hT.2.symm, fun K hK => (hT.1.cnt K hK).symm⟩
  · exfalso
    subst h1
    obtain ⟨s2, v2, rfl⟩ := hat
    rw [← m2, ← hu.1, ← hu.2] at hh
    have hC : W.H.Counted (.meet t.1 (wp t) full (W.st t i).meets) := W.met_counted t.1 (wp t) _
    let A := (Exec.Counted.finite W.he (.meet t.1 (wp t) full (W.st t i).meets)).toFinset
    have hA : ∀ a, a ∈ A ↔ W.H.Arrival (.meet t.1 (wp t) full (W.st t i).meets) a := fun a => by simp [A]
    have h2 := hh.lacks S hC hA
    obtain ⟨z, hz, -, hans⟩ := hC.source W.ha hA (by decide) hq
    have hz0 : z ∉ A.filter (W.H.co · z) := fun h => W.ha.wf.co_irrefl z (Finset.mem_filter.1 h).2
    have h3 : insert z (A.filter (W.H.co · z)) ⊆ A := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hz
      · exact (Finset.mem_filter.1 hy).1
    have := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem hz0] at this
    omega

/-- The thread has come to line `K` for the time after `n`, and does not wait there for its warp. -/
def Comes (W : World k d C) (t : Thread k) (K n : Nat) : Prop := ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i = K ∧ cnt (W.st t) K i = n ∧ (W.Done t i ∨ W.Rests t i)

theorem comes_of {F : Nat} (hF : F ≤ (W.runs t).length) (hp : W.Past t F) (h : n < cnt (W.st t) K F) : W.Comes t K n := by
  obtain ⟨j, h1, h2, h3⟩ := (W.way t).nth h
  exact ⟨j, by omega, hp.mono h1.le, h2, h3, .inl (hp j h1)⟩

/-- **Whole warps come to a line** where they meet, if all who stand elsewhere than at a meeting have. -/
theorem all_come (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) {P : Thread k → Prop} (hP : ∀ {t u}, Mate t u → P t → P u) (hK : together K = true) (hm : (line K).2.mask.isSome)
    (H : ∀ {t i}, P t → W.Stands t i → n < cnt (W.st t) K i ∨ W.pc t i = K ∧ cnt (W.st t) K i = n) (h5 : K ≠ 5923) (t : Thread k) (ht : P t) : W.Comes t K n := by
  have key : ∀ {t i}, P t → W.Stands t i → W.Comes t K n := fun {t i} ht hs => by
    rcases H ht hs with h | ⟨h, h'⟩
    · exact comes_of hs.lt.le hs.past h
    · refine ⟨i, hs.lt, hs.past, h, h', .inr (hs.resolve_right fun h1 => h5 (h.symm.trans h1.2.2))⟩
  rcases S.stands t with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way t).nth (left_by R h1 h2)
    exact key ht (.inr ⟨g1, h1.mono g1.le, g2⟩)
  · by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S R _ h hat rfl
      rcases H (hP g1 ht) (.inl ⟨_, _, g2, g3⟩) with h1 | ⟨h1, h2⟩
      · exact comes_of h.lt.le h.past (h1.trans_le (g4 K hK))
      · obtain ⟨i', h3, h4, h5⟩ := Rests.mates S ⟨g1.1.symm, g1.2.symm⟩ ⟨_, _, g2, g3⟩ (by rw [h1]; exact hm) h hat
        have h4 : (W.st t i').pc = K := h4.trans h1
        refine comes_of h.lt.le h.past ?_
        have := (W.way t).cnt_mono (K := K) (show i' + 1 ≤ i from h3)
        simp only [cnt, h4, ite_true, h5 K hK, h2] at this
        omega
    · exact key ht (.inl ⟨_, _, h, hat⟩)

/-- Whole warps pass a line that all their lanes come to, if all who stand elsewhere than at a meeting have. -/
theorem all_pass (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) {P : Thread k → Prop} (hP : ∀ {t u}, Mate t u → P t → P u) (hK : together K = true)
    (H : ∀ {t i}, P t → W.Stands t i → n ≤ cnt (W.st t) K i) (t : Thread k) (ht : P t) : ∃ F ≤ (W.runs t).length, W.Past t F ∧ n ≤ cnt (W.st t) K F := by
  refine all_passed S R hP hK (fun t ht h1 h2 => ?_) (fun ht h hat => H ht (.inl ⟨_, _, h, hat⟩)) t ht
  obtain ⟨j, g1, g2, -⟩ := (W.way t).nth (left_by R h1 h2)
  exact (H ht (.inr ⟨g1, h1.mono g1.le, g2⟩)).trans ((W.way t).cnt_mono g1.le)

/-- A thread that rests at a named barrier has arrived there, and waits for the end of the phase that it found. -/
theorem Halts.bar {b : Fin 16} (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) (h1 : W.pc t i ∈ barLs b) (h2 : wp t ∈ barW b) :
    ∃ e x y, W.H.ev e = .own t (t, i) 2 (bArr t.1 b x) ∧ a = ⟨[.bar t.1 b], .read (.strong .acquire .cta) (.wait (.past x.phase)) y⟩ := by
  have hlt := h.lt
  have hr := List.getElem?_eq_getElem hlt
  obtain ⟨-, hb, -⟩ := line_bar h1
  have hm : (line (W.pc t i)).2.mask.isSome := by generalize (line (W.pc t i)).2 = l at hb; cases l <;> first | rfl | cases hb
  obtain ⟨-, hg, rc, hr', hv, m, hm'⟩ := h.wait hno
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  obtain ⟨x0, n0, hl⟩ : ∃ x n, line (W.st t i).pc = (none, .bar x n .sync) := by
    obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st t i).pc = (g, i0) := ⟨_, _, rfl⟩
    rw [show line (W.pc t i) = _ from hl] at hb
    cases i0 <;> first | cases hb | skip
    exact ⟨_, _, hl.trans (bar_sync (W.nx hr).lt hl)⟩
  have hf : (W.runs t)[i].fails = false := by
    cases hf : (W.runs t)[i].fails with
    | false => rfl
    | true =>
      obtain ⟨x, told, h4⟩ := (W.nx hr).rec_bar_fail hl hv hf
      rw [h4] at hm'
      match j, m, hm' with
      | 0, 0, hm' => simp [meetEv] at hm'
      | 0, m + 1, hm' => simp at hm'
      | 1, 0, hm' => simp at hm'
      | 1, m + 1, hm' => simp at hm'
      | j + 2, _, hm' => simp at hm'
  obtain ⟨x, y, g1, g2, g3⟩ := bar_at hlt h.past h1 h2 hv hf
  obtain ⟨_, j', _, _, hj, -⟩ := h.after hno hm
  obtain ⟨_, _, _, _, -, -, -, e4⟩ := (W.nx hr).rec_bar hl hv hf
  have h2j : j = 3 := by
    by_contra hc
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ 4 ≤ j := by omega
    rcases this with rfl | rfl | rfl | h4
    · omega
    · rw [e4] at hm'
      rcases m with _ | m <;> simp [syncEvs] at hm'
      subst hm'; exact hno ⟨_, _, by rw [meet_word, W.set.peers]⟩
    · rw [g1] at hm'
      have hb := h.blocks
      rcases m with _ | m <;> simp at hm'
      subst hm'; cases hb
    · rw [List.getElem?_eq_none (by omega)] at hm'; cases hm'
  subst h2j
  obtain ⟨e, he⟩ := h.before (j' := 2) (by decide) ((own_of hr).2 (by rw [g1]; rfl) : ownAt W.runs t i 2 0 = some (bArr t.1 b x))
  refine ⟨e, x, y, he, ?_⟩
  rw [g2] at hm'
  rcases m with _ | m <;> simp at hm'
  exact hm'.symm

/-- Whoever has come to a named barrier has arrived. -/
theorem bar_come {b : Fin 16} (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : W.pc t i ∈ barLs b) (h2 : wp t ∈ barW b) (h3 : W.Done t i ∨ W.Rests t i) :
    ∃ e, (barP W).arr ⟨t.1, b⟩ (cntL (barLs b) (W.st t) i) (seatB b t) e := by
  obtain ⟨e, x, he⟩ : ∃ e x, W.H.ev e = .own t (t, i) 2 (bArr t.1 b x) := by
    rcases h3 with hd | ⟨j, a, h, hno⟩
    · have hr := List.getElem?_eq_getElem hi
      obtain ⟨-, hb, -⟩ := line_bar h1
      have hm : (line (W.pc t i)).2.mask.isSome := by generalize (line (W.pc t i)).2 = l at hb; cases l <;> first | rfl | cases hb
      have hf := W.all_good hr hm hd hp
      have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
        rcases (W.nx hr).next with h1 | h1
        · exact h1
        · rw [h1.fail] at hf; cases hf
      obtain ⟨x, y, g1, -⟩ := bar_at hi hp h1 h2 hv hf
      obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [g1]; rfl) : ownAt W.runs t i 2 0 = some (bArr t.1 b x))
      exact ⟨e, x, he⟩
    · obtain ⟨e, x, y, h4, -⟩ := h.bar hno h1 h2
      exact ⟨e, x, h4⟩
  exact ⟨e, t, i, x, hi, hp, rfl, h1, h2, rfl, rfl, he⟩

/-- Each seat of a barrier has its thread. -/
theorem seat_thread (W : World k d C) {c p : Nat} {b : Fin 16} (hc : c < 148) (h : p < barN b) (hw : barW b ≠ []) : ∃ u : Thread k, u.1.val = c ∧ wp u ∈ barW b ∧ seatB b u = p := by
  have h1 := (by decide : ∀ b : Fin 16, barW b ≠ [] → barN b = 32 * (barW b).length ∧ (barW b).Nodup ∧ ∀ w ∈ barW b, w < 16) b hw
  have h2 : p / 32 < (barW b).length := by omega
  obtain ⟨u, g1, g2, g3⟩ := W.thread c (barW b)[p / 32] (p % 32) hc (h1.2.2 _ (List.getElem_mem h2)) (by omega)
  refine ⟨u, g1, by rw [g2]; exact List.getElem_mem h2, ?_⟩
  unfold seatB
  rw [g2, g3, h1.2.1.idxOf_getElem]; omega

/-- **Nobody halts at a named barrier** for a phase to which each of its threads has come. -/
theorem no_bar (S : W.Stopped) {b : Fin 16} {m : Nat} (H : ∀ u : Thread k, u.1 = t.1 → wp u ∈ barW b → ∃ i < (W.runs u).length, W.Past u i ∧ W.pc u i ∈ barLs b ∧ cntL (barLs b) (W.st u) i = m ∧ (W.Done u i ∨ W.Rests u i))
    (h : W.Rests t i) (h1 : W.pc t i ∈ barLs b) (h2 : wp t ∈ barW b) (h3 : cntL (barLs b) (W.st t) i = m) : False := by
  obtain ⟨j, a, hh, hno⟩ := h
  obtain ⟨e, x, y, he, rfl⟩ := hh.bar hno h1 h2
  obtain ⟨z, hz⟩ := bar_word (W := W) (e := e) (c := t.1) (b := b) (by simp [Exec.In, Exec.fp, he, Ev.fp]) (not_init_own he)
  have harr : (barP W).arr ⟨t.1, b⟩ m (seatB b t) e := ⟨t, i, x, hh.lt, hh.past, rfl, h1, h2, h3.symm, rfl, he⟩
  have hx : W.H.rv e = x := by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
  subst hx
  refine hh.phase S (bar_rules W) hz rfl harr (fun l => ?_) fun p hp => ?_
  · have h4 := hz.arr e ⟨_, _, harr⟩
    have : W.H.In e l ↔ l ∈ [Loc.bar t.1 b] := by simp [Exec.In, Exec.fp, he, Ev.fp]
    rw [← this]; exact h4 l
  · obtain ⟨u, g1, g2, g3⟩ := seat_thread W (W.set.cta t) (show p < barN b from hp) (by intro h; rw [h] at h2; cases h2)
    obtain ⟨i', f1, f2, f3, f4, f5⟩ := H u (Fin.ext g1) g2
    obtain ⟨e', he'⟩ := bar_come f1 f2 f3 g2 f5
    rw [f4, g3, g1] at he'
    exact ⟨e', he'⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.no_bar
#print axioms Lachesis.MegaMoe.World.all_come
