import Kernels.MoeGemmSecond.Goes
import Proofs.Kit.Loops

/-! # The allocation's waits, and a free's -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

theorem hand_stage {runs P : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {t : Thread k} {x : Entry} {i j m q n L : Nat} {rc : Rec} (hs : Seen k d runs P ts t i x rc) (hq : x.act = .alloc q) (h : (rc.own[j]?).bind (·[m]?) = some (Ev.acc ⟨[Loc.hand L], .write (.strong .relaxed .cluster) n⟩)) :
    t.1.val % 2 = 0 ∧ j = 5 ∨ t.1.val % 2 = 1 ∧ j = 4 ∧ n = 0 := by
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd
  case allocLane => rcases j with _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast] at h
  case allocEven blk hl hc2 hb hf => clear hf; left; refine ⟨hc2, ?_⟩; clear hs; cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢
  case allocOdd hl hc2 hy => right; refine ⟨hc2, ?_⟩; clear hs; rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢; exact h.2.symm

theorem hand_wait_stage {runs P : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {t : Thread k} {x : Entry} {i j m q L : Nat} {c : Cmp} {v : Val} {rc : Rec} (hs : Seen k d runs P ts t i x rc) (hq : x.act = .alloc q) (h : (rc.own[j]?).bind (·[m]?) = some (Ev.acc ⟨[Loc.hand L], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) v⟩)) :
    t.1.val % 2 = 0 ∧ c = .eq ∧ (j = 4 ∨ j = 7) ∨ t.1.val % 2 = 1 ∧ c = .ne ∧ j = 2 := by
  have hc {c c' : Cmp} (h : Cond.cmp c 8 false 0 false = Cond.cmp c' 8 false 0 false) : c = c' := by
    unfold Cond.cmp at h; simpa using h
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd
  case allocLane => rcases j with _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast] at h
  case allocEven blk hl hc2 hb hf =>
    clear hf; left; clear hs
    cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢ <;> exact ⟨hc2, (hc h.2.1).symm⟩
  case allocOdd hl hc2 hy =>
    right; clear hs
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢ <;> exact ⟨hc2, (hc h.2.1).symm⟩

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n c o : Nat} {x x' y : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
include A hp hH

/-- Who waits in its allocation has not come to the pair's second meeting. -/
theorem not_met {q : Nat} (h : Halt k d runs G D P ts F' t x i j acc b) (hq : x.act = .alloc q) {e : {e // D e}} (De : Do k d runs P ts H u x' i' j' v e) (hx : 51 < x'.at_ k u.1) (hc : ld u.1 = ld t.1) : False := by
  have W := A.play hp hH
  obtain ⟨yb, ib, w, b1, hib, hk, Db⟩ := W.meet_wait De (n := 1) (by decide) (by simpa [Play.meetAt] using hx)
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, -⟩ := W.meet_all Db (by decide) (u := t) hc.symm
  have h3 := at_alloc (stands _ _ _ _ (A.came_mem h.came)) hq
  refine A.not_past hp hH h (x' := ya) ?_ (.inl Da.seen) Da.ev
  simp [Play.meetAt] at hka
  have : x.at_ k t.1 = 3 := by unfold Entry.at_ Entry.key; rw [h3.2.1, h3.2.2]; omega
  omega

omit hp in
/-- Some write of a word is last. -/
theorem put_last (hp : G.RestrictsTo D H) (l : Loc) : ∃ w, H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w' := by
  classical
  have W := A.play hp hH
  obtain ⟨w0, hw0⟩ := A.he.initial l
  have hd0 : D w0 := A.hh.1 w0 ⟨_, _, hw0⟩
  refine last_write hH (A := W.he.finite_noninitial.toFinset.filter fun w => H.Writes w ∧ H.In w l) (fun w hw hl => ?_) (fun a ha => (Finset.mem_filter.1 ha).2) (w0 := ⟨w0, hd0⟩) ((hp.IsInit _).2 ⟨_, _, hw0⟩) ((hp.In _ _).2 (by simp [Exec.In, Exec.fp, hw0]))
  by_cases hi : H.IsInit w
  · exact .inl hi
  · exact .inr (Finset.mem_filter.2 ⟨by simpa using hi, hw, hl⟩)

/-- A wait on a pair's allocators goes when their last write lets it. -/
theorem alo_goes {L : Nat} {op : Op Empty .thread} {r : Thread k × Nat} (hev : G.ev b = .own t r j (.acc ⟨[.alloc L 2], op⟩))
    (hval : ∀ w, H.Writes w → H.In w (.alloc L 2) → (∀ w', H.Writes w' → H.In w' (.alloc L 2) → ¬H.co w w') → (op.withVal (H.wv w)).answers = true) : ¬G.Blocked D H b := by
  have W := A.play hp hH
  obtain ⟨w, hw, hl, hlast⟩ := A.put_last hH hp (.alloc L 2)
  have hin {l : Loc} (h : G.In b l) : l = .alloc L 2 := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using h
  refine AnswersLast.not_blocked ⟨H.wv w, ?_, ⟨w, _, by simp [Exec.In, Exec.fp, hev, Ev.fp], hw, hl, hlast⟩, fun w' l hbl hw' hl' hlast' => ?_, ?_⟩
  · obtain ⟨_, _, h⟩ := W.alo_wv hw hl; rw [h]; rfl
  · cases hin hbl
    by_contra hne
    rcases hH.wf.co_total w' w hw' hw ⟨_, hl', hl⟩ (by rintro rfl; exact hne rfl) with h | h
    · exact hlast' w hw hl h
    · exact hlast w' hw' hl' h
  · have := hval w hw hl hlast
    rw [show G.acc? b = some ⟨.thread, op.mapR Empty.elim⟩ by simp [acc?, hev]]
    refine congrArg some (Eq.trans ?_ this)
    cases op with
    | read _ u => cases u <;> rfl
    | rmw _ _ u => rcases u with _ | u <;> (try cases u) <;> rfl
    | _ => rfl

/-- The grant finds the pair's allocators as they start. -/
theorem grant_goes {q n0 : Nat} {w : Val} (h : Halt k d runs G D P ts F' t x i 2 ⟨[pairAlloc t.1], .rmw .weak (.alloc n0 16) (some (.wait (.room 16))) w⟩ b) (hq : x.act = .alloc q) (h0 : ln t = 0) (hc : t.1.val % 2 = 0) : ¬G.Blocked D H b := by
  have W := A.play hp hH
  refine A.alo_goes hp hH h.ev fun w hw hwl _ => ?_
  have hwv : H.wv w = Play.both false false := by
    by_cases hi : H.IsInit w
    · exact W.init_val hi hwl
    exfalso
    cases W.alo_at hi hwl with
    | @grant t' x' i' q' v' b' D' hq' h0' hct' =>
      obtain ⟨⟨rc, hs'⟩, hev⟩ := id D'
      have h3 := at_alloc (stands _ _ _ _ (A.came_mem h.came)) hq
      have h3' := at_alloc (stands _ _ _ _ hs'.mem) hq'
      obtain rfl : t = t' := thr_ext (by rw [hct']; unfold ld; omega) (h3.1.trans h3'.1.symm) (h0.trans h0'.symm)
      rcases h.what with ⟨r, m, hs, hm, -⟩ | ⟨-, -, s, v, h9⟩
      · obtain ⟨rfl, -, -⟩ := W.once hs hs' (by unfold Entry.key; rw [h3.2.1, h3.2.2, h3'.2.1, h3'.2.2])
        exact h.waits.1 (A.only_ hs (W.alloc_single hs hq hm (by decide)) h.ev ((ev_iff hp w).1 hev) ▸ w.2)
      · simp at h9
    | @free t' x' i' q' v' D' hq' h0' hct' =>
      exact A.not_met hp hH h hq D' (by rw [(W.free_past D' hq').2]; have := W.past_big (k := k) (d := d) t'.1; omega) hct'
    | peer D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
  rw [hwv]; rfl

/-! ## The word by which a pair hands an address on -/

omit hH in
/-- A wait for a number goes when every last write of its byte lets it. -/
theorem num_goes {l : Loc} {s : Strength Rd} {c : Cmp} {v : Val} {r : Thread k × Nat} (hev : G.ev b = .own t r j (.acc ⟨[l], .read s (.wait (.cmp c 8 false 0 false)) v⟩)) (hbits : (H.space l).bits = 8) (hone : ∀ w, H.Writes w → H.In w l → (H.fp w)[0]? = some l)
    (hlast : ∃ w, H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w')
    (hval : ∀ w, H.Writes w → H.In w l → (∀ w', H.Writes w' → H.In w' l → ¬H.co w w') → ∃ n, H.wv w = .num n ∧ ∀ n', n' % 256 = n % 256 → c.on 8 false n' 0 = true) : ¬G.Blocked D H b := by
  intro hB
  have hin : G.In b l := by simp [Exec.In, Exec.fp, hev, Ev.fp]
  have hfp : G.fp b = [l] := by simp [Exec.fp, hev, Ev.fp]
  rw [Blocked] at hB
  obtain ⟨-, v', hret, hans⟩ := hB
  rw [hfp] at hret
  obtain ⟨w, h1, h2, h3⟩ := hlast
  obtain ⟨n, hn, hc⟩ := hval w h1 h2 h3
  rcases hret with ⟨ho, w', l', ⟨h4, h5, h6, h7⟩, rfl⟩ | ⟨⟨n', rfl, -⟩, hpart⟩
  · obtain rfl : l' = l := by rw [Exec.In, hfp] at h4; exact List.mem_singleton.1 h4
    obtain ⟨n', hn', -⟩ := hval w' h5 h6 h7
    rw [hn'] at ho; cases ho
  · have := (hpart w l ⟨hin, h1, h2, h3⟩).2 0 0 (n % 256) rfl (hone w h1 h2) (by rw [hn, hbits]; simp [Val.part, bits])
    rw [hbits] at this
    simp [Val.part, bits] at this
    have he := hc n' this
    simp only [acc?, hev, Op.mapR, Option.map_some, Op.withVal, Option.some.injEq] at hans
    simp only [Op.answers, Cond.eval_cmp, he] at hans
    simp at hans

/-- What has been put into the word: 0 at the start, 1 by the first block, and 0 by the second. -/
theorem put_kinds {L : Nat} {w : {e // D e}} (hw : H.Writes w) (hl : H.In w (.hand L)) : H.IsInit w ∧ H.wv w = .num 0 ∨ ∃ (t : Thread k) (x : Entry) (i q : Nat), x.act = .alloc q ∧ ln t = 0 ∧ ld t.1 = L ∧
    ((t.1.val % 2 = 0 ∧ Do k d runs P ts H t x i 5 (.acc ⟨[.hand L], .write (.strong .relaxed .cluster) 1⟩) w) ∨ t.1.val % 2 = 1 ∧ Do k d runs P ts H t x i 4 (.acc ⟨[.hand L], .write (.strong .relaxed .cluster) 0⟩) w) := by
  have W := A.play hp hH
  by_cases hi : H.IsInit w
  · exact .inl ⟨hi, by rw [W.init_val hi hl]; rfl⟩
  right
  obtain ⟨t, x, i, q, j, n, hq, hj, h0, hL, ⟨_, D'⟩ | D'⟩ := W.hand_at hi hl
  · simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
  refine ⟨t, x, i, q, hq, h0, hL, ?_⟩
  obtain ⟨⟨rc, hs⟩, hev⟩ := id D'
  obtain ⟨m, _, h1, -⟩ := W.index_eq hs hev hev
  rcases hand_stage hs hq h1 with ⟨hc2, rfl⟩ | ⟨hc2, rfl, rfl⟩
  · have hn := (W.even_zero hs hq h0 hc2 (by decide) hev (j := 5) (m := m)).2 n (by rw [hL]; exact h1)
    subst hn
    exact .inl ⟨hc2, D'⟩
  · exact .inr ⟨hc2, D'⟩

/-- An allocation's entry in the warp that allocates. -/
theorem alloc_mem (hw : wp u = 2) : (⟨0, 3, 3, .alloc 125⟩ : Entry) ∈ plan u := by unfold plan prog start; rw [hw]; simp

variable (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k d runs P ts F' G b ≤ rk k d runs P ts F' G b')
include hb hmin

/-- The other lane of the pair that allocates has made its store, if it would wait later than the first wait. -/
theorem put_done {q c0 s0 v0 : Nat} {st : Nat} (h : Halt k d runs G D P ts F' t x i j acc b) (hq : x.act = .alloc q) (hc : c0 < 148) (hs0 : s0 = sub j acc.op) (hst : st = if c0 % 2 = 0 then 5 else 4) (hv : v0 = if c0 % 2 = 0 then 1 else 0)
    (late : ∀ (u : Thread k) (y : Entry) (i' j' : Nat) (acc' : Access Loc Empty .thread) (b' : E), u.1.val = c0 → ln u = 0 → y.act = .alloc 125 → Halt k d runs G D P ts F' u y i' j' acc' b' → s0 ≤ sub j' acc'.op → st < j') :
    ∃ (u : Thread k) (y : Entry) (i' : Nat) (w : {e // D e}), y.act = .alloc 125 ∧ ln u = 0 ∧ u.1.val = c0 ∧ Do k d runs P ts H u y i' st (.acc ⟨[.hand (ld c0)], .write (.strong .relaxed .cluster) v0⟩) w := by
  have W := A.play hp hH
  obtain ⟨u, hu1, hu2⟩ := W.thread c0 64 hc (by decide)
  have hw : wp u = 2 := by change u.2.val / 32 = 2; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  have hmem := A.alloc_mem (H := H) hp hH (u := u) hw
  have h3 := at_alloc (stands _ _ _ _ (A.came_mem h.came)) hq
  have hr : rk k d runs P ts F' G b = 8 * 3 + s0 := by rw [A.rk_halt h, hs0]; congr 2; unfold tau; rw [h3.2.1, h3.2.2]; rfl
  have htau : tau k u.1 (wp u) ⟨0, 3, 3, .alloc 125⟩ = 3 := rfl
  have fin {i' : Nat} {r : Rec} (hs : Seen k d runs P ts u i' ⟨0, 3, 3, .alloc 125⟩ r) (hd : ∀ e v, G.ev e = .own u (u, i') st v → D e) : ∃ (u : Thread k) (y : Entry) (i' : Nat) (w : {e // D e}), y.act = .alloc 125 ∧ ln u = 0 ∧ u.1.val = c0 ∧ Do k d runs P ts H u y i' st (.acc ⟨[.hand (ld c0)], .write (.strong .relaxed .cluster) v0⟩) w := by
    have hdd := hs.is
    unfold Is at hdd
    obtain ⟨n, hn⟩ : ∃ n, (r.own[st]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.hand (ld u.1)], .write (.strong .relaxed .cluster) n⟩) := by
      cases hdd with
      | allocLane hl => exact (hl h0).elim
      | allocEven _ hc2 => rw [hu1] at hc2; rw [hst, ite_eq_left hc2]; exact ⟨_, rfl⟩
      | allocOdd _ hc2 => rw [hu1] at hc2; rw [hst, ite_eq_right (by omega)]; exact ⟨_, rfl⟩
    obtain ⟨e, he⟩ := A.ev_of hs hn
    have D' : Do k d runs P ts H u _ i' st (.acc ⟨[.hand (ld u.1)], .write (.strong .relaxed .cluster) n⟩) ⟨e, hd _ _ he⟩ := ⟨⟨_, hs⟩, (ev_iff hp _).2 he⟩
    have hnv : n = v0 := by
      by_cases hc2 : c0 % 2 = 0
      · rw [hst, ite_eq_left hc2] at hn D'
        rw [hv, ite_eq_left hc2]
        exact (W.even_zero hs rfl h0 (by rw [hu1]; exact hc2) (by decide) D'.ev (j := 5) (m := 0)).2 n hn
      · rw [hv, ite_eq_right hc2]
        rcases hand_stage hs rfl hn with ⟨h, -⟩ | ⟨-, -, h⟩
        · rw [hu1] at h; omega
        · exact h
    subst hnv
    subst hu1
    exact ⟨u, _, i', _, rfl, h0, rfl, D'⟩
  rcases A.reach hp hH hb hmin hmem (by rw [htau, hr]; omega) with ⟨i', r, h1, h2⟩ | ⟨i', j', acc', b', h1, h2⟩
  · exact fin h1 fun e v he => h2 _ _ _ he
  · have hlt := late u _ i' j' acc' b' hu1 h0 rfl h1 (by rw [htau, hr] at h2; omega)
    rcases h1.what with ⟨r, m, hs', hm, ha⟩ | ⟨-, h9, -⟩
    · exact fin hs' fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, hlt⟩)
    · exfalso
      change j' = 0 + 1 at h9
      rw [hst] at hlt; split at hlt <;> omega

/-- Which waits of an allocation's record come late. -/
theorem late_waits {u : Thread k} {y : Entry} {i' j' : Nat} {acc' : Access Loc Empty .thread} {b' : E} (h0 : ln u = 0) (hy : y.act = .alloc 125) (h : Halt k d runs G D P ts F' u y i' j' acc' b') (hs : 3 ≤ sub j' acc'.op) :
    (u.1.val % 2 = 0 → 5 < j') ∧ (u.1.val % 2 = 1 → 4 ≤ sub j' acc'.op → 4 < j') := by
  rcases h.what with ⟨r, m, hs', hm, ha⟩ | ⟨-, -, s, v, rfl⟩
  · have hbl := h.blocks
    rw [hy] at ha
    generalize ha9 : acc' = a9 at ha
    cases ha with
    | last hj =>
      subst ha9
      have hd := hs'.is
      unfold Is at hd; rw [hy] at hd
      clear hs'
      cases hd with
      | allocLane hl => exact (hl h0).elim
      | allocEven hl hc2 hb hf =>
        clear hf; rename_i blk _ _ _
        refine ⟨fun _ => ?_, fun h => by omega⟩
        cases blk <;> rcases j' with _ | _ | _ | _ | _ | _ | _ | j' <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hm <;> omega
      | allocOdd hl hc2 =>
        refine ⟨fun h => by omega, fun _ _ => ?_⟩
        rcases j' with _ | _ | _ | _ | _ | j' <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hm <;> omega
    | handW hl hj hn =>
      subst ha9
      rcases hand_wait_stage hs' hy hm with ⟨hc2, rfl, h5 | h8⟩ | ⟨hc2, rfl, h2⟩
      · subst h5; exact absurd hs (by change ¬3 ≤ 2; omega)
      · exact ⟨fun _ => by omega, fun h => by omega⟩
      · subst h2; exact ⟨fun h => by omega, fun _ h => absurd h (by change ¬4 ≤ 3; omega)⟩
    | _ => first | (subst ha9; cases hbl; done) | (subst ha9; simp [sub] at hs; done)
  · simp [sub] at hs

/-- **The hand-over's waits.** -/
theorem hand_goes {q : Nat} {c : Cmp} {n : Val} (h : Halt k d runs G D P ts F' t x i j ⟨[.hand (ld t.1)], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) n⟩ b) (hq : x.act = .alloc q) (h0 : ln t = 0) : ¬G.Blocked D H b := by
  have W := A.play hp hH
  obtain ⟨rc, m, hs, hm⟩ : ∃ (r : Rec) (m : Nat), Seen k d runs P ts t i x r ∧ (r.own[j]?).bind (·[m]?) = some (Ev.acc ⟨[Loc.hand (ld t.1)], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) n⟩) := by
    rcases h.what with ⟨r, m, hs, hm, -⟩ | ⟨-, -, s, v, h9⟩
    · exact ⟨r, m, hs, hm⟩
    · simp at h9
  have hct := A.set.cta t
  have hbits : (H.space (.hand (ld t.1))).bits = 8 := by rw [(W.space_ _).1]; rfl
  have hone : ∀ w, H.Writes w → H.In w (.hand (ld t.1)) → (H.fp w)[0]? = some (.hand (ld t.1)) := fun w hw hl => by
    rcases A.put_kinds hp hH hw hl with ⟨⟨l', v', hz⟩, -⟩ | ⟨t', x', i', q', -, -, -, ⟨-, D'⟩ | ⟨-, D'⟩⟩
    · simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl
      simp [Exec.fp, hz, hl]
    · simp [Exec.fp, D'.ev, Ev.fp]
    · simp [Exec.fp, D'.ev, Ev.fp]
  have wv_ {w : {e // D e}} {t' : Thread k} {x' : Entry} {i' j' n' : Nat} (D' : Do k d runs P ts H t' x' i' j' (.acc ⟨[.hand (ld t.1)], .write (.strong .relaxed .cluster) n'⟩) w) : H.wv w = .num n' := by simp [Exec.wv, acc?, D'.ev]
  -- a store of this lane's own record after the wait is not done
  have own_ {w : {e // D e}} {t' : Thread k} {x' : Entry} {i' j' q' : Nat} {v' : Ev Loc} (D' : Do k d runs P ts H t' x' i' j' v' w) (hq' : x'.act = .alloc q') (h0' : ln t' = 0) (hc : t'.1.val = t.1.val) (hj : j < j') : False := by
    have h3 := at_alloc (stands _ _ _ _ (A.came_mem h.came)) hq
    obtain ⟨⟨r', hs'⟩, hev'⟩ := D'
    have h3' := at_alloc (stands _ _ _ _ hs'.mem) hq'
    obtain rfl : t' = t := thr_ext hc (h3'.1.trans h3.1.symm) (h0'.trans h0.symm)
    obtain ⟨rfl, -, -⟩ := W.once hs hs' (by unfold Entry.key; rw [h3.2.1, h3.2.2, h3'.2.1, h3'.2.2])
    exact h.waits.1 (A.he.before A.hh _ _ w.2 (A.po (r := (t', i)) (r' := (t', i)) h.ev ((ev_iff hp w).1 hev') (.inr ⟨rfl, hj⟩)))
  have co_in {w0 w : {e // D e}} (hw0 : H.IsInit w0) (hl0 : H.In w0 (.hand (ld t.1))) (hw : H.Writes w) (hl : H.In w (.hand (ld t.1))) (hi : ¬H.IsInit w) : H.co w0 w := hH.wf.co_init _ _ hw0 hw ⟨_, hl0, hl⟩ (by rintro rfl; exact hi hw0)
  have isw {w : {e // D e}} {t' : Thread k} {x' : Entry} {i' j' n' : Nat} (D' : Do k d runs P ts H t' x' i' j' (.acc ⟨[.hand (ld t.1)], .write (.strong .relaxed .cluster) n'⟩) w) : H.Writes w ∧ H.In w (.hand (ld t.1)) ∧ ¬H.IsInit w := ⟨by simp [Exec.Writes, acc?, D'.ev, Op.writes], by simp [Exec.In, Exec.fp, D'.ev, Ev.fp], not_init_own D'.ev⟩
  refine A.num_goes hp h.ev hbits hone (A.put_last hH hp _) fun w hw hl hlast => ?_
  have eq0 : ∀ n', n' % 256 = 0 % 256 → Cmp.on .eq 8 false n' 0 = true := fun n' h => by simp [Cmp.on, Cmp.test]; omega
  have ne1 : ∀ n', n' % 256 = 1 % 256 → Cmp.on .ne 8 false n' 0 = true := fun n' h => by simp [Cmp.on, Cmp.test]; omega
  rcases hand_wait_stage hs hq hm with ⟨hc2, rfl, rfl | rfl⟩ | ⟨hc2, rfl, rfl⟩
  · -- the first block's lane finds the word empty
    rcases A.put_kinds hp hH hw hl with ⟨-, hv⟩ | ⟨t', x', i', q', hq', h0', hL, ⟨h2, D'⟩ | ⟨-, D'⟩⟩
    · exact ⟨0, hv, eq0⟩
    · exact (own_ D' hq' h0' (by unfold ld at hL; omega) (by decide)).elim
    · exact ⟨0, wv_ D', eq0⟩
  · -- and empty again once the second block's lane has taken the address
    obtain ⟨u, y, i', w1, hy, h0u, hu, D1⟩ := A.put_done hp hH hb hmin (c0 := t.1.val + 1) (s0 := 4) (v0 := 0) (st := 4) h hq (by omega) rfl (by rw [ite_eq_right (by omega)]) (by rw [ite_eq_right (by omega)]) fun u y i' j' acc' b' hu h0 hy h' hs' => (A.late_waits hp hH hb hmin h0 hy h' (by omega)).2 (by omega) hs'
    have hldu : ld (t.1.val + 1) = ld t.1 := by unfold ld; omega
    rw [hldu] at D1
    obtain ⟨hw1, hl1, hi1⟩ := isw D1
    rcases A.put_kinds hp hH hw hl with ⟨hi, -⟩ | ⟨t', x', i2, q', hq', h0', hL, ⟨h2, D'⟩ | ⟨-, D'⟩⟩
    · exact (hlast w1 hw1 hl1 (co_in hi hl hw1 hl1 hi1)).elim
    · exfalso
      obtain ⟨hw', hl', hi'⟩ := isw D'
      -- the second block's lane read what the first had put
      obtain ⟨⟨r1, hs1⟩, he1⟩ := id D1
      obtain ⟨v1, hn1⟩ : ∃ v1, (r1.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.hand (ld u.1)], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v1⟩) := by
        have hdd := hs1.is
        unfold Is at hdd; rw [hy] at hdd
        cases hdd with
        | allocLane hl => exact (hl h0u).elim
        | allocEven _ h => omega
        | allocOdd => exact ⟨_, rfl⟩
      obtain ⟨r, hr⟩ := W.there hs1 he1 (.inr ⟨rfl, by decide⟩) hn1
      rw [show ld u.1 = ld t.1 by rw [hu, hldu]] at hr
      obtain ⟨n1, rfl, hans⟩ := W.hand_num hr
      have hn0 : n1 % 256 ≠ 0 := by simp [Cmp.on, Cmp.test] at hans; omega
      have hrd : H.Reads r := by simp [Exec.Reads, acc?, hr, Op.reads]
      have hrin : H.In r (.hand (ld t.1)) := by simp [Exec.In, Exec.fp, hr, Ev.fp]
      have hrv : H.rv r = .num n1 := by simp [Exec.rv, acc?, hr, Op.mapR, Op.rv?]
      obtain ⟨s, hrf⟩ := hH.wf.rf_total r _ hrd hrin
      obtain ⟨hsw, -, hsl, -⟩ := hH.wf.rf_wf _ _ _ hrf
      have hret := hH.wf.rv_wf r hrd
      have hfr : H.fp r = [.hand (ld t.1)] := by simp [Exec.fp, hr, Ev.fp]
      rw [hrv, hfr] at hret
      have hpart : ∀ m, H.wv s = .num m → n1 % 256 = m % 256 := fun m hm => by
        rcases hret with ⟨h, -⟩ | ⟨-, hpart⟩
        · cases h
        have := (hpart s _ hrf).2 0 0 (m % 256) rfl (hone s hsw hsl) (by rw [hm, hbits]; simp [Val.part, bits])
        rw [hbits] at this
        simpa [Val.part, bits] using this
      have hsw' : s = w := by
        rcases A.put_kinds hp hH hsw hsl with ⟨-, hv⟩ | ⟨t2, x2, i3, q2, hq2, h02, hL2, ⟨h2', D2⟩ | ⟨-, D2⟩⟩
        · exact absurd (hpart 0 hv) hn0
        · obtain ⟨⟨r2, g2⟩, e2⟩ := D2; obtain ⟨⟨r3, g3⟩, e3⟩ := D'
          have a2 := at_alloc (stands _ _ _ _ g2.mem) hq2; have a3 := at_alloc (stands _ _ _ _ g3.mem) hq'
          obtain rfl : t2 = t' := thr_ext (by unfold ld at hL hL2; omega) (a2.1.trans a3.1.symm) (h02.trans h0'.symm)
          obtain ⟨rfl, rfl, rfl⟩ := W.once g2 g3 (by unfold Entry.key; rw [a2.2.1, a2.2.2, a3.2.1, a3.2.2])
          obtain ⟨m2, _, k2, -⟩ := W.index_eq g2 e2 e2
          exact W.only g2 (W.alloc_single g2 hq2 k2 (by decide)) e2 e3
        · exact absurd (hpart 0 (wv_ D2)) hn0
      subst hsw'
      have hne : s ≠ w1 := by rintro rfl; have := (wv_ D').symm.trans (wv_ D1); cases this
      have hld' : ld t'.1 = ld u.1 := by rw [hL, hu, hldu]
      have hms : H.MorallyStrong s r := .of_acc D'.ev hr (.inr ⟨by simp [ScopeIncludes, scope?, acc?, D'.ev, Op.scope?, W.clu_own D'.ev, W.clu_own hr, hld'], by simp [ScopeIncludes, scope?, acc?, hr, Op.scope?, W.clu_own D'.ev, W.clu_own hr, hld']⟩)
      have hpp : H.ProxyPreserved r w1 := by
        have hp1 : H.BasePath r w1 := W.po_path hr he1 (.inr ⟨rfl, by decide⟩) (by simp [tcgen05, hr]) (by simp [tcgen05, he1])
        exact hp1.reach.one_proxy (hH.base_ne hp1) (by rw [proxy_own hr, proxy_own he1]) (.inl (proxy_own hr))
      have hcause : H.Cause s w1 := .inr (.inl ⟨r, .inl (.single ⟨.of_lone hrf fun l hl => by simpa [Exec.In, hfr] using hl, hms⟩), hpp⟩)
      exact hlast w1 hw1 hl1 (hH.co_of_cause hsw hw1 ⟨_, hsl, hl1⟩ hne hcause)
    · exact ⟨0, wv_ D', eq0⟩
  · -- the second block's lane finds the address
    obtain ⟨u, y, i', w1, hy, h0u, hu, D1⟩ := A.put_done hp hH hb hmin (c0 := ld t.1) (s0 := 3) (v0 := 1) (st := 5) h hq (by unfold ld; omega) rfl (by rw [ite_eq_left (by unfold ld; omega)]) (by rw [ite_eq_left (by unfold ld; omega)]) fun u y i' j' acc' b' hu h0 hy h' hs' => (A.late_waits hp hH hb hmin h0 hy h' hs').1 (by rw [hu]; unfold ld; omega)
    rw [ld_idem] at D1
    obtain ⟨hw1, hl1, hi1⟩ := isw D1
    rcases A.put_kinds hp hH hw hl with ⟨hi, -⟩ | ⟨t', x', i2, q', hq', h0', hL, ⟨h2, D'⟩ | ⟨h2, D'⟩⟩
    · exact (hlast w1 hw1 hl1 (co_in hi hl hw1 hl1 hi1)).elim
    · exact ⟨1, wv_ D', ne1⟩
    · exact (own_ D' hq' h0' (by unfold ld at hL; omega) (by decide)).elim
end Hang
end Lachesis.MoeGemmSecond
