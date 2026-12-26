import Kernels.GemmListener.GoesHand
import Proofs.Kit.Loops

/-! # The word by which a pair hands an address on -/

namespace Lachesis.GemmListener.World
open Front Exec

variable {k : KLaunch} {d : KDecoded} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {W : World k d {e // D e}} (R : W.Right) (S : W.Stall G)
  {t u : Thread k} {i j : Nat} {x y : Entry} {a : Access Loc Empty .thread} {b : E} {L : Nat}

theorem bits_hand {E : Type} (W : World k d E) : (W.H.space (.hand L)).bits = 8 := by
  obtain ⟨_, _, _, _, _, _, _, hs, -⟩ := id W.he
  rw [hs]; rfl

/-- The lane that puts its base into the word has the pair's first block, or its second. -/
def Puts1 (W : World k d {e // D e}) (L : Nat) (w : {e // D e}) (t : Thread k) (i j n : Nat) : Prop :=
  W.Do t i (op 791 (m0 0) .alloc) j (.acc ⟨[.hand L], .write (.strong .relaxed .cluster) n⟩) w ∧ wp t = 0 ∧ ln t = 0 ∧
    (j = 5 ∧ rk k t.1 % 2 = 0 ∧ L = t.1 ∧ n % 256 = 1 ∨ j = 4 ∧ rk k t.1 % 2 = 1 ∧ L = bl k t.1 (rk k t.1 - 1) ∧ n = 0)

include R in
/-- What has been put into the word. -/
theorem put_kinds {w : {e // D e}} (hw : W.H.Writes w) (hl : W.H.In w (.hand L)) (hi : ¬W.H.IsInit w) : ∃ t i j n, Puts1 W L w t i j n := by
  obtain ⟨t, i, j, x, y, D', ht, -⟩ := R.at_ (z := .hand L) trivial hi hl
  have hk := (kind (R.mem D').1).2
  have he := D'.ev
  generalize ha : x.act = act at ht hk
  cases ht
  case putE b hl0 hr hb => obtain ⟨hw, rfl⟩ := hk; rw [hw] at D'; exact ⟨t, i, 5, _, D', hw, hl0, .inl ⟨rfl, hr, rfl, by omega⟩⟩
  case putO hl0 hr => obtain ⟨hw, rfl⟩ := hk; rw [hw] at D'; exact ⟨t, i, 4, _, D', hw, hl0, .inr ⟨rfl, hr, rfl, rfl⟩⟩
  all_goals simp [Exec.Writes, acc?, he, Op.writes] at hw

theorem Puts1.val {w : {e // D e}} {t : Thread k} {i j n : Nat} (h : Puts1 W L w t i j n) : W.H.wv w = .num n := by simp [Exec.wv, acc?, h.1.ev]
theorem Puts1.is {w : {e // D e}} {t : Thread k} {i j n : Nat} (h : Puts1 W L w t i j n) : W.H.Writes w ∧ W.H.In w (.hand L) ∧ ¬W.H.IsInit w :=
  ⟨by simp [Exec.Writes, acc?, h.1.ev, Op.writes], by simp [Exec.In, Exec.fp, h.1.ev, Ev.fp], not_init_own h.1.ev⟩

include R in
/-- The first block's lane puts its base there once. -/
theorem put_one {w w' : {e // D e}} {n n' : Nat} (D1 : W.Do t i (op 791 (m0 0) .alloc) 5 (.acc ⟨[.hand L], .write (.strong .relaxed .cluster) n⟩) w) (D2 : W.Do t i (op 791 (m0 0) .alloc) 5 (.acc ⟨[.hand L], .write (.strong .relaxed .cluster) n'⟩) w') : w = w' := by
  obtain ⟨t1, i1, j1, x, y, D3, -, ⟨r, m, hc, -⟩ | h⟩ := R.at_ (z := .hand L) (e := w) trivial (not_init_own D1.ev) (by simp [Exec.In, Exec.fp, D1.ev, Ev.fp])
  · have he := D1.ev.symm.trans D3.ev; cases he
    have hx := D1.tag.symm.trans hc.tag; cases hx
    obtain ⟨m', hd⟩ := hc.did
    have h0 := hc.ptr
    have idx {n v : Nat} (h : (r.own[5]?).bind (·[n]?) = some (.acc ⟨[.hand L], .write (.strong .relaxed .cluster) v⟩)) : n = 0 := by
      generalize W.told t i = q0 at hd h0
      generalize W.told t (i + 1) = q1 at hd
      change Did k d t.1 (wp t) (ln t) 791 (m0 0) .alloc q0 r m' q1 at hd
      rcases n with _ | n
      · rfl
      cases hd with
      | allocLane => simp [met] at h
      | allocEven => rename_i blk _ _ _ _; cases blk <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h
      | allocOdd => simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h
      | bad => simp at h
      | loose hp => exact absurd h0 hp
    obtain ⟨name, inj, -, hn, -⟩ := W.he
    obtain ⟨n1, j2, a1, b1, c1⟩ := Prog.own_name hn D1.ev
    obtain ⟨n2, j3, a2, b2, c2⟩ := Prog.own_name hn D2.ev
    cases a1; cases a2
    simp only [ownAt, hc.rec_, Option.bind_some] at c1 c2
    obtain rfl := idx c1; obtain rfl := idx c2
    exact inj (b1.trans b2.symm)
  · cases h

/-- The lanes at one of the pair's two places are one. -/
theorem Puts1.same (W : World k d {e // D e}) {t t' : Thread k} (hw : wp t = 0) (hw' : wp t' = 0) (h0 : ln t = 0) (h0' : ln t' = 0) (hr : rk k t.1 % 2 = rk k t'.1 % 2)
    (hL : bl k t.1 (rk k t.1 - rk k t.1 % 2) = bl k t'.1 (rk k t'.1 - rk k t'.1 % 2)) : t = t' := by
  have r1 := W.set.rk_lt t.1; have r2 := W.set.rk_lt t'.1
  have h1 := W.set.rk_bl t.1.isLt (show rk k t.1 - rk k t.1 % 2 < 4 by omega); have h2 := W.set.rk_bl t'.1.isLt (show rk k t'.1 - rk k t'.1 % 2 < 4 by omega)
  have g1 := W.set.bl_bl t.1.isLt (show rk k t.1 - rk k t.1 % 2 < 4 by omega) (r' := 0) (by decide); have g2 := W.set.bl_bl t'.1.isLt (show rk k t'.1 - rk k t'.1 % 2 < 4 by omega) (r' := 0) (by decide)
  rw [hL] at h1 g1
  exact thread_ext (congrArg Fin.val (same_block W (g1.symm.trans g2) (by omega))) (hw.trans hw'.symm) (h0.trans h0'.symm)

/-- The word's place, by the lane's rank. -/
theorem pair_place (W : World k d {e // D e}) (t : Thread k) : (rk k t.1 % 2 = 0 → bl k t.1 (rk k t.1 - rk k t.1 % 2) = t.1) ∧ (rk k t.1 % 2 = 1 → bl k t.1 (rk k t.1 - rk k t.1 % 2) = bl k t.1 (rk k t.1 - 1)) :=
  ⟨fun h => by rw [h, Nat.sub_zero]; exact own_bl W t, fun h => by rw [h]⟩

theorem Puts1.at_ {w : {e // D e}} {t : Thread k} {i j n : Nat} (h : Puts1 W L w t i j n) : L = bl k t.1 (rk k t.1 - rk k t.1 % 2) := by
  obtain ⟨-, -, -, ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩⟩ := h
  · rw [(pair_place W t).1 h1]; exact h2
  · rw [(pair_place W t).2 h1]; exact h2

include S in
/-- A wait for a number goes when every last write of its byte lets it. -/
theorem num_goes {s : Strength Rd} {c : Cmp} {v : Val} {r : Thread k × Nat} (hev : G.ev b = .own t r j (.acc ⟨[.hand L], .read s (.wait (.cmp c 8 false 0 false)) v⟩)) (hone : ∀ w, W.H.Writes w → W.H.In w (.hand L) → (W.H.fp w)[0]? = some (.hand L))
    (hval : ∀ w, W.H.Writes w → W.H.In w (.hand L) → (∀ w', W.H.Writes w' → W.H.In w' (.hand L) → ¬W.H.co w w') → ∃ n, W.H.wv w = .num n ∧ ∀ n', n' % 256 = n % 256 → c.on 8 false n' 0 = true) : ¬G.Blocked D W.H b := by
  classical
  intro hB
  have hbits := bits_hand (L := L) W
  have hin : G.In b (.hand L) := by simp [Exec.In, Exec.fp, hev, Ev.fp]
  have hfp : G.fp b = [.hand L] := by simp [Exec.fp, hev, Ev.fp]
  obtain ⟨-, v', hret, hans⟩ := hB
  rw [hfp] at hret
  obtain ⟨w0, hi0, hl0⟩ := init_ S (.hand L)
  obtain ⟨w, h1, h2, h3⟩ := last_write W.ha (A := W.he.finite_noninitial.toFinset.filter fun w => W.H.Writes w ∧ W.H.In w (.hand L)) (l := Loc.hand L) (fun w hw hl => by
    by_cases hi : W.H.IsInit w
    · exact .inl hi
    · exact .inr (Finset.mem_filter.2 ⟨by simpa using hi, hw, hl⟩)) (fun a ha => (Finset.mem_filter.1 ha).2) hi0 hl0
  obtain ⟨n, hn, hc⟩ := hval w h1 h2 h3
  rcases hret with ⟨ho, w', l', ⟨h4, h5, h6, h7⟩, rfl⟩ | ⟨⟨n', rfl, -⟩, hpart⟩
  · obtain rfl : l' = .hand L := by rw [Exec.In, hfp] at h4; exact List.mem_singleton.1 h4
    obtain ⟨n', hn', -⟩ := hval w' h5 h6 h7
    rw [hn'] at ho; cases ho
  · have := (hpart w _ ⟨hin, h1, h2, h3⟩).2 0 0 (n % 256) rfl (hone w h1 h2) (by rw [hn, hbits]; simp [Val.part, bits])
    rw [hbits] at this
    simp [Val.part, bits] at this
    have he := hc n' this
    simp only [acc?, hev, Op.mapR, Option.map_some, Op.withVal, Option.some.injEq] at hans
    simp only [Op.answers, Cond.eval_cmp, he] at hans
    simp at hans

include R S in
/-- **The hand-over's waits.** -/
theorem Least.hand_goes {c : Cmp} {v : Val} (h : W.Least G t i x j ⟨[.hand L], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) v⟩ b) (ha : x.act = .alloc) (h0 : ln t = 0) (hL : L = bl k t.1 (rk k t.1 - rk k t.1 % 2))
    (hc : rk k t.1 % 2 = 0 ∧ c = .eq ∧ (j = 4 ∨ j = 7) ∨ rk k t.1 % 2 = 1 ∧ c = .ne ∧ j = 2) : ¬G.Blocked D W.H b := by
  have hk := (kind h.mem).2; rw [ha] at hk; obtain ⟨hw, hx⟩ := hk
  rw [hw] at hx
  have r4 := W.set.rk_lt t.1
  have eq0 : ∀ n', n' % 256 = 0 % 256 → Cmp.on .eq 8 false n' 0 = true := fun n' h => by simp [Cmp.on, Cmp.test]; omega
  have ne1 : ∀ n n', n % 256 = 1 → n' % 256 = n % 256 → Cmp.on .ne 8 false n' 0 = true := fun n n' h h' => by simp [Cmp.on, Cmp.test]; omega
  have init0 {w : {e // D e}} (hi : W.H.IsInit w) (hl : W.H.In w (.hand L)) : W.H.wv w = .num 0 := by rw [W.init_val hi hl]; rfl
  have hone : ∀ w, W.H.Writes w → W.H.In w (.hand L) → (W.H.fp w)[0]? = some (.hand L) := fun w hw hl => by
    by_cases hi : W.H.IsInit w
    · obtain ⟨l', v', hz⟩ := hi
      simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl
      simp [Exec.fp, hz, hl]
    · obtain ⟨t', i', j', n, h', -⟩ := put_kinds R hw hl hi
      simp [Exec.fp, h'.ev, Ev.fp]
  -- a store of this lane's own record after the wait is not done
  have own_ {w : {e // D e}} {t' : Thread k} {i' j' n : Nat} (P : Puts1 W L w t' i' j' n) (hr : rk k t'.1 % 2 = rk k t.1 % 2) (hj : j < j') : False := by
    obtain rfl := Puts1.same W P.2.1 hw P.2.2.1 h0 hr (P.at_.symm.trans hL)
    obtain ⟨j0, y0, e0, D0⟩ := h.do_
    rw [hx] at D0
    have hii : i' = i := by
      have : ¬(op 791 (m0 0) Act.alloc).lt (op 791 (m0 0) Act.alloc) := by unfold Entry.lt; omega
      have h1 := mt (R.order P.1 D0).1 this; have h2 := mt (R.order D0 P.1).1 this
      omega
    subst hii
    exact h.waits.1 (S.whole.before S.hang _ _ w.2 (Prog.ExecutesUpTo.order S.whole.upTo h.ev (S.part.own_iff.1 P.1.ev) (.inr ⟨rfl, hj⟩)))
  have co_in {w0 w : {e // D e}} (hw0 : W.H.IsInit w0) (hl0 : W.H.In w0 (.hand L)) (hw : W.H.Writes w ∧ W.H.In w (.hand L) ∧ ¬W.H.IsInit w) : W.H.co w0 w := W.ha.wf.co_init _ _ hw0 hw.1 ⟨_, hl0, hw.2.1⟩ (by rintro rfl; exact hw.2.2 hw0)
  -- what the pair's other lane has done
  have other {r : Nat} (hr4 : r < 4) (hL' : bl k t.1 (r - r % 2) = L) (hs1 : 1 ≤ sub j (Op.read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) v : Op Empty .thread)) :
      ∃ u i' r', rk k u.1 = r ∧ wp u = 0 ∧ ln u = 0 ∧ bl k u.1 (rk k u.1 - rk k u.1 % 2) = L ∧ clu u = clu t ∧ W.Rcd u i' (op 791 (m0 0) .alloc) r' ∧ Sound r' ∧ ∀ {j' n' : Nat} {y' : Ev Loc}, (r'.own[j']?).bind (·[n']?) = some y' →
      (∀ {j2 n2 : Nat} {a2 : Access Loc Empty .thread}, (r'.own[j2]?).bind (·[n2]?) = some (.acc a2) → a2.op.blocks = true → sub j (Op.read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) v : Op Empty .thread) ≤ sub j2 a2.op → j' < j2) →
        ∃ e, W.Do u i' (op 791 (m0 0) .alloc) j' y' e := by
    obtain ⟨u, g1, g2, g3, g4, g5, g6⟩ := alloc_thread S W t hr4
    obtain ⟨i', r', h1, h2, h3⟩ := h.done_at S hs1 g1 g6 rfl (by rw [hx]; unfold tau phase; simp [op])
    exact ⟨u, i', r', g2, g3, g4, by rw [g2, g5, W.set.bl_bl t.1.isLt hr4 (by omega)]; exact hL', g1, h1, h2, h3⟩
  refine num_goes S h.ev hone fun w hw hl hlast => ?_
  rcases hc with ⟨hr, rfl, rfl | rfl⟩ | ⟨hr, rfl, rfl⟩
  · -- the first block's lane finds the word empty
    by_cases hi : W.H.IsInit w
    · exact ⟨0, init0 hi hl, eq0⟩
    obtain ⟨t', i', j', n, P⟩ := put_kinds R hw hl hi
    rcases P.2.2.2 with ⟨rfl, h2, -⟩ | ⟨rfl, h2, -, rfl⟩
    · exact (own_ P (by omega) (by decide)).elim
    · exact ⟨0, P.val, eq0⟩
  · -- and empty again once the second block's lane has taken the address
    have s4 : sub 7 (Op.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) v : Op Empty .thread) = 4 := rfl
    obtain ⟨u, i1, r1, g1, g2, g3, g4, g5, hs1, hf, hdo⟩ := other (r := rk k t.1 + 1) (by omega) (by rw [show rk k t.1 + 1 - (rk k t.1 + 1) % 2 = rk k t.1 - rk k t.1 % 2 by omega]; exact hL.symm) (by rw [s4]; decide)
    obtain ⟨m', hd⟩ := hs1.did
    rw [g3] at hd
    obtain ⟨-, hodd, -, hlate⟩ := hd.alloc_lead hs1.ptr hf
    obtain ⟨hp4, v1, hp2⟩ := hodd (by rw [g1]; omega)
    have hpl : bl k u.1 (rk k u.1 - 1) = L := by rw [← (pair_place W u).2 (by rw [g1]; omega)]; exact g4
    rw [hpl] at hp4 hp2
    obtain ⟨w1, D1⟩ := hdo hp4 fun h hb hs => (hlate h hb (by omega)).2 (by rw [g1]; omega) (by omega)
    obtain ⟨q, D2⟩ := hdo hp2 fun h hb hs => Nat.lt_trans (by decide) ((hlate h hb (by omega)).2 (by rw [g1]; omega) (by omega))
    have P1 : Puts1 W L w1 u i1 4 0 := ⟨D1, g2, g3, .inr ⟨rfl, by rw [g1]; omega, hpl.symm, rfl⟩⟩
    by_cases hi : W.H.IsInit w
    · exact (hlast w1 P1.is.1 P1.is.2.1 (co_in hi hl P1.is)).elim
    obtain ⟨t', i', j', n, P⟩ := put_kinds R hw hl hi
    rcases P.2.2.2 with ⟨rfl, h2, hLt, hn⟩ | ⟨rfl, h2, -, rfl⟩
    · exfalso
      -- the second block's lane read what the first had put
      have hr' := D2.ev
      obtain ⟨n1, rfl, hans⟩ : ∃ n, v1 = .num n ∧ Cmp.on .ne 8 false n 0 = true := by
        have h := W.ha.waitsSatisfied q ⟨.thread, .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v1⟩ (by simp [acc?, hr', Op.mapR]) rfl
        cases v1 with
        | num n => exact ⟨n, rfl, by simpa [Op.answers, Cond.eval_cmp] using h⟩
        | _ => simp [Op.answers, Cond.cmp, Cond.eval] at h
      have hn0 : n1 % 256 ≠ 0 := by simp [Cmp.on, Cmp.test] at hans; omega
      have hrd : W.H.Reads q := by simp [Exec.Reads, acc?, hr', Op.reads]
      have hrin : W.H.In q (.hand L) := by simp [Exec.In, Exec.fp, hr', Ev.fp]
      have hrv : W.H.rv q = .num n1 := by simp [Exec.rv, acc?, hr', Op.mapR, Op.rv?]
      obtain ⟨s, hrf⟩ := W.ha.wf.rf_total q _ hrd hrin
      obtain ⟨hsw, -, hsl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
      have hret := W.ha.wf.rv_wf q hrd
      have hfr : W.H.fp q = [.hand L] := by simp [Exec.fp, hr', Ev.fp]
      rw [hrv, hfr] at hret
      have hbits := bits_hand (L := L) W
      have hpart : ∀ m, W.H.wv s = .num m → n1 % 256 = m % 256 := fun m hm => by
        rcases hret with ⟨h, -⟩ | ⟨-, hpart⟩
        · cases h
        have := (hpart s _ hrf).2 0 0 (m % 256) rfl (hone s hsw hsl) (by rw [hm, hbits]; simp [Val.part, bits])
        rw [hbits] at this
        simpa [Val.part, bits] using this
      -- its source is the first lane's store, so that one is earlier than this lane's own
      have key {s : {e // D e}} {t2 : Thread k} {i2 n2 : Nat} (P2 : Puts1 W L s t2 i2 5 n2) (hrf : W.H.rf s (.hand L) q) (hc : clu t2 = clu u) : W.H.co s w1 := by
        have hms : W.H.MorallyStrong s q := .of_acc P2.1.ev hr' (.inr ⟨by simp [ScopeIncludes, scope?, acc?, P2.1.ev, Op.scope?, W.clu_own P2.1.ev, W.clu_own hr', hc], by simp [ScopeIncludes, scope?, acc?, hr', Op.scope?, W.clu_own P2.1.ev, W.clu_own hr', hc]⟩)
        have hpp : W.H.ProxyPreserved q w1 := by
          have hp1 : W.H.BasePath q w1 := (CausalPo.ordinary (Prog.ExecutesUpTo.order W.he hr' D1.ev (.inr ⟨rfl, by decide⟩)) (by simp [tcgen05, hr']) (by simp [tcgen05, D1.ev])).base
          exact hp1.reach.one_proxy (W.ha.base_ne hp1) (by rw [proxy_own hr', proxy_own D1.ev]) (.inl (proxy_own hr'))
        have hcause : W.H.Cause s w1 := .inr (.inl ⟨q, .inl (.single ⟨.of_lone hrf fun l hl => by simpa [Exec.In, hfr] using hl, hms⟩), hpp⟩)
        exact W.ha.co_of_cause P2.is.1 P1.is.1 ⟨_, P2.is.2.1, P1.is.2.1⟩ (by rintro rfl; have := P2.1.ev.symm.trans P1.1.ev; have := (Event.own.inj this).2.2.1; omega) hcause
      have hsi : ¬W.H.IsInit s := fun hsi => hn0 (by rw [hpart 0 (init0 hsi hsl)])
      obtain ⟨t2, i2, j2, n2, P2⟩ := put_kinds R hsw hsl hsi
      rcases P2.2.2.2 with ⟨rfl, h2', -, -⟩ | ⟨rfl, -, -, rfl⟩
      · obtain rfl := Puts1.same W P2.2.1 P.2.1 P2.2.2.1 P.2.2.1 (by omega) (P2.at_.symm.trans P.at_)
        have hct : clu t2 = clu u := by
          have g := W.set.bl_bl t2.1.isLt (show rk k t2.1 - rk k t2.1 % 2 < 4 by have := W.set.rk_lt t2.1; omega) (r' := 0) (by decide)
          have g' := W.set.bl_bl u.1.isLt (show rk k u.1 - rk k u.1 % 2 < 4 by omega) (r' := 0) (by decide)
          rw [← P2.at_] at g; rw [g4] at g'; exact g.symm.trans g'
        have hii : i2 = i' := by
          have : ¬(op 791 (m0 0) Act.alloc).lt (op 791 (m0 0) Act.alloc) := by unfold Entry.lt; omega
          have h1 := mt (R.order P2.1 P.1).1 this; have h2 := mt (R.order P.1 P2.1).1 this
          omega
        subst hii
        by_cases hsw' : s = w
        · subst hsw'; exact hlast w1 P1.is.1 P1.is.2.1 (key P2 hrf hct)
        · exact absurd (put_one R P2.1 P.1) hsw'
      · exact hn0 (hpart 0 P2.val)
    · exact ⟨0, P.val, eq0⟩
  · -- the second block's lane finds the address
    have s3 : sub 2 (Op.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v : Op Empty .thread) = 3 := rfl
    obtain ⟨u, i1, r1, g1, g2, g3, g4, g5, hs1, hf, hdo⟩ := other (r := rk k t.1 - 1) (by omega) (by rw [show rk k t.1 - 1 - (rk k t.1 - 1) % 2 = rk k t.1 - rk k t.1 % 2 by omega]; exact hL.symm) (by rw [s3]; decide)
    obtain ⟨m', hd⟩ := hs1.did
    rw [g3] at hd
    obtain ⟨hev, -, -, hlate⟩ := hd.alloc_lead hs1.ptr hf
    obtain ⟨b0, hb0, hp6⟩ := hev (by rw [g1]; omega)
    have hpl : (u.1 : Nat) = L := by rw [← (pair_place W u).1 (by rw [g1]; omega)]; exact g4
    rw [hpl] at hp6
    obtain ⟨w1, D1⟩ := hdo hp6 fun h hb hs => (hlate h hb (by omega)).1 (by rw [g1]; omega)
    have P1 : Puts1 W L w1 u i1 5 (b0 + 1) := ⟨D1, g2, g3, .inl ⟨rfl, by rw [g1]; omega, hpl.symm, by omega⟩⟩
    by_cases hi : W.H.IsInit w
    · exact (hlast w1 P1.is.1 P1.is.2.1 (co_in hi hl P1.is)).elim
    obtain ⟨t', i', j', n, P⟩ := put_kinds R hw hl hi
    rcases P.2.2.2 with ⟨rfl, h2, -, hn⟩ | ⟨rfl, h2, -, rfl⟩
    · exact ⟨n, P.val, fun n' => ne1 n n' hn⟩
    · exact (own_ P (by omega) (by decide)).elim
end Lachesis.GemmListener.World
