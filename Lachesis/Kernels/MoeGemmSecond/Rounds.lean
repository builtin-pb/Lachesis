import Kernels.MoeGemmSecond.Locate

/-! # Before the loops and after them

The pair's threads meet three times: at the start, when all is set up, and when all is done. So what one of them sets up comes before the loops, and all that is done in them before what frees it.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

abbrev metW (L n : Nat) (v : Val) : Ev Loc := .acc ⟨[.cround L n], .read (.strong .acquire .cluster) (.wait (.reached 512)) v⟩

/-- When the threads of a pair wait for each other for the `n`-th time. -/
def meetAt (k : KLaunch) (c n : Nat) : Nat := if n = 0 then 1 else 2 * (n - 1) * past k c + (50 * (2 - n) + 1)

theorem meet_wait (D : Doo t x i j y e) (hn : n < 3) (hx : meetAt k t.1 n < x.at_ k t.1) : ∃ yb ib w b, ib < i ∧ yb.at_ k t.1 = meetAt k t.1 n ∧ Doo t yb ib 2 (metW (ld t.1) n w) b := by
  obtain ⟨yb, hyb, ⟨p, hp⟩, hk⟩ : ∃ yb ∈ plan t, (∃ p, yb.act = .clu none p n) ∧ yb.at_ k t.1 = meetAt k t.1 n := by
    by_cases h0 : n = 0
    · subst h0
      exact ⟨⟨0, 1, 1, .clu none 9 0⟩, by unfold plan prog start; simp, ⟨_, rfl⟩, by unfold Entry.at_ Entry.key meetAt; simp⟩
    · obtain ⟨-, yb, hyb, hp, h1, h2⟩ := has_round k t.1 (wp t) (ln t = Elected k t.1 (wp t)) n (by omega)
      exact ⟨yb, hyb, hp, by unfold Entry.at_ Entry.key meetAt; rw [h1, h2, ite_eq_right h0]⟩
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs hyb (by change yb.at_ k t.1 < _; rw [hk]; exact hx)
  have hd := hsb.is
  unfold Is at hd; rw [hp] at hd
  obtain ⟨w, hw⟩ : ∃ v', (rb.own[2]?).bind (·[0]?) = some (metW (ld t.1) n v') := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := W.there hsb hev (.inl hlt) hw
  exact ⟨yb, ib, w, b, hlt, hk, ⟨_, hsb⟩, hb⟩

/-- Every thread of the pair has come to a meeting whose wait is over. -/
theorem meet_all {w : Val} (Db : Doo t x i 2 (metW (ld t.1) n w) b) (hn : n < 3) (hc : ld u.1 = ld t.1) : ∃ ya ia y a, Doo u ya ia 2 (.acc y) a ∧ tcEv (.acc y) = false ∧ ya.at_ k u.1 + 1 = meetAt k u.1 n ∧ H.Before a b ∧ (n ≠ 0 → H.BasePath a b) := by
  obtain ⟨a, i', v, ya, ra, o, p', ha, hsa, hya, hbef, hsync⟩ := W.round_all Db.ev hc
  have hcl := clu_at _ _ _ _ hsa.mem
  unfold Cl at hcl; rw [hya] at hcl; simp only at hcl
  refine ⟨ya, i', _, a, ⟨⟨_, hsa⟩, ha⟩, rfl, ?_, hbef, fun h0 => ?_⟩
  · unfold Entry.at_ Entry.key meetAt
    rcases hcl with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;> subst h1 <;> rw [h2, h3] <;> simp
  · obtain rfl : o = .release := by rcases hcl with h | h | h <;> first | (exfalso; omega) | exact h.2.2.2
    refine (hsync (by simp [Exec.rel, Exec.acc?, ha, Op.rel]) (by simp [Exec.acq, Exec.acc?, Db.ev, Op.acq]) (.of_acc ha Db.ev (.inr ⟨?_, ?_⟩))).base (not_restrictedFence_acc ha) (not_restrictedFence_acc Db.ev)
    · simp [ScopeIncludes, scope?, acc?, ha, Op.scope?, W.clu_own ha, W.clu_own Db.ev, hc]
    · simp [ScopeIncludes, scope?, acc?, Db.ev, Op.scope?, W.clu_own ha, W.clu_own Db.ev, hc]

theorem past_big (c : Nat) : 64 * (16 * its k c) + 6400 ≤ past k c := by unfold past; omega

/-- What is set up before the loops comes before what is done in them. -/
theorem first {y1 : Access Loc Empty .thread} (D : Doo u x' i' j' (.acc y1) a) (hx' : x'.at_ k u.1 < 50) (D' : Doo t x i j y e) (hx : 51 < x.at_ k t.1) (hc : ld u.1 = ld t.1) (hy : tcEv y = false) : H.BaseCause a e := by
  obtain ⟨yb, ib, w, b, hib, hk, Db⟩ := W.meet_wait D' (n := 1) (by decide) (by simpa [meetAt] using hx)
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) hc
  have h1 : i' < ia := (W.idx D Da).2 (by simp [meetAt] at hka; omega)
  exact ((BaseCause.of_po_acc (W.po D.ev Da.ev (.inl h1)) D.ev Da.ev).path (hp (by decide))).path (W.path Db D' (.inl hib) rfl hy)

/-- What a thread did before the last meeting comes before what follows it, in every thread of the pair. -/
theorem last_own {y1 : Access Loc Empty .thread} {w : Val} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (D : Doo u x' i' j' (.acc y1) a) (hx : x'.at_ k u.1 < 2 * past k u.1) (hc : ld u.1 = ld t.1) : H.BaseCause a b := by
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) hc
  have h1 : i' < ia := (W.idx D Da).2 (by simp [meetAt] at hka; omega)
  exact (BaseCause.of_po_acc (W.po D.ev Da.ev (.inl h1)) D.ev Da.ev).path (hp (by decide))
theorem last_path {w : Val} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (D : Doo u x' i' j' y' a) (hy : tcEv y' = false) (hx : x'.at_ k u.1 < 2 * past k u.1) (hc : ld u.1 = ld t.1) : H.BasePath a b := by
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) hc
  exact (W.path D Da (.inl ((W.idx D Da).2 (by simp [meetAt] at hka; omega))) hy hy2).trans (hp (by decide))

/-- A wait of the loops, of a thread that has come to the last meeting. -/
theorem last_wait {w : Val} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (hc : ld u.1 = ld t.1) {w' : Wd} (hw : w'.Ok) (hb : u.1.val = w'.blk) (hl : wp u = 0 → Lead u) (hd : w'.Due m u) (hn : 64 * w'.step m + w'.skew < past k u.1) : ∃ q, (bars k d runs P ts H).wait w' m q ∧ H.BasePath q b := by
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) hc
  obtain ⟨q, iq, xq, s, v, hq, hi, h1, h2, Dq⟩ := W.waited Da hw hb hl hd fun x' h h' => by unfold Entry.at_ Entry.key at hka ⊢; simp [meetAt] at hka; rw [h, h']; omega
  exact ⟨q, hq, (W.path Dq Da (.inl hi) rfl hy2).trans (hp (by decide))⟩

/-- A store warp's lane of a block. -/
theorem storer (c : Nat) (hc : c < 148) : ∃ u : Thread k, u.1.val = c ∧ wp u = 4 := by
  obtain ⟨u, h1, h2⟩ := W.thread c 128 hc (by omega)
  exact ⟨u, h1, by change u.2.val / 32 = 4; omega⟩

/-- A copy or a product into Tensor Memory is over at its tile's commit. -/
theorem worked {b1 : Access Loc E .unit} {c' : AsyncOp} {it : Nat} (D : Doo u x' i' 0 (.issue c') i0) (hw : wp u = 1) (hl : Lead u) (hcm : c'.committed = true) (hx : x'.ph = 1 ∧ x'.n < 64 * (16 * it + 15) + 20) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false)
    (hq : (bars k d runs P ts H).wait (.tfull c (it % 2)) m q) (hj : it / 2 < m) (hc : u.1.val = ld c) : H.BaseCause e q := by
  obtain ⟨u', xa, i1, i2, a, v, h1, h2, hl', hph, hn, D', ha, hp⟩ := W.heard_tfull hq hj
  obtain rfl : u' = u := W.lead_ext hl' hl (by omega) (by omega)
  refine (CompletedBy.reach ⟨by simp [Exec.obj, acc?, he, ho], .inr ⟨i0, c', ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩, ?_⟩⟩).path hp
  simp only [TrackedByArm, ha]
  exact ⟨W.po D.ev D'.ev (.inl ((W.idx D D').2 (lt_at hx.1 hph (by omega)))), .inl ⟨by simp [asyncOp, D'.ev], hcm⟩⟩

theorem last_work {w : Val} {b1 : Access Loc E .unit} {c' : AsyncOp} {it : Nat} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (D : Doo u x' i' 0 (.issue c') i0) (hw : wp u = 1) (hl : Lead u) (h2 : u.1.val % 2 = 0) (hcm : c'.committed = true) (hx : x'.ph = 1 ∧ x'.n < 64 * (16 * it + 15) + 20) (hit : it < its k u.1)
    (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hc : ld u.1 = ld t.1) : H.BaseCause e b := by
  obtain ⟨v, hv1, hv2⟩ := W.storer u.1 (W.set.cta u)
  have hb := W.past_big v.1
  rw [hv1] at hb
  obtain ⟨q, hq, hp⟩ := W.last_wait Db (u := v) (by rw [hv1]; exact hc) (w' := .tfull u.1 (it % 2)) (m := it / 2 + 1) (Nat.mod_lt _ (by decide)) hv1 (by omega) ⟨by omega, it / 2, rfl, by rw [hv1]; omega⟩ (by simp only [Wd.step, Wd.skew]; rw [hv1]; omega)
  exact (W.worked D hw hl hcm hx he ho hq (by omega) (by unfold ld; omega)).path hp

/-- What signals a barrier of another block than its issuer's is waited for there. -/
theorem last_sig {w : Val} {up : Upd} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (h : Hit k d runs P ts H u x' c o up e i0) (hne : u.1.val ≠ c) (hc : ld u.1 = ld t.1) : H.BaseCause e b := by
  obtain ⟨w', m, p, hw, hat, hb1, ho, hu, hp, hl⟩ := W.seat h
  subst hb1 ho hu
  have hlt := (W.hit_lt h).1
  have hr := (W.hit_lt h).2
  have hun := W.arr_of hw h
  obtain ⟨m', p', harr, -, -, hat', -⟩ := hun
  obtain ⟨rfl, rfl⟩ := Wd.At.inj hw hat hat'
  have fin {v : Thread k} (hv : ld v.1 = ld t.1) (hb : v.1.val = w'.blk) (hl : wp v = 0 → Lead v) {q : E} {n : Nat} (hq : (bars k d runs P ts H).wait w' n q) (hj : m < n) (hpq : H.BasePath q b) (hs : ∀ L s, w' = .full L s → p ≠ 1) : H.BaseCause e b := by
    obtain ⟨u2, xa, a, i2, hat2, hh, hl2, -, h5⟩ := W.heard hq hj hp
    obtain ⟨m2, p2, harr2, -, -, hat2', -⟩ := W.arr_of hw hh
    obtain ⟨rfl, rfl⟩ := Wd.At.inj hw hat2 hat2'
    rw [W.rules.unique harr harr2]
    exact BasePath.reach ((h5 hs).2.trans hpq)
  have hb1 := W.past_big (k := k) (d := d) t.1
  have hits (c1 : Nat) (h : ld c1 = ld t.1) : its k c1 = its k t.1 ∧ past k c1 = past k t.1 := by have := W.its_ld h; exact ⟨this, by unfold past; rw [this]⟩
  have own {y1 : Access Loc Empty .thread} {i' j' : Nat} (D : Doo u x' i' j' (.acc y1) e) (hx : x'.ph = 1) (hn : x'.n < past k u.1) : H.BaseCause e b := W.last_own Db D (by unfold Entry.at_ Entry.key; rw [hx]; omega) hc
  unfold len at hlt
  have hbu := W.past_big (k := k) (d := d) u.1
  have hc148 := W.set.cta u
  have key (hu01 : wp u = 0 ∧ (∃ i r, Seen k d runs P ts u i x' r ∧ ∃ n o0 f0, x'.act = .load n o0 w'.blk w'.off f0) ∨ wp u = 1) : H.BaseCause e b := by
    cases w' with
    | full L s =>
      simp only [Wd.Ok, Wd.blk, Wd.off] at hw hne hat hu01
      obtain ⟨hph, h1, h2⟩ := hat
      have h0 : wp u = 0 := by rcases h2 with h | h | ⟨_, _, h⟩ <;> omega
      have hp1 : p ≠ 1 ∧ x'.n / 64 = 8 * m + s := by
        rcases h2 with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨j, hj, -, h, h'⟩
        · exfalso
          obtain ⟨-, i, r, hs, n, o0, _, ha⟩ := hu01.resolve_right (by omega)
          obtain ⟨-, -, -, g, hg, β, hβ, hn, -⟩ := at_load (stands _ _ _ _ hs.mem) ha
          omega
        · omega
        · omega
      clear h2 hu01
      rw [ite_eq_left (by omega)] at hlt
      obtain ⟨v, hv1, hv2⟩ := W.thread L 32 (by unfold ld at h1; omega) (by omega)
      have hv3 : wp v = 1 := by change v.2.val / 32 = 1; omega
      have hv4 : ld v.1 = ld t.1 := by rw [hv1, ← h1, ld_idem]; exact hc
      have hv5 : its k v.1 = its k u.1 := W.its_ld (hv4.trans hc.symm)
      have hv6 := W.past_big (k := k) (d := d) v.1
      obtain ⟨q, hq, hpq⟩ := W.last_wait Db (u := v) hv4 (w' := .full L s) (m := m + 1) hw hv1 (by omega) ⟨hv3, m, rfl, by omega⟩ (by simp only [Wd.step, Wd.skew]; omega)
      exact fin hv4 hv1 (by omega) hq (Nat.lt_succ_self _) hpq fun _ _ _ => hp1.1
    | sf c s => exact (hne hat.2.1).elim
    | empty c s =>
      simp only [Wd.Ok, Wd.blk] at hw hne hat
      obtain ⟨hph, h1, h2, h3, h4, h5⟩ := hat
      rw [ite_eq_left (by omega)] at hlt
      have hcc : c % 2 = 1 := by unfold ld at h1; omega
      obtain ⟨v, hv1, hv2, hv3⟩ := W.copier (runs := runs) c (by unfold ld at h1; omega)
      have hv4 : ld v.1 = ld t.1 := by rw [hv1, ← h1]; exact hc
      have hv5 : its k v.1 = its k u.1 := W.its_ld (hv4.trans hc.symm)
      have hv6 := W.past_big (k := k) (d := d) v.1
      by_cases hm : 8 * (m + 1) + s < 16 * its k v.1
      · obtain ⟨q, hq, hpq⟩ := W.last_wait Db (u := v) hv4 (w' := .empty c s) (m := m + 1) hw hv1 (fun _ => hv3) ⟨hv2, hm⟩ (by simp only [Wd.step, Wd.skew]; omega)
        exact fin hv4 hv1 (fun _ => hv3) hq (Nat.lt_succ_self _) hpq nofun
      · obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hpa⟩ := W.meet_all Db (by decide) hv4
        have hmem : (⟨1, 64 * (16 * its k v.1 + s), 6, .wait (emptyAt s) (odd (2 * its k v.1)) .cta⟩ : Entry) ∈ plan v := by
          have hl' : ln v = Elected k v.1 (wp v) := hv3
          rw [hv2] at hl'
          unfold plan prog main MoeGemmSecond.only
          rw [hv2]
          simp only [↓reduceIte, hl', hv1, hcc, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
          exact .inr (.inr (.inl (.inr ⟨s, hw, rfl⟩)))
        have hm7 : 2 * its k v.1 = m + 1 := by omega
        rw [hm7] at hmem
        obtain ⟨⟨_, hsa⟩, hea⟩ := id Da
        obtain ⟨q, iq, w1, hq, hi, ⟨_, hsq⟩, hev, -, -⟩ := W.prior (w := .empty c s) (m := m + 1) hw hmem rfl ⟨rfl, hv1, hv2, by simp only; omega⟩ hsa hea (by
          change Entry.at_ _ _ _ < ya.at_ k v.1
          simp [meetAt] at hka; unfold Entry.at_ Entry.key at hka ⊢; simp only; omega)
        exact fin hv4 hv1 (fun _ => hv3) hq (Nat.lt_succ_self _) ((W.path ⟨⟨_, hsq⟩, hev⟩ Da (.inl hi) rfl hy2).trans (hpa (by decide))) nofun
    | tfull c s =>
      simp only [Wd.Ok, Wd.blk] at hw hne hat
      obtain ⟨hph, h1, h2, h3, h4, h5⟩ := hat
      rw [ite_eq_left (by omega)] at hlt
      obtain ⟨v, hv1, hv2⟩ := W.storer c (by unfold ld at h1; omega)
      have hv4 : ld v.1 = ld t.1 := by rw [hv1, ← h1]; exact hc
      have hv5 : its k v.1 = its k u.1 := W.its_ld (hv4.trans hc.symm)
      have hv6 := W.past_big (k := k) (d := d) v.1
      obtain ⟨q, hq, hpq⟩ := W.last_wait Db (u := v) hv4 (w' := .tfull c s) (m := m + 1) hw hv1 (by omega) ⟨by omega, m, rfl, by omega⟩ (by simp only [Wd.step, Wd.skew]; omega)
      exact fin hv4 hv1 (by omega) hq (Nat.lt_succ_self _) hpq nofun
    | tempty c s => obtain ⟨-, -, h2, -⟩ := hat; omega
  generalize w'.mode.upd p = up at h
  cases h with
  | own hs ha he => exact own ⟨⟨_, hs⟩, he⟩ hat.1 (by split at hlt <;> omega)
  | sig hs ha hi he => exact key (.inl ⟨(at_load (stands _ _ _ _ hs.mem) ha).1, _, _, hs, _, _, _, ha⟩)
  | com hs ha hc' hi he => exact key (.inr (at_commit (stands _ _ _ _ hs.mem) ha).1)
end Play
end Lachesis.MoeGemmSecond
