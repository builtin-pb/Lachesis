import Kernels.MoeGemmSecond.Locate

/-! # Before the loops and after them

The pair's threads meet three times: at the start, when all is set up, and when all is done. The second meeting releases what was set up. The last holds exits until each thread has arrived. In each block, barrier 0 releases the cell accesses before deallocation.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

abbrev metW (L n : Nat) (v : Val) : Ev Loc := .acc ⟨[.cround L n], .read (.strong .acquire .cluster) (.wait (.reached 512)) v⟩

/-- When the threads of a pair wait for each other for the `n`-th time. -/
def meetAt (k : KLaunch) (c n : Nat) : Nat := if n = 0 then 1 else 2 * (n - 1) * past k c + (50 * (2 - n) + (n - 1) + 1)

theorem meet_wait (D : Doo t x i j y e) (hn : n < 3) (hx : meetAt k t.1 n < x.at_ k t.1) : ∃ yb ib w b, ib < i ∧ yb.at_ k t.1 = meetAt k t.1 n ∧ Doo t yb ib 2 (metW (ld t.1) n w) b := by
  obtain ⟨yb, hyb, ⟨p, hp⟩, hk⟩ : ∃ yb ∈ plan t, (∃ p, yb.act = .clu none p n) ∧ yb.at_ k t.1 = meetAt k t.1 n := by
    by_cases h0 : n = 0
    · subst h0
      exact ⟨⟨0, 1, 1, .clu none 8 0⟩, by unfold plan prog start; simp, ⟨_, rfl⟩, by unfold Entry.at_ Entry.key meetAt; simp⟩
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
theorem meet_all {w : Val} (Db : Doo t x i 2 (metW (ld t.1) n w) b) (hn : n < 3) (hc : ld u.1 = ld t.1) : ∃ ya ia y a, Doo u ya ia 2 (.acc y) a ∧ tcEv (.acc y) = false ∧ ya.at_ k u.1 + 1 = meetAt k u.1 n ∧ H.Before a b ∧ (n = 1 → H.BasePath a b) := by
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

/-- What is set up before the loops comes before the pair's second meeting is over. -/
theorem first_wait {w : Val} {y1 : Access Loc Empty .thread} (D : Doo u x' i' j' (.acc y1) a) (hx' : x'.at_ k u.1 < 50) (Db : Doo t x i 2 (metW (ld t.1) 1 w) b) (hc : ld u.1 = ld t.1) : H.BaseCause a b := by
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) hc
  exact (BaseCause.of_po_acc (W.po D.ev Da.ev (.inl ((W.idx D Da).2 (by simp [meetAt] at hka; omega)))) D.ev Da.ev).path (hp (by decide))

/-- What is set up before the loops comes before what is done in them. -/
theorem first {y1 : Access Loc Empty .thread} (D : Doo u x' i' j' (.acc y1) a) (hx' : x'.at_ k u.1 < 50) (D' : Doo t x i j y e) (hx : 51 < x.at_ k t.1) (hc : ld u.1 = ld t.1) (hy : tcEv y = false) : H.BaseCause a e := by
  obtain ⟨yb, ib, w, b, hib, hk, Db⟩ := W.meet_wait D' (n := 1) (by decide) (by simpa [meetAt] using hx)
  exact (W.first_wait D hx' Db hc).path (W.path Db D' (.inl hib) rfl hy)

theorem final_pos {w : Val} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) : x.at_ k t.1 = 2 * past k t.1 + 2 := by
  rcases W.evo Db.ev with ⟨x', r, j, hs, hj, ha⟩ | ⟨⟨_, h⟩, -⟩ | ⟨_, -, -, _, h⟩
  · obtain ⟨-, -, ⟨o, p, v, hx, ho⟩ | ⟨p, v, hx, ho⟩⟩ := ha.at_round rfl
    · cases ho
    · obtain ⟨⟨_, hs'⟩, -⟩ := Db
      cases hs'.tag.symm.trans hs.tag
      have hcl := clu_at _ _ _ _ hs.mem
      unfold Cl at hcl; rw [hx] at hcl
      unfold Entry.at_ Entry.key
      simp at hcl
      rw [hcl.1, hcl.2]
  · cases h
  · cases h

/-- Each thread in the same block has reached barrier 0 before the final cluster wait. -/
theorem zero_all {w : Val} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (hc : u.1.val = t.1.val) :
    ∃ ya ia v a, ya.at_ k u.1 = 2 * past k u.1 ∧ Doo u ya ia 2 (barA false t.1 v) a ∧ H.BasePath a b := by
  obtain ⟨x0, ib, v, q, n, hlt, -, -, Dq, hq⟩ := W.bar_waited Db (eight := false) (N := 0) nofun (by rw [W.final_pos Db]; simp [barAt]) rfl
  obtain ⟨ya, ia, v', a, hp, hn, Da, ha⟩ := W.bar_heard Dq hq (Fin.ext hc) nofun
  exact ⟨ya, ia, v', a, by simp [Entry.at_, Entry.key, hp, hn, barAt], Da, ha.trans (W.path Dq Db (.inl hlt))⟩

/-- The final meeting need not release for setup, already released at the second meeting. -/
theorem last_own {y1 : Access Loc Empty .thread} {w : Val} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (D : Doo u x' i' j' (.acc y1) a) (hx : x'.at_ k u.1 < 50) (hc : ld u.1 = ld t.1) : H.BaseCause a b :=
  W.first D hx Db (by rw [W.final_pos Db]; have := W.past_big t.1; omega) hc rfl

/-- A relaxed wait still holds the closing arrival, a read-modify-write. -/
theorem last_wait {w : Val} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (hc : ld u.1 = ld t.1) {w' : Wd} (hw : w'.Ok) (hb : u.1.val = w'.blk) (hl : wp u = 0 → Lead u) (hd : w'.Due m u) (hn : 64 * w'.step m + w'.skew < past k u.1) : ∃ q, (bars k d runs P ts H).wait w' m q ∧ H.Before q b := by
  obtain ⟨a, i', v, ya, ra, o, p', ha, hsa, hya, hbef, -⟩ := W.round_all Db.ev hc
  have hcl := clu_at _ _ _ _ hsa.mem
  unfold Cl at hcl; rw [hya] at hcl; simp at hcl
  have Da : Doo u ya i' 2 _ a := ⟨⟨ra, hsa⟩, ha⟩
  obtain ⟨q, iq, xq, rd, sc, v, hq, hi, h1, h2, Dq⟩ := W.waited Da hw hb hl hd fun x' h h' => by
    unfold Entry.at_ Entry.key; rw [h, h', hcl.1, hcl.2.1]; omega
  refine ⟨q, hq, Relation.TransGen.head (.inl (.inl ⟨.inl ?_, W.po Dq.ev ha (.inl hi), .inr ⟨.inl ?_, .inr (.inl ?_)⟩⟩)) hbef⟩
  · simp [Exec.blocks, acc?, Dq.ev, Op.blocks]
  · simp [Exec.Writes, acc?, ha, Op.writes]
  · simp [WriteOnly, Exec.Reads, acc?, ha, Op.reads]

/-- A store warp's lane of a block. -/
theorem storer (c : Nat) (hc : c < 148) : ∃ u : Thread k, u.1.val = c ∧ wp u = 4 := by
  obtain ⟨u, h1, h2⟩ := W.thread c 128 hc (by omega)
  exact ⟨u, h1, by change u.2.val / 32 = 4; omega⟩

/-- A remote arrival or completion signal is counted by a wait in its destination block before the pair finishes. The EMPTY and TEMPTY waits include the drains. -/
theorem last_sig {w : Val} {up : Upd} (Db : Doo t x i 2 (metW (ld t.1) 2 w) b) (h : Hit k d runs P ts H u x' c o up e i0) (hne : u.1.val ≠ c) (hc : ld u.1 = ld t.1) : H.Before e b := by
  obtain ⟨w', m, p, hw, hat, hb, ho, hu, hp, hl⟩ := W.seat h
  subst hb ho
  have hlt := W.hit_lt h
  have hld := Wd.At.ld hw hat
  have hl' : ld w'.blk = ld t.1 := hld.symm.trans hc
  have hc148 : w'.blk < 148 := by have := W.set.cta u; unfold ld at hld; omega
  have arr : (bars k d runs P ts H).arr w' m p e := ⟨hw, u, x', _, i0, hat, h⟩
  have fin {v : Thread k} (hv : v.1.val = w'.blk) (hl : wp v = 0 → Lead v) (hd : w'.Due (m + 1) v) (hn : 64 * w'.step (m + 1) + w'.skew < past k v.1) : H.Before e b := by
    obtain ⟨q, hq, hpq⟩ := W.last_wait Db (by rw [hv, hl']) hw hv hl hd hn
    obtain ⟨a, ha, hb, -⟩ := ((W.rules.good W.ha q).wait hq).reached m (Nat.lt_succ_self _) p hp
    rw [W.rules.unique arr ha]
    exact hb.trans hpq
  have size {v : Thread k} (hv : v.1.val = w'.blk) : its k v.1 = its k u.1 ∧ 64 * (16 * its k v.1) + 6400 ≤ past k v.1 :=
    ⟨W.its_ld (by rw [hv, hld]), W.past_big v.1⟩
  have one : ∃ v : Thread k, v.1.val = w'.blk ∧ wp v = 1 := by
    obtain ⟨v, hv, hv'⟩ := W.thread w'.blk 32 hc148 (by decide)
    exact ⟨v, hv, by change v.2.val / 32 = 1; omega⟩
  unfold len at hlt
  cases w' with
  | full L s =>
    simp only [Wd.blk] at hne
    obtain ⟨-, h | ⟨hL, hu1, hu2, hn, -⟩⟩ := hat
    · exact (hne h.1).elim
    obtain ⟨v, hv, hw'⟩ := one
    obtain ⟨hi, hb⟩ := size hv
    rw [ite_eq_left (by omega)] at hlt
    exact fin hv (by omega) ⟨hw', m, rfl, by omega, by omega⟩ (by simp only [Wd.step, Wd.skew]; omega)
  | sf c s => exact (hne hat.2.1).elim
  | empty c s =>
    obtain ⟨-, -, hu2, -, hn, -⟩ := hat
    obtain ⟨v, hv, hw', hl'⟩ := W.copier c hc148
    obtain ⟨hi, hb⟩ := size hv
    rw [ite_eq_left (by omega)] at hlt
    exact fin hv (fun _ => hl') ⟨hw', by omega⟩ (by simp only [Wd.step, Wd.skew]; omega)
  | tfull c s =>
    obtain ⟨-, -, hu2, -, hn, -⟩ := hat
    obtain ⟨v, hv, hw'⟩ := W.storer c hc148
    obtain ⟨hi, hb⟩ := size hv
    rw [ite_eq_left (by omega)] at hlt
    exact fin hv (by omega) ⟨by omega, m, rfl, by omega⟩ (by simp only [Wd.step, Wd.skew]; omega)
  | tempty c s =>
    obtain ⟨-, -, hu2, hn, -⟩ := hat
    obtain ⟨v, hv, hw'⟩ := one
    obtain ⟨hi, hb⟩ := size hv
    rw [ite_eq_right (by omega)] at hlt
    exact fin hv (by omega) ⟨hw', by omega⟩ (by simp only [Wd.step, Wd.skew]; omega)
end Play
end Lachesis.MoeGemmSecond
