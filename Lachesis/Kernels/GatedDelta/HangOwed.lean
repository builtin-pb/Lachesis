import Kernels.GatedDelta.HangPlace

/-! # An arrival that has not come lies behind a word at which a lane waits

Take the lane that has most ahead among the warps that share a part of
the work. Where it waits at a word, whatever its mates have not done
comes later in the script. At the last barrier no arrival is left. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol

variable {k : KLaunch} {d : KDecoded} {P : Paths k d} {bs bt : Nat → Nat → List Beat}

namespace Stall

/-- Up to the last barrier the warps 0 to 7 do all their arrivals. Where one follows the last wait before the barrier, the warp's
beats show it. -/
structure Closes (k : KLaunch) (bs : Nat → Nat → List Beat) : Prop where
  total : ∀ {c w l e}, w < 8 → ops (bs c w) = waiting (script k c w l e)
  last : ∀ {c w l e}, w < 8 → (bs c w).count (.bar .finish) = 1 ∧ ∃ A R, bs c w = A ++ .bar .finish :: R ∧ (∀ b ∈ R, b.key = true → ∃ o, b = .op o) ∧
    ((∀ {n q}, (script k c w l e)[n]? = some q → q.2.seat ≠ none → waiting ((script k c w l e).take n) + ops R < waiting (script k c w l e)) ∨
      (∃ A' m, A = A' ++ [.back m]) ∧ ∀ {n n' q q'}, (script k c w l e)[n]? = some q → (script k c w l e)[n']? = some q' → q.2.seat ≠ none → q'.2.seat ≠ none →
        waiting (script k c w l e) ≤ waiting ((script k c w l e).take n) + ops R → waiting (script k c w l e) ≤ waiting ((script k c w l e).take n') + ops R → n = n')

variable {S : Stall k d} {h : ∀ t, P.Halt S.H t} {L : Paths.Ledger h bs} {t u v : Thread k} {c : Fin k.nctas}

/-- The thread `u` waits at the place `s`. -/
structure Stands (kept : P.Kept bt) (L : Paths.Ledger h bs) (s : Place k c) (u : Thread k) : Prop where
  blk : u.1 = c
  warp : wp u = s.w
  lane : ln u = s.lane
  sel : s.Selected (Paths.Halt.journal h kept c).lead
  spot : (lined u)[lines h u]? = some (s.i, s.tick)
  word : ∃ w m, s.op = .wait w m ∧ AtWord L u w m

theorem elected_iff (kept : P.Kept bt) (hc : u.1 = c) : decide (elected u) = decide (ln u = (Paths.Halt.journal h kept c).lead (wp u)) := by
  subst hc; simp only [Paths.Halt.journal, elected, eq_comm (a := ln u)]

theorem AtWord.stands (kept : P.Kept bt) {w : MbWord} {m : Nat} (a : AtWord L u w m) (hc : u.1 = c) : ∃ s : Place k c, Stands kept L s u := by
  obtain ⟨i, z, h1, h2⟩ := a.line
  subst hc
  have := elected_iff (h := h) kept (u := u) rfl
  exact ⟨⟨wp u, ln u, decide (elected u), i, z, Nat.mod_lt _ (by decide), on_script.1 (List.mem_of_getElem? h1)⟩, rfl, rfl, rfl, ⟨S.setup.wp_lt u, this⟩, h1, w, m, h2, a⟩

theorem Stands.asked {kept : P.Kept bt} {s : Place k c} (st : Stands kept L s u) : ((lined u).filter (·.2.seat.isNone))[asks h u]? = some (s.i, s.tick) ∧ s.tick.seat = none := by
  obtain ⟨w, m, hs, -⟩ := st.word
  have none := (s.waiting hs).1
  refine ⟨?_, none⟩
  rw [asks_lines]; exact filter_at (p := (·.2.seat.isNone)) st.spot (by simp [none])

theorem owed (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (tuned : Tuned bs) (closes : Closes k bs) (kept : P.Kept bt) (L : Paths.Ledger h bs)
    {s : Place k c} {x : MbWord} {m p : Nat} (hs : s.op = .arrive x m p) (sel : s.Selected (Paths.Halt.journal h kept c).lead) (no : ¬∃ e, (Paths.Halt.journal h kept c).atEvent s e) :
    ∃ (s' : Place k c) (u : Thread k), Stands kept L s' u ∧ Earlier s'.i s'.tick s.i s.tick := by
  obtain ⟨v, vc, vw, vl⟩ := S.setup.seated c sel.1 s.lt
  have ve : decide (elected v) = s.elect := by rw [elected_iff (h := h) kept vc, vl, vw]; exact sel.2.symm
  have here : lined v = script k c s.w s.lane s.elect := by rw [lined, vc, vw, vl, ve]
  obtain ⟨n, spot⟩ := List.mem_iff_getElem?.1 (on_script.2 s.mem)
  rw [← here] at spot
  have arr : s.tick.seat ≠ none := by rw [(s.arrived hs).2.2.1]; simp
  have late : lines h v ≤ n := Nat.le_of_not_lt fun lt => no (event_of kept L vc vw vl sel spot lt)
  obtain ⟨u, uc, usq, tu, most, tip⟩ := lead (L := L) fin tuned v
  have sub := most v rfl rfl
  obtain ⟨f, fc, fw, tf⟩ := top L v
  have over := tf.over fc.symm fw.symm
  have subf := most f fc (by rw [fw])
  -- a lane whose waits and barriers are those of its warp's first is where that is
  have level (e : (rem L v).filter Beat.key = (rem L f).filter Beat.key) : rem L v = rem L f := by
    cases ef : rem L f with
    | nil => rw [ef] at over; exact List.suffix_nil.1 over
    | cons b r =>
      have key := tf.head fin tuned.takes ef
      rcases List.suffix_cons_iff.1 (ef ▸ over) with e' | e'
      · exact e'
      · have := (e'.filter Beat.key).length_le
        rw [e, ef, List.filter_cons_of_pos key, List.length_cons] at this; omega
  have finished (e : rem L v = []) : False := by
    rcases stop L v (fin v) with done | ⟨x, p, j, y, b, st⟩
    · obtain ⟨rest, e, pr⟩ := Tree.project (h v).path (P.project v)
      rw [done] at pr
      cases pr
      have := congrArg List.length e
      rw [script_map, List.length_map, List.append_nil] at this
      have lt := (List.getElem?_eq_some_iff.1 spot).1
      change (lined v).length = lines h v at this
      omega
    · obtain ⟨b', e', -⟩ := st.beat
      rw [rem, e'] at e; cases e
  have beats : (bs v.1 (wp v)).filter Beat.key = (bs u.1 (wp u)).filter Beat.key := by
    rw [uc]; exact tuned.alike _ _ _ (S.setup.wp_lt v) (S.setup.wp_lt u) usq.symm
  have count := asks_rem L v
  have count' := asks_rem L u
  rw [← ops_key, beats, ops_key, count'] at count
  have few : ops (rem L v) ≤ ops (rem L u) := by rw [← ops_key, ← ops_key (rem L u)]; exact (sub.filterMap _).length_le
  rcases tip with e | ⟨w, m', a⟩ | ⟨r, e⟩
  · rw [e] at subf sub
    exact (finished ((level ((List.suffix_nil.1 sub).trans (List.suffix_nil.1 subf).symm)).trans (by
      cases ef : rem L f with
      | nil => rfl
      | cons b r => rw [ef, List.filter_cons_of_pos (tf.head fin tuned.takes ef)] at subf; cases List.suffix_nil.1 subf))).elim
  · obtain ⟨s', st⟩ := a.stands kept (uc.trans vc)
    refine ⟨s', u, st, ?_⟩
    obtain ⟨ask, none⟩ := st.asked
    have same := squad_waits (k := k) (c := c) (l := ln u) (l' := ln v) (e := decide (elected u)) (e' := decide (elected v)) usq
    have ask' : ((lined v).filter (·.2.seat.isNone))[asks h u]? = some (s'.i, s'.tick) := by
      rw [lined, vc, ← same]; rw [lined, uc.trans vc] at ask; exact ask
    have mem : (s'.i, s'.tick) ∈ lined v := (List.mem_filter.1 (List.mem_of_getElem? ask')).1
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 mem
    have at_ := filter_at (p := fun z : Nat × Tick => z.2.seat.isNone) hq (by simp [none])
    have order := script_order k v.1 (wp v) (Nat.mod_lt v.2.1 (by decide : 0 < 32)) (decide (elected v))
    have nodup : ((lined v).filter (·.2.seat.isNone)).Nodup := (order.imp (S := (· ≠ ·)) fun {a b} h e => Earlier.irrefl a.1 a.2 (by rw [← e] at h; exact h)).filter _
    have rank : waiting ((lined v).take q) = asks h u := by
      have l1 := (List.getElem?_eq_some_iff.1 at_).1
      exact (nodup.getElem_inj_iff (hi := l1) (hj := (List.getElem?_eq_some_iff.1 ask').1)).1 ((List.getElem?_eq_some_iff.1 at_).2.trans (List.getElem?_eq_some_iff.1 ask').2.symm)
    rcases Nat.lt_trichotomy q n with lt | rfl | gt
    · exact (script_lt (Nat.mod_lt _ (by decide)) hq spot).1 lt
    · exact absurd none (by rw [(Prod.mk.inj (Option.some.inj (hq.symm.trans spot))).2]; exact arr)
    exfalso
    have le := asks_lines h v
    have := waiting_mono (xs := lined v) (show lines h v ≤ q by omega)
    have eqa : asks h v = asks h u := by omega
    obtain ⟨x, _, _, _, sk, _, now⟩ := a
    have full : (rem L v).filter Beat.key = (rem L u).filter Beat.key := by
      rw [now, List.filter_cons_of_pos rfl] at sub ⊢
      rcases List.suffix_cons_iff.1 sub with e | e
      · exact e
      · have := (e.filterMap Beat.ask).length_le
        change ops _ ≤ ops _ at this
        rw [ops_key, ops_key] at this
        have : ops (rem L u) = ops (L.due u ((h u).pre.length+1)).beats + 1 := by rw [now]; rfl
        omega
    have eqf : rem L v = rem L f := level (full.trans (List.IsSuffix.eq_of_length subf (Nat.le_antisymm subf.length_le (full ▸ (over.filter Beat.key).length_le))).symm)
    have tv : Top L v := fun w h1 h2 => by rw [eqf]; exact tf w (h1.trans fc.symm) (h2.trans fw.symm)
    rcases tv.tip fin tuned.takes with e | ⟨w', m'', a'⟩ | ⟨z, x, p, j, y, b, sb, le', sp⟩
    · rw [e, now] at full; cases full
    · obtain ⟨sv, sv'⟩ := a'.stands kept vc
      have := waiting_step sv'.spot sv'.asked.2 (show lines h v < q by omega)
      omega
    · have e1 : rem L v = .bar z :: _ := sp.now
      rw [e1, now, List.filter_cons_of_pos rfl, List.filter_cons_of_pos rfl] at full
      cases (List.cons.inj full).1
  · exfalso
    have fit := tuned.fit u.1 _ .finish (S.setup.wp_lt u) ((rem_suffix L u).subset (by rw [e]; exact .head _))
    have w8 : wp v < 8 := by
      have : wp u < 8 := by simp only [Bar.seat] at fit; split_ifs at fit <;> first | assumption | simp at fit
      by_contra ge
      have := usq; unfold squad at this; split_ifs at this <;> omega
    obtain ⟨once, A, R, eb, -, cl⟩ := closes.last (c := v.1) (l := ln v) (e := decide (elected v)) w8
    have total : _ = waiting (lined v) := closes.total (c := v.1) (l := ln v) (e := decide (elected v)) w8
    -- the lane is at the last barrier or behind it
    have near : rem L v <:+ .bar .finish :: R := by
      refine List.suffix_of_suffix_length_le (by rw [← eb]; exact rem_suffix L v) (List.suffix_append ..) (Nat.le_of_not_lt fun lt => ?_)
      have big : (Beat.bar .finish :: R) <:+ rem L v := List.suffix_of_suffix_length_le (List.suffix_append A _) (by rw [← eb]; exact rem_suffix L v) lt.le
      have u1 : (rem L u).count (.bar .finish) ≤ 1 := by
        rw [← (closes.last (c := u.1) (w := wp u) (l := 0) (e := false) (by simp only [Bar.seat] at fit; split_ifs at fit <;> first | assumption | simp at fit)).1]
        exact (rem_suffix L u).sublist.count_le _
      have cnt (l : List Beat) : l.count (.bar .finish) = (l.filter Beat.key).count (.bar .finish) := (List.count_filter (p := Beat.key) rfl).symm
      have fu : (rem L f).count (.bar .finish) = (rem L u).count (.bar .finish) := by
        refine Nat.le_antisymm (by rw [cnt, cnt (rem L u)]; exact subf.sublist.count_le _) (u1.trans ?_)
        exact Nat.le_trans (by simp) ((big.trans over).sublist.count_le (Beat.bar .finish))
      rw [cnt, cnt (rem L u), e, List.filter_cons_of_pos rfl] at fu
      rw [e, List.filter_cons_of_pos rfl] at subf
      have head := same_end subf fu
      cases ef : rem L f with
      | nil => rw [ef] at head; cases head
      | cons b r' =>
        rw [ef, List.filter_cons_of_pos (tf.head fin tuned.takes ef)] at head
        obtain ⟨rfl, -⟩ := List.cons.inj head
        have more : (Beat.bar .finish :: R) <:+ r' := by
          rcases List.suffix_cons_iff.1 (ef ▸ big.trans over) with e' | e'
          · have := over.length_le; rw [ef, ← e'] at this; omega
          · exact e'
        have := (rem_suffix L f).sublist.count_le (.bar .finish)
        have m := more.sublist.count_le (.bar .finish)
        rw [ef, fc, fw, once, List.count_cons_self] at this
        rw [List.count_cons_self] at m; omega
    have small : ops (rem L v) ≤ ops R := by
      rcases List.suffix_cons_iff.1 near with e | e
      · rw [e]; exact Nat.le_refl _
      · exact (e.filterMap _).length_le
    have most := asks_rem L v
    rw [total, asks_lines] at most
    have mono := waiting_mono (xs := lined v) late
    rcases cl with none | ⟨⟨A', m', rfl⟩, one⟩
    · have : waiting ((lined v).take n) + ops R < waiting (lined v) := none spot arr
      omega
    · have sub' : Beat.back m' :: .bar .finish :: R <:+ (L.due v 0).beats := by rw [L.first]; exact ⟨A', by simp [eb]⟩
      obtain ⟨j, lt, x', hx, good, e1, e2⟩ := L.passed sub' le_rfl near.length_le
      have tick : ∃ p, x'.act.tick = some (.arrive returned m' p) := by
        have K := hx.keeps
        generalize x'.act = a at K
        generalize L.due v j = s1, L.due v (j+1) = s2 at K e1 e2
        cases K with
        | arrive g _ _ last =>
          rcases last with rfl | ⟨rfl, e3⟩
          · rw [e1] at e2; simp at e2
          · obtain ⟨e3, -⟩ := List.cons.inj (e1.symm.trans e3); cases e3; exact ⟨_, g.1⟩
        | meet g => obtain rfl := (List.cons.inj e1).1; exact g.shape.elim
        | start => cases (List.cons.inj e1).1
        | wait => cases (List.cons.inj e1).1
        | _ => rw [e1] at e2; simp at e2
      obtain ⟨p', tick⟩ := tick
      have tag := (hx.mark ((h v).here j lt)).2.1
      obtain ⟨i2, z2, at2, op2⟩ := locateTick (on_line h v) tag (show Tree.mark (some x') = _ from tick)
      obtain ⟨pre, d1, d2, -⟩ := L.done hx.le
      have split : ops (bs v.1 (wp v)) = (((h v).tags.take j).filterMap asked).length + ops R := by
        rw [← d2]; rw [L.first] at d1; simp only at d1
        rw [ops, d1, List.filterMap_append, List.length_append, e1]; rfl
      rw [total, asks_take] at split
      have := one spot at2.spot arr (by intro no; rw [Tick.op, no] at op2; cases op2) (by change waiting (lined v) ≤ waiting ((lined v).take n) + _; omega) split.le
      have grow : ((h v).tags.take (j+1)).filterMap Tree.mark <+: (h v).tags.filterMap Tree.mark := (List.take_prefix ..).filterMap _
      have := grow.length_le
      rw [List.take_add_one, tag, List.filterMap_append, List.length_append] at this
      simp [show Tree.mark (some x') = _ from tick] at this
      unfold lines at late
      omega

end Stall
end Lachesis.GatedDelta
