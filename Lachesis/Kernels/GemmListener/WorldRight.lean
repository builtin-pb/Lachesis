import Kernels.GemmListener.WorldTold

/-! # The `World` of an execution whose threads were told the same is right -/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {ans : Nat → Nat → Nat} {sq : Nat → Nat}

/-- The execution with the lists that its threads follow. -/
noncomputable def View.world (V : View k d runs st H) (T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)) (hv : ∀ L, Visits (ans L) (sq L)) : World k d E where
  runs := runs
  H := H
  ans := ans
  sq := sq
  tag := T.mark
  told := T.told
  set := V.set
  he := V.he
  ha := V.ha
  back := V.back
  units := V.units
  visits := hv

section
variable {T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)} (V : View k d runs st H) (C : Common runs st H ans) (hv : ∀ L, Visits (ans L) (sq L)) {t u : Thread k} {i i' j n v L m : Nat} {x y : Entry} {r : Rec} {e : E} {z : Ev Loc}
include V C hv

theorem to_rcd (ht : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hg : Gone runs H t i) : (V.world T hv).Rcd t i x r :=
  let ⟨h0, hd, _⟩ := rec_did V C hv ht hr hg
  ⟨mark_iff.2 (.inl ht), hr, hd, h0⟩

theorem to_over (h : T.Came t i x) (hf : Nears runs H t (i + 1)) : ∃ r, (V.world T hv).Over t i x r := by
  obtain ⟨r, ht, hr, hn, ha⟩ := gone_by V C hv h hf
  exact ⟨r, to_rcd V C hv ht hr ((hf.le (Nat.le_succ _)).gone V), hn, ha⟩

/-- Whatever stands on the list before an entry that a thread has come to, and is the thread's to do, is over. -/
theorem to_past (h : T.Came t i x) (hf : Nears runs H t i) (hy : y ∈ (V.world T hv).prog t) (hd : Does t y) (hl : y.lt x) : ∃ (i' : Nat) (r : Rec), i' < i ∧ (V.world T hv).Over t i' y r := by
  obtain ⟨i', hi, ht⟩ := done_at V C.told (same_all V C) h hf (.inr trivial) hy hl hd
  obtain ⟨r, hr⟩ := to_over V C hv (.inl ht) (hf.le hi)
  exact ⟨i', r, hi, hr⟩

/-- Who uses a warp's word is at the entry of that meeting. -/
theorem meet_at_ (h : T.Came t i x) {b : Access Loc Empty .thread} (hev : H.ev e = .own t (t, i) j (.acc b)) (hb : b.fp = [.meet t.1 (wp t) full m]) : x.act.isMeet = true ∧ m = x.m := by
  have hin := inside (T := T) V C.told hev
  rcases h with ht | ⟨rfl, h⟩
  · obtain ⟨r, hr⟩ := Track.tag_rec ht
    obtain ⟨h0, ⟨m', hd⟩, -⟩ := rec_did V C hv ht hr ((Nears.of hev).gone V)
    obtain ⟨i1, n, r', h1, hr', hz⟩ := V.he.own_at hev
    cases h1; cases hr.symm.trans hr'
    obtain ⟨st0, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
    have hA := hd.acc h0 (List.mem_of_getElem? h1) (List.mem_of_getElem? h2)
    generalize x.act = y at hA
    have no {c o n : Nat} (h : by_ c o n = [.meet t.1 (wp t) full m]) : False := by
      obtain ⟨p, h, -⟩ := mem_by.1 (h ▸ List.mem_singleton_self _); rw [sm_eq] at h; cases h
    cases hA
    case meetA h => cases hb; exact ⟨h, rfl⟩
    case meetW h => cases hb; exact ⟨h, rfl⟩
    case cells => obtain ⟨_, _, _, -, h⟩ := (‹∀ l ∈ _, ∃ c' r q, Pair k _ c' ∧ l = .cell c' r q›) _ (hb ▸ List.mem_singleton_self _); cases h
    case scale => obtain ⟨⟨_, _, h⟩, -⟩ := (‹_ ∧ ∀ l ∈ _, Given k d l›).2 _ (hb ▸ List.mem_singleton_self _); cases h
    all_goals first | (cases hb; done) | exact (no hb).elim
  · rcases hin with hlt | ⟨-, y, _, _, hy, -, hs, -, -, -, ⟨_, _, h⟩ | ⟨_, h⟩⟩
    · exact absurd hlt (Nat.lt_irrefl _)
    · cases h
    · cases h; cases hb
      cases came_eq hy (.inr ⟨rfl, h⟩); exact ⟨hs, rfl⟩

/-- **All that happens is on the lists.** -/
theorem View.right : (V.world T hv).Right where
  own {e t q j y} hev := by
    obtain ⟨i, n, r, rfl, hr, hz⟩ := V.he.own_at hev
    refine ⟨i, r, n, rfl, hr, hz, ?_⟩
    rcases inside (T := T) V C.told hev with hlt | ⟨-, x, r', n', hx, -, hs, hr', -, hb, h⟩
    · cases ht : T.tag t i with
      | none =>
        refine .inl ⟨?_, rec_quiet V C hv hlt hr ht⟩
        cases hm : T.mark t i with
        | none => exact hm
        | some x =>
          rcases mark_iff.1 hm with h | ⟨rfl, -⟩
          · rw [ht] at h; cases h
          · exact absurd hlt (Nat.lt_irrefl _)
      | some x => exact .inr (.inl ⟨x, to_rcd V C hv ht hr ((Nears.of hev).gone V)⟩)
    · cases hr.symm.trans hr'
      exact .inr (.inr ⟨x, mark_iff.2 hx, hs, hb.1, h.imp_right fun ⟨v, h⟩ => ⟨_, v, h⟩⟩)
  issue hev := by
    obtain ⟨t, i, x, o, r, u, n, b0, name, h, -⟩ := unit_at V C.told T hev
    exact ⟨t, i, o, h⟩
  asked {L v} h := by
    obtain ⟨t, i, j, e, rfl, hn, hev⟩ := C.made ((hv L).2.1 v h)
    obtain ⟨v', -, ht, rfl, -⟩ := ask_at V C T hev
    obtain rfl : v' = v := (turn_ask T V ht).symm.trans hn
    exact ⟨t, i, _, _, e, rfl, ⟨mark_iff.2 (.inl ht), hev⟩, rfl⟩
  mem {t i x j y e} D := by
    have h := mark_iff.1 D.tag
    refine ⟨h.mem, fun hl => ?_⟩
    rcases id h with ht | ⟨-, F', r, post, arg, ins, -, -, -, hs, -⟩
    · exact lead_at V C.told (same_all V C) ht (.of D.ev) (.inr trivial) hl
    · have := ((stands h.mem).1 hl).1; rw [hs] at this; cases this
  past D hx hd hl := to_past V C hv (mark_iff.1 D.tag) (.of D.ev) hx hd hl
  done D hi h := to_over V C hv (mark_iff.1 h) ((Nears.of D.ev).le hi)
  order D D' := came_lt V (mark_iff.1 D.tag) (mark_iff.1 D'.tag)
  fine := no_fail V C hv T
  start _ := rfl
  stay {t i} h := by
    refine toldAt_stay ?_
    cases ht : tagAt (T.ts t) i with
    | none => rfl
    | some x => exact absurd (h.symm.trans (mark_iff.2 (.inl ht))) nofun
  answer {t i x j s v fp u e} D hx := by
    have hx' := mark_iff.1 D.tag
    rcases hx' with ht | ⟨-, F', r, post, arg, ins, -, -, -, hs, -⟩
    swap; · rw [hx] at hs; cases hs
    obtain ⟨r, hr⟩ := Track.tag_rec ht
    obtain ⟨u', rfl⟩ := Track.answer_rec ht hr hx
    obtain ⟨i1, n, r', h1, hr', hz⟩ := V.he.own_at D.ev
    cases h1; cases hr.symm.trans hr'
    obtain ⟨rfl, rfl, rfl⟩ : j = 0 ∧ fp = by_ t.1 (respAt s) 16 ∧ u = u' := by
      rcases j with _ | j <;> rcases n with _ | n <;> simp at hz
      exact ⟨rfl, hz.1.symm, hz.2.symm⟩
    have hs : s < 2 := by have := off (Track.mem ht); rw [hx] at this; exact this
    obtain ⟨n, rfl⟩ := answer_num V C T hs D.ev
    exact ⟨n, rfl, (rec_did V C hv ht hr ((Nears.of D.ev).gone V)).2.2 s v hx _ _ rfl⟩
  sched := V.sched
  real _ _ h := real_sq V C T hv h
  request {t i x j n v e} D h := by
    obtain ⟨v', -, ht, -, rfl, -⟩ := ask_at V C T D.ev
    cases came_eq (mark_iff.1 D.tag) (.inl ht)
    cases h; rfl
  hear {t i x j m s v b} D u hc hw := by
    have hx := mark_iff.1 D.tag
    obtain ⟨hs, rfl⟩ := meet_at_ V C hv hx D.ev rfl
    obtain ⟨a, i', j', s', v', h1, h2, h3, h4⟩ := met_all V C.told (same_all V C) hx hs (.inr trivial) D.ev hc hw
    exact ⟨i', j', s', v', a, ⟨mark_iff.2 h2, h1⟩, h3, h4⟩
  heard {t i x j s v b} D u hu := by
    obtain ⟨a, i', j', v', x', h1, h2, -, h3, h4⟩ := round_all (T := T) V C.told D.ev hu
    exact ⟨i', x', j', _, v', a, ⟨mark_iff.2 (.inl h2), h1⟩, h3, h4⟩
end
end Lachesis.GemmListener
