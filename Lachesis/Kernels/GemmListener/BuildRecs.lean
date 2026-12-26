import Kernels.GemmListener.BuildBase

/-! # Records by their entries, and who is elected -/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

section
variable {T : Track k d runs st a N} {t : Thread k} {i i' j n : Nat} {x y : Entry} {r : Rec} {e : E}

/-- A record of an entry that is no meeting is made as it says. -/
theorem Track.plain_rec (h : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hx : x.act.isMeet = false) (h1 : (∀ n, x.act ≠ .row n) ∧ (∀ n, x.act ≠ .colOne n) ∧ (∀ j X Y Z, x.act ≠ .store j X Y Z)) : ∃ m m' q q', Did k d t.1 (wp t) (ln t) x.i m x.act q r m' q' := by
  obtain ⟨-, -, hm⟩ := Track.made h hr
  cases hm with
  | did _ hd => exact ⟨_, _, _, _, hd⟩
  | stray _ _ h => rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> [exact (h1.1 _ h).elim; exact (h1.2.1 _ h).elim; exact (h1.2.2 _ _ _ _ h).elim]

theorem Track.wait_rec {o : Nat} {b : Bool} {rd : Rd} {sc : Scope} (h : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hx : x.act = .wait o b rd sc) :
    ∃ v u, r = ⟨[[.acc ⟨mb t.1 o, .read (.strong .relaxed sc) (.test (.parity b)) v⟩], [.acc ⟨mb t.1 o, .read (.strong rd sc) (.wait (.parity b)) u⟩]], []⟩ := by
  obtain ⟨m, m', q, q', hd⟩ := Track.plain_rec h hr (by rw [hx]; rfl) (by rw [hx]; exact ⟨nofun, nofun, nofun⟩)
  rw [hx] at hd
  cases hd with
  | wait => exact ⟨_, _, rfl⟩
  | bad h => cases h
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
theorem Track.arrive_rec {r' o tx : Nat} {wr : Wr} {sc : Scope} (h : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hx : x.act = .arrive r' o tx wr sc) :
    ∃ v, r = ⟨[[.acc ⟨mb (bl k t.1 r') o, .rmw (.strong (.relaxed, wr) sc) (.mb 1 (tx : Nat)) (some .ret) v⟩]], []⟩ := by
  obtain ⟨m, m', q, q', hd⟩ := Track.plain_rec h hr (by rw [hx]; rfl) (by rw [hx]; exact ⟨nofun, nofun, nofun⟩)
  rw [hx] at hd
  cases hd with
  | arrive => exact ⟨_, rfl⟩
  | bad h => cases h
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
theorem Track.fence_rec {f : Fence} (h : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hx : x.act = .fence f) : r = ⟨[[.fence f]], []⟩ := by
  obtain ⟨m, m', q, q', hd⟩ := Track.plain_rec h hr (by rw [hx]; rfl) (by rw [hx]; exact ⟨nofun, nofun, nofun⟩)
  rw [hx] at hd
  cases hd with
  | fence => rfl
  | bad h => cases h
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
theorem Track.init_rec {o cnt : Nat} (h : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hx : x.act = .init o cnt) : ∃ n : MbCount, n.1 = cnt ∧ r = ⟨[[.acc ⟨mb t.1 o, .fresh n⟩]], []⟩ := by
  obtain ⟨m, m', q, q', hd⟩ := Track.plain_rec h hr (by rw [hx]; rfl) (by rw [hx]; exact ⟨nofun, nofun, nofun⟩)
  rw [hx] at hd
  cases hd with
  | init n hn => exact ⟨n, hn, rfl⟩
  | bad h => cases h
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
theorem Track.ask_rec {s : Nat} (h : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hx : x.act = .ask s) : ∃ (n : Nat) (u : Nat → Val), r = ⟨[(List.range 4).map fun _ => .issue (.tryCancel n)], (List.range 4).map fun r => [⟨by_ (bl k t.1 r) (respAt s) 16, .write .weak n⟩, .signal (mb (bl k t.1 r) (ansAt s)) (.mb 0 (-16)) (u r)]⟩ := by
  obtain ⟨m, m', q, q', hd⟩ := Track.plain_rec h hr (by rw [hx]; rfl) (by rw [hx]; exact ⟨nofun, nofun, nofun⟩)
  rw [hx] at hd
  cases hd with
  | ask => exact ⟨_, _, rfl⟩
  | bad h => cases h
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
theorem Track.answer_rec {s v : Nat} (h : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hx : x.act = .answer s v) : ∃ u, r = ⟨[[.acc ⟨by_ t.1 (respAt s) 16, .read .weak .ret u⟩]], []⟩ := by
  obtain ⟨m, m', q, q', hd⟩ := Track.plain_rec h hr (by rw [hx]; rfl) (by rw [hx]; exact ⟨nofun, nofun, nofun⟩)
  rw [hx] at hd
  cases hd with
  | answer => exact ⟨_, rfl⟩
  | bad h => cases h
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

variable (V : View k d runs st H) (hh : Heeded runs st H a) {S : Nat → Nat → Prop}
include V hh

/-- **As far as a thread has come, it goes by 0 for the base of Tensor Memory**, and has missed no meeting. -/
theorem clean (hf : Nears runs H t i) (hi : i ≤ (T.P t).length) : (T.told t i).ptr = 0 ∧ (T.told t i).slip = 0 :=
  Track.zero V hi fun _ h _ ht ha => base_zero V hh ht ha (hf.le h)

/-- What a unit's access is. -/
theorem unit_at (T : Track k d runs st a N) {i0 : E} {b : Access Loc E .unit} (hev : H.ev e = .unit i0 b) : ∃ (t : Thread k) (i : Nat) (x : Entry) (o : AsyncOp) (r : Rec) (u n : Nat) (b0 : Access Loc Nat .unit) (name : E → Name (Thread k) Loc),
    H.ev i0 = .own t (t, i) 0 (.issue o) ∧ T.tag t i = some x ∧ (runs t)[i]? = some r ∧ (r.own[0]?).bind (·[u]?) = some (.issue o) ∧ (r.unit[u]?).bind (·[n]?) = some b0 ∧ (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i u)⟩ ∧
      name i0 = .own t i 0 u ∧ name e = .unit t i u n ∧ Function.Injective name ∧ (∀ e, (k.prog d).evAt runs (name e) = some ((H.ev e).mapE name)) ∧ UAcc k d t.1 (ln t) x.act b0 := by
  obtain ⟨-, t, i, x, y, h1, ht, ⟨o, r, u, n, b0, name, rfl, h⟩ | ⟨h, -⟩⟩ := touch_unit (T := T) V hh hev
  · exact ⟨t, i, x, o, r, u, n, b0, name, h1, ht, h⟩
  · exact (h (clean V hh (.of h1) (Track.tag_lt_len ht).le).1).elim

/-- The lanes' lists agree in the opening, and wherever their meetings do. -/
theorem same_of (h : ∀ {u u' : Thread k}, S u.1 (wp u) → u.1 = u'.1 → wp u = wp u' → ∀ {x y : Entry}, x ∈ plan a N u → y ∈ plan a N u' → x.act.isMeet = true → y.act.isMeet = true → x.m = y.m → x = y) : Same T H S :=
  ⟨h, fun _ _ _ _ hf hi ht ha => base_zero V hh ht ha (hf.le hi)⟩

/-- **After its warp's first election a thread knows whether it is the lane.** -/
theorem flag_at (hS : Same T H S) (h0 : T.tag t i' = some elect0) (hi : i' < i) (hle : i ≤ (T.P t).length) (hf : Nears runs H t i) (hv : ∀ i1 < i, ∀ z, T.tag t i1 = some z → z.v = 0 ∨ S t.1 (wp t)) :
    (T.told t i).fl = decide (ln t = el t) := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases ht : T.tag t i with
    | none =>
      rw [Track.told, toldAt_stay ht]
      have hlt : i' < i := by rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl; exact h; rw [h0] at ht; cases ht
      exact ih hlt (by omega) (hf.le (by omega)) fun i1 h1 => hv i1 (by omega)
    | some z =>
      obtain ⟨r, hr⟩ := Track.tag_rec ht
      have hz := hv i (by omega) z ht
      have hz0 := zero_at V hh hS (.inl ht) (hf.le (by omega)) hz
      have old (hne : z.act ≠ .elect) : (T.told t i).fl = decide (ln t = el t) := by
        have hlt : i' < i := by rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl; exact h; rw [h0] at ht; cases ht; exact (hne rfl).elim
        exact ih hlt (by omega) (hf.le (by omega)) fun i1 h1 => hv i1 (by omega)
      obtain ⟨-, -, hm⟩ := Track.made ht hr
      cases hm with
      | stray _ _ hx => rw [hx.2]; exact old (by rcases hx.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> rw [h] <;> nofun)
      | did hmm hd _ _ =>
        rw [hz0.2, Nat.add_zero] at hmm; subst hmm
        have hfl (hs : z.act.isMeet = true) : r.fails = false := fine_at V hh hS ht hs hz hr hf
        by_cases he : z.act = .elect
        · have := hfl (by rw [he]; rfl)
          rw [he] at hd; exact hd.elected this
        · refine ((hd.keeps hz0.1).2.2 he ?_).trans (old he)
          cases hs : z.act.isMeet with
          | true => exact .inl (hfl hs)
          | false => exact .inr rfl

/-- **An entry of the list was done, if it was the thread's to do** and the thread has come past it. -/
theorem done_at (hS : Same T H S) (h : T.Came t i x) (hf : Nears runs H t i) (hv : x.v = 0 ∨ S t.1 (wp t)) (hy : y ∈ plan a N t) (hl : y.lt x) (hd : y.lead = true → ln t = el t) : ∃ i' < i, T.tag t i' = some y := by
  have h0 := Track.lt_all (a := a) (N := N) V t
  have hvz {z : Entry} (hz : z.lt x) : z.v = 0 ∨ S t.1 (wp t) := hv.imp_left fun h => by unfold Entry.lt at hz; omega
  have fin {i' : Nat} (h1 : T.tag t i' = some y) : ∃ i' < i, T.tag t i' = some y := by
    refine ⟨i', ?_, h1⟩
    rcases h with h | ⟨rfl, -⟩
    · exact (Track.lt_iff V h1 h).2 hl
    · exact Track.tag_lt_len h1
  rcases (T.path t).placed h0 hy with ⟨i', h1⟩ | ⟨i', h1, h2, h3, h4⟩ | h1 | ⟨hF, i1, z, r, h1, h2, h3, h4, h5⟩
  · exact fin h1
  · exfalso
    have hle : i' ≤ i := by
      rcases h with h | ⟨rfl, -⟩
      · by_contra hn; exact Entry.lt_asymm hl ((h4 h).1 (by omega))
      · exact h1
    have he0 := elect0_lt hy h2
    obtain ⟨i0, -, ht0⟩ := h.all V elect0_mem (Entry.lt_trans he0 hl) rfl
    have := flag_at V hh hS ht0 ((h4 ht0).2 he0) h1 (hf.le hle) fun i1 h1 z hz => hvz (Entry.lt_trans ((h4 hz).1 h1) hl)
    rw [Track.told, h3] at this
    exact absurd (hd h2) (by simpa using this)
  · exfalso
    rcases h with h | ⟨-, F', _, _, _, _, hF, -⟩
    · exact Entry.lt_asymm hl ((T.path t).tag_end h0 h h1)
    · rw [hF] at h1
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact Entry.lt_irrefl hl
      · exact Entry.lt_asymm hl ((T.path t).end_lt h0 hF h1)
  · exfalso
    rcases h with h | ⟨-, F', _, _, _, _, hF', -⟩
    · have hle : i ≤ i1 := by by_contra hn; have := h5 i (by omega); rw [show tagAt (T.ts t) i = some x from h] at this; cases this
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · exact Entry.lt_asymm hl (Entry.lt_trans ((Track.lt_iff V h h1).1 hlt) h4)
      · have := h.symm.trans h1; cases this; exact Entry.lt_asymm hl h4
    · rw [hF] at hF'; cases hF'
/-- And only the elected lane does what one lane does. -/
theorem lead_at (hS : Same T H S) (h : T.tag t i = some x) (hf : Nears runs H t i) (hv : x.v = 0 ∨ S t.1 (wp t)) (hl : x.lead = true) : ln t = el t := by
  obtain ⟨r, hr⟩ := Track.tag_rec h
  obtain ⟨-, h1, -⟩ := Track.made h hr
  have he0 := elect0_lt (Track.mem h) hl
  obtain ⟨i0, hi0, ht0⟩ := Track.Came.all V (.inl h) elect0_mem he0 rfl
  have := flag_at V hh hS ht0 hi0 (Track.tag_lt_len h).le hf fun i1 h1 z hz => hv.imp_left fun hx => by have := (Track.lt_iff V hz h).1 h1; unfold Entry.lt at this; omega
  rw [h1 hl] at this
  exact of_decide_eq_true this.symm
end
end Lachesis.GemmListener
