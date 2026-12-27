import Kernels.GatedDelta.HangTake

/-! # What a stalled block waits for

The barriers of the start are open, and the Tensor Memory is given. Of
the four warps that have the same waits and barriers, the one with most
ahead then waits at a word of the protocol, or at the last barrier, or
is done. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {P : Paths k d} {bs : Nat → Nat → List Beat}

/-- The warps that do one part of the work together. -/
def squad (w : Nat) : Nat := if w < 4 then 0 else if w < 8 then 1 else w

/-- A wait at a word, or a barrier. -/
def Beat.key : Beat → Bool
  | .op _ | .bar _ => true
  | _ => false

/-- Every round of the barrier but one is behind it, and `Q` holds of all that is ahead of it. -/
def Opens (z : Bar) (Q : Beat → Prop) (bs : Nat → Nat → List Beat) : Prop :=
  ∀ c w, w < 12 → (z.seat w).isSome → ∃ pre rest, bs c w = pre ++ .bar z :: rest ∧ (∀ b ∈ pre, Q b) ∧ .bar z ∉ rest

/-- What the warps have ahead fits together. -/
structure Tuned (bs : Nat → Nat → List Beat) : Prop where
  fit : Members bs
  even : Even bs
  takes : Takes bs
  start : Opens .start (· = .meet) bs
  alloc : Opens .alloc (fun b => b.key = false ∨ b = .bar .start) bs
  alike : ∀ c w w', w < 12 → w' < 12 → squad w = squad w' → (bs c w).filter Beat.key = (bs c w').filter Beat.key

namespace Stall
variable {S : Stall k d} {h : ∀ t, P.Halt S.H t} {L : Paths.Ledger h bs} {t u : Thread k} {x : Tree.Item} {p j : Nat} {y : Access Loc Empty .thread} {b : S.E} {z : Bar}

/-- A lane at the word `w`. -/
def AtWord (L : Paths.Ledger h bs) (t : Thread k) (w : MbWord) (m : Nat) : Prop := ∃ x j b v, Stuck L t x 1 j ⟨mb t.1 w.off, .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩ b ∧
  x.act.tick = some (.wait w m) ∧ rem L t = .op (.wait w m) :: (L.due t ((h t).pre.length+1)).beats

/-- The lane with most ahead is done, or waits at a word or a barrier. -/
theorem Top.tip (top : Top L t) (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (takes : Takes bs) : rem L t = [] ∨ (∃ w m, AtWord L t w m) ∨
    ∃ z x p j y b, Stuck L t x p j y b ∧ 2 ≤ p ∧ L.Special t (h t).pre.length x (.bar z) := by
  rcases stop L t (fin t) with done | ⟨x, p, j, y, b, s⟩
  · exact .inl (L.over t done)
  rcases s.front fin top with ⟨w, m, h1, rfl, h2, rfl⟩ | ⟨le, b', sp⟩
  · exact .inr (.inl ⟨w, m, x, j, b, _, s, h1, h2⟩)
  cases b' with
  | bar z => exact .inr (.inr ⟨z, x, p, j, y, b, s, le, sp⟩)
  | take => exact (s.take fin takes le sp top).elim
  | meet => exact (sp.kind.1 rfl).elim
  | op o => exact (sp.kind.2 o rfl).elim
  | _ =>
    obtain ⟨pc, arg, v, -, e⟩ := sp.recd
    have own := s.own; have bl := s.blocks
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [e] at own
    have mem : (Ev.acc y : Ev Loc) ∈ _ := staged (show (_ : Option (List (Ev Loc))).bind _ = _ from (by rw [show (Tree.met t x.m pc arg false x.told ++ _)[p+2]? = _ from List.getElem?_append_right (Nat.le_add_left 2 p)] at own; exact own))
    simp only [Beat.tail] at mem
    try split at mem
    all_goals simp at mem
    all_goals try (rcases mem with rfl | rfl <;> simp [_root_.Lachesis.Op.blocks] at bl; done)
    all_goals (subst mem; simp [_root_.Lachesis.Op.blocks] at bl)

theorem Top.head (top : Top L t) (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (takes : Takes bs) {b' : Beat} {r : List Beat} (e : rem L t = b' :: r) : b'.key = true := by
  rcases top.tip fin takes with no | ⟨_, _, _, _, _, _, _, _, e'⟩ | ⟨z, x, p, j, y, b, s, le, sp⟩
  · rw [no] at e; cases e
  · rw [e'] at e; rw [← (List.cons.inj e).1]; rfl
  · rw [rem, sp.now] at e; rw [← (List.cons.inj e).1]; rfl

/-- A barrier that all come to is open, once no warp stops before it. -/
theorem opened (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (tuned : Tuned bs) {Q : Beat → Prop} (opens : Opens z Q bs)
    (none : ∀ u : Thread k, u.1 = t.1 → Top L u → ∀ {b r}, rem L u = b :: r → ¬Q b) : .bar z ∉ rem L t := by
  intro mem
  have seat {u : Thread k} (m : .bar z ∈ rem L u) : (z.seat (wp u)).isSome := tuned.fit _ _ z (S.setup.wp_lt u) ((rem_suffix L u).subset m)
  have at_ {u : Thread k} (hc : u.1 = t.1) (tu : Top L u) (m : .bar z ∈ rem L u) : ∃ r, rem L u = .bar z :: r ∧ .bar z ∉ r := by
    obtain ⟨pre, rest, e, h1, h2⟩ := opens u.1 (wp u) (S.setup.wp_lt u) (seat m)
    have sub := rem_suffix L u
    rw [e] at sub
    have big : (Beat.bar z :: rest) <:+ rem L u := by
      refine List.suffix_of_suffix_length_le (List.suffix_append ..) sub (Nat.lt_of_not_le fun le => ?_)
      exact h2 ((List.suffix_of_suffix_length_le sub ((List.suffix_cons (.bar z) rest).trans (List.suffix_append ..)) le).subset m)
    obtain ⟨a, ha⟩ := big
    cases a with
    | nil => exact ⟨rest, ha.symm, h2⟩
    | cons b a =>
      refine (none u hc tu ha.symm (h1 b ?_)).elim
      rw [← ha] at sub
      obtain ⟨q, hq⟩ := sub
      have : q ++ b :: a = pre := List.append_cancel_right (as := q ++ b :: a) (bs := .bar z :: rest) (by simpa using hq)
      rw [← this]; simp
  obtain ⟨u, hc, hw, tu⟩ := top L t
  obtain ⟨r, e, hr⟩ := at_ hc tu ((tu.over hc.symm hw.symm).subset mem)
  have one {v : Thread k} {r : List Beat} (e : rem L v = .bar z :: r) (n : .bar z ∉ r) : (rem L v).count (.bar z) = 1 := by
    rw [e, List.count_cons_self, List.count_eq_zero_of_not_mem n]
  rcases tu.tip fin tuned.takes with no | ⟨_, _, _, _, _, _, _, _, e'⟩ | ⟨z', x, p, j, y, b, s, le, sp⟩
  · rw [no] at e; cases e
  · rw [e'] at e; cases e
  obtain rfl : z' = z := by have := sp.now.symm.trans e; simp at this; exact this.1
  refine s.bar fin tuned.fit tuned.even le sp fun v vc _ tv => ?_
  by_cases m : .bar z' ∈ rem L v
  · obtain ⟨r', e', hr'⟩ := at_ (vc.trans hc) tv m
    exact ⟨by rw [one e hr, one e' hr'], fun _ => ⟨_, e'⟩⟩
  · rw [one e hr, List.count_eq_zero_of_not_mem m]; exact ⟨by omega, fun c => by omega⟩

theorem no_start (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (tuned : Tuned bs) (t : Thread k) : .bar .start ∉ rem L t :=
  opened fin tuned tuned.start fun u _ tu {b r} e q => by subst q; cases tu.head fin tuned.takes e

theorem no_alloc (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (tuned : Tuned bs) (t : Thread k) : .bar .alloc ∉ rem L t :=
  opened fin tuned tuned.alloc fun u _ tu {b r} e q => by
    rcases q with q | rfl
    · rw [tu.head fin tuned.takes e] at q; cases q
    · exact no_start (L := L) fin tuned u (by rw [e]; exact .head _)

/-- **Of the warps with the same waits, one has most ahead.** It is done, waits at a word, or waits for all at the last barrier. -/
theorem lead (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (tuned : Tuned bs) (t : Thread k) : ∃ u : Thread k, u.1 = t.1 ∧ squad (wp u) = squad (wp t) ∧ Top L u ∧
    (∀ v : Thread k, v.1 = t.1 → squad (wp v) = squad (wp t) → (rem L v).filter Beat.key <:+ (rem L u).filter Beat.key) ∧
    (rem L u = [] ∨ (∃ w m, AtWord L u w m) ∨ ∃ r, rem L u = .bar .finish :: r) := by
  classical
  obtain ⟨u', hu', all⟩ := Finset.exists_max_image (Finset.univ.filter fun u : Thread k => u.1 = t.1 ∧ squad (wp u) = squad (wp t)) (fun u => ((rem L u).filter Beat.key).length) ⟨t, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' all
  obtain ⟨u, hc, hw, tu⟩ := top L u'
  have hc' := hc.trans hu'.1
  have hw' : squad (wp u) = squad (wp t) := by rw [hw]; exact hu'.2
  have most : ∀ v : Thread k, v.1 = t.1 → squad (wp v) = squad (wp t) → (rem L v).filter Beat.key <:+ (rem L u).filter Beat.key := fun v h1 h2 => by
    refine List.suffix_of_suffix_length_le ((rem_suffix L v).filter _) ?_ ((all v ⟨h1, h2⟩).trans ((tu.over hc.symm hw.symm).filter _).length_le)
    rw [h1, tuned.alike _ _ (wp u) (S.setup.wp_lt v) (S.setup.wp_lt u) (h2.trans hw'.symm), ← hc']
    exact (rem_suffix L u).filter _
  refine ⟨u, hc', hw', tu, most, ?_⟩
  rcases tu.tip fin tuned.takes with no | w | ⟨z, x, p, j, y, b, s, le, sp⟩
  · exact .inl no
  · exact .inr (.inl w)
  have now : rem L u = .bar z :: _ := sp.now
  have inner (small : z = .inverse ∨ z = .state) : False := by
    refine s.bar fin tuned.fit tuned.even le sp fun v vc vs tv => ?_
    have us := tuned.fit u.1 _ z (S.setup.wp_lt u) ((rem_suffix L u).subset (by rw [now]; exact .head _))
    have sq : squad (wp v) = squad (wp u) := by
      rcases small with rfl | rfl <;> simp only [Bar.seat] at vs us <;> split_ifs at vs us <;> simp at vs us <;> simp only [squad] <;> split_ifs <;> omega
    have sub := most v (vc.trans hc') (sq.trans hw')
    have cnt (l : List Beat) : l.count (.bar z) = (l.filter Beat.key).count (.bar z) := (List.count_filter (p := Beat.key) rfl).symm
    rw [cnt, cnt (rem L u)]
    refine ⟨sub.sublist.count_le _, fun e => ?_⟩
    rw [now, List.filter_cons_of_pos rfl] at sub e
    have e := same_end sub e
    cases er : rem L v with
    | nil => rw [er] at e; cases e
    | cons b' r =>
      rw [er, List.filter_cons_of_pos (tv.head fin tuned.takes er)] at e
      exact ⟨r, by rw [(List.cons.inj e).1]⟩
  cases z with
  | start => exact (no_start (L := L) fin tuned u (by rw [now]; exact .head _)).elim
  | alloc => exact (no_alloc (L := L) fin tuned u (by rw [now]; exact .head _)).elim
  | inverse => exact (inner (.inl rfl)).elim
  | state => exact (inner (.inr rfl)).elim
  | finish => exact .inr (.inr ⟨_, now⟩)

end Stall
end Lachesis.GatedDelta
