import Kernels.GatedDelta.HangMeet

/-! # A barrier does not stop the block

The warps that meet at a barrier have the same number of its rounds
ahead at the start. A round opens once no member has more rounds ahead
and each that has as many has come to it. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {P : Paths k d} {bs : Nat → Nat → List Beat}

/-- The members of a barrier have the same number of rounds. -/
def Even (bs : Nat → Nat → List Beat) : Prop := ∀ c w w' z, w < 12 → w' < 12 → (z.seat w).isSome → (z.seat w').isSome →
  (bs c w).count (.bar z) = (bs c w').count (.bar z)

theorem Bar.seat_onto (z : Bar) {p : Nat} (h : p < z.size) : ∃ w < 12, z.seat w = some (p/32) := by
  cases z <;> simp [Bar.size, Bar.count] at h
  · exact ⟨p/32, by omega, by simp [Bar.seat]; omega⟩
  · by_cases e : p/32 ≤ 8
    · exact ⟨p/32, by omega, by simp [Bar.seat, e]⟩
    · exact ⟨10, by omega, by simp [Bar.seat]; omega⟩
  · exact ⟨p/32, by omega, by simp [Bar.seat]; omega⟩
  · exact ⟨p/32, by omega, by simp [Bar.seat]; omega⟩
  · exact ⟨p/32+4, by omega, by simp [Bar.seat]; omega⟩

/-- Every place of a block has a thread. -/
theorem Setup.seated (s : Setup k d) (c : Fin k.nctas) {w l : Nat} (hw : w < 12) (hl : l < 32) : ∃ t : Thread k, t.1 = c ∧ wp t = w ∧ ln t = l := by
  have := s.nthreads
  exact ⟨(c, ⟨32*w+l, by omega⟩), rfl, by change (32*w+l)/32 = w; omega, by change (32*w+l)%32 = l; omega⟩

namespace Stall
variable {S : Stall k d} {h : ∀ t, P.Halt S.H t} {L : Paths.Ledger h bs} {t u : Thread k} {x : Tree.Item} {p j : Nat} {y : Access Loc Empty .thread} {b : S.E} {z : Bar}

/-- No lane of the warp has more ahead. -/
def Top (L : Paths.Ledger h bs) (t : Thread k) : Prop := ∀ u : Thread k, u.1 = t.1 → wp u = wp t → (rem L u).length ≤ (rem L t).length

theorem top (L : Paths.Ledger h bs) (t : Thread k) : ∃ u : Thread k, u.1 = t.1 ∧ wp u = wp t ∧ Top L u := by
  classical
  obtain ⟨u, hu, all⟩ := Finset.exists_max_image (Finset.univ.filter fun u : Thread k => u.1 = t.1 ∧ wp u = wp t) (fun u => (rem L u).length) ⟨t, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu all
  exact ⟨u, hu.1, hu.2, fun v h1 h2 => all v ⟨h1.trans hu.1, h2.trans hu.2⟩⟩

theorem Top.over (h : Top L u) (hc : t.1 = u.1) (hw : wp t = wp u) : rem L t <:+ rem L u :=
  List.suffix_of_suffix_length_le (by rw [← hc, ← hw]; exact rem_suffix L t) (rem_suffix L u) (h t hc hw)

/-- Of two ends of a list with the same number of an element, the one that begins with it is the shorter. -/
theorem same_end {α : Type} [BEq α] [LawfulBEq α] {a : α} {xs r : List α} (h : xs <:+ a :: r) (n : xs.count a = (a :: r).count a) : xs = a :: r := by
  rcases List.suffix_cons_iff.1 h with e | e
  · exact e
  · have := e.sublist.count_le a; simp at n; omega

/-- A lane that waits at a barrier has come to it. -/
theorem Stuck.waits_bar (s : Stuck L t x p j y b) (le : 2 ≤ p) (sp : L.Special t (h t).pre.length x (.bar z)) :
    p = 3 ∧ .acc y = Paths.Ledger.passage z t.1 x ∧ ∃ a, S.H.X.ev a = .own t (t, (h t).pre.length) 2 (Paths.Ledger.arrival z t.1 x) := by
  obtain ⟨pc, arg, e⟩ := sp.own
  have own := s.own; have bl := s.blocks
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [e] at own
  rcases p with _ | _ | p <;> rcases j with _ | j <;> simp [Tree.met] at own
  · simp only [Paths.Ledger.arrival, Ev.acc.injEq] at own; subst own; simp [_root_.Lachesis.Op.blocks] at bl
  · exact ⟨rfl, own.symm, s.before (q := 2) (n := 0) (.inr ⟨rfl, by omega⟩) (by rw [ownAt, show S.runs t = S.H.runs t from rfl, s.at_.runs, e]; rfl)⟩

theorem Stuck.bar (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (fit : Members bs) (even : Even bs) (s : Stuck L t x p j y b) (le : 2 ≤ p) (sp : L.Special t (h t).pre.length x (.bar z))
    (all : ∀ v : Thread k, v.1 = t.1 → (z.seat (wp v)).isSome → Top L v → (rem L v).count (.bar z) ≤ (rem L t).count (.bar z) ∧
      ((rem L v).count (.bar z) = (rem L t).count (.bar z) → ∃ r, rem L v = .bar z :: r)) : False := by
  obtain ⟨rfl, ey, a, ha⟩ := s.waits_bar le sp
  have rules := L.bar_rules (z := z) fit t.1
  have seat : (z.seat (wp t)).isSome := fit t.1 _ z (S.setup.wp_lt t) ((rem_suffix L t).subset (show _ ∈ (L.due t _).beats by rw [sp.now]; exact .head _))
  have total {v : Thread k} (hc : v.1 = t.1) (hs : (z.seat (wp v)).isSome) : L.ahead v z 0 = L.ahead t z 0 := by
    rw [Paths.Ledger.ahead, Paths.Ledger.ahead, L.first, L.first, hc]; exact even _ _ _ z (S.setup.wp_lt v) (S.setup.wp_lt t) hs seat
  have now := sp.ahead
  have start := L.ahead_le (t := t) (z := z) (Nat.zero_le _) le_rfl
  let m := L.ahead t z 0 - L.ahead t z (h t).pre.length
  have arr {v : Thread k} (hc : v.1 = t.1) (hs : (z.seat (wp v)).isSome) : ∃ i x' a', L.Turn z t.1 m v i x' ∧ S.H.X.ev a' = .own v (v, i) 2 (Paths.Ledger.arrival z t.1 x') := by
    obtain ⟨u, uc, uw, tu⟩ := top L v
    obtain ⟨h1, h2⟩ := all u (uc.trans hc) (by rw [uw]; exact hs) tu
    have sub := tu.over uc.symm uw.symm
    have h3 := sub.sublist.count_le (.bar z)
    have tot := total hc hs
    by_cases e : (rem L v).count (.bar z) = (rem L t).count (.bar z)
    · obtain ⟨r, er⟩ := h2 (by omega)
      have ev : rem L v = .bar z :: r := by rw [er] at sub; exact same_end sub (by rw [← er]; omega)
      have tv : Top L v := fun w hc' hw' => by rw [ev, ← er]; exact tu w (hc'.trans uc.symm) (hw'.trans uw.symm)
      rcases stop L v (fin v) with done | ⟨x', p', j', y', b', s'⟩
      · rw [rem, L.over v done] at ev; cases ev
      rcases s'.front fin tv with ⟨_, _, -, -, e', -⟩ | ⟨le', b'', sp'⟩
      · rw [ev] at e'; cases e'
      obtain rfl : Beat.bar z = b'' := (List.cons.inj (ev.symm.trans sp'.now)).1
      obtain ⟨-, -, a', ha'⟩ := s'.waits_bar le' sp'
      rw [hc] at ha'
      exact ⟨_, x', a', ⟨congrArg Fin.val hc, s'.at_, sp', by change (rem L v).count _ + (_ - (rem L t).count _) = _; change (rem L t).count _ ≤ _ at start; omega⟩, ha'⟩
    · obtain ⟨i, lt, x', hx, good, sp', n⟩ := L.round (t := v) (z := z) (n := L.ahead t z ((h t).pre.length+1)) le_rfl (by
        change (rem L v).count _ ≤ _; change (rem L t).count _ = _ at now; omega) (by omega)
      obtain ⟨pc, arg, e'⟩ := sp'.own
      obtain ⟨a', ha'⟩ := (h v).here i lt i le_rfl (p := 2) (q := 0) (z := Paths.Ledger.arrival z v.1 x') (by rw [ownAt, hx.runs, e']; rfl)
      rw [hc] at ha'
      exact ⟨i, x', a', ⟨congrArg Fin.val hc, hx, sp', by omega⟩, ha'⟩
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 seat
  have mine : (L.plan z t.1).arr () m (32*st + ln t) a := ⟨t, _, x, ⟨rfl, s.at_, sp, by omega⟩, ⟨st, hst, rfl⟩, ha⟩
  have hrv : S.H.X.rv a = x.told.own 2 := by simp [Exec.rv, Exec.acc?, ha, Paths.Ledger.arrival, _root_.Lachesis.Op.rv?]
  obtain ⟨z0, hz⟩ := rules.word () ⟨a, .inl ⟨_, _, mine⟩⟩
  have fp := hz.arr a ⟨_, _, mine⟩
  have ev := s.ev
  rw [ey] at ev
  have acq : Acquire S.G b (.past (S.H.X.rv a).phase) := by rw [hrv]; exact ⟨t, _, 3, [.bar t.1 z.id], .cta, x.told.own 3, ev⟩
  refine (Plan.Rules.bar_answer (m := m) (fun _ => trivial) rules S.ok hz rfl (fun l => ?_) mine acq fun q hq => ?_).not_blocked (S.blocked _ s.waits)
  · refine Iff.trans ?_ (fp l); simp [Exec.In, Exec.fp, ev, ha, Paths.Ledger.arrival, Paths.Ledger.passage, Ev.fp]
  · change q < z.size at hq
    obtain ⟨w, hw, hs⟩ := z.seat_onto hq
    obtain ⟨v, vc, vw, vl⟩ := S.setup.seated t.1 hw (l := q % 32) (Nat.mod_lt _ (by decide))
    obtain ⟨i, x', a', T, ha'⟩ := arr vc (by rw [vw, hs]; rfl)
    exact ⟨a', v, i, x', T, ⟨q/32, by rw [vw]; exact hs, by rw [vl]; omega⟩, ha'⟩

end Stall
end Lachesis.GatedDelta
