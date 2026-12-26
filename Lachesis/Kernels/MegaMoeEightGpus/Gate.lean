import Kernels.MegaMoeEightGpus.Jobs16
import Kernels.MegaMoeEightGpus.LackA
import Kernels.MegaMoeEightGpus.OthersQ
import Kernels.MegaMoeEightGpus.OthersT

/-!
# The schedulers never all stand at closed gates

Where a kernel has stopped and each scheduler rests at a gate (3089, 3092) or behind the experts' loop, all tickets drawn are heard; so the gate of the lowest tile that anybody waits for is open (`Arith.open_`), and nobody rests there. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j : Nat}

theorem sched_stands : ∀ p ∈ standLs, 3089 ≤ p → (roleAt p).testBit 14 = true → p = 3089 ∨ p = 3092 ∨ 3118 ≤ p ∧ p < 3245 ∨ p = 3247 ∨ p = 6486 := by decide +kernel
theorem end_goes : Warp.succs 3247 (line 3247).1 (line 3247).2 = [3248] ∧ (∀ q ∈ Warp.succs 3248 (line 3248).1 (line 3248).2, q = 6486) ∧ Warp.succs 6486 (line 6486).1 (line 6486).2 = [] := by decide +kernel
/-- No line behind the loop hears of its tickets. -/
theorem quiet_late {p : Nat} (h : 3118 ≤ p) : quiet 1 p = true := by
  unfold quiet
  cases hx : hears 0 p with
  | none => rfl
  | some x =>
    have h1 := hears_in hx
    simp only [shuffles, List.mem_cons, List.not_mem_nil, or_false] at h1
    have : p = 3145 ∨ p = 3173 := by omega
    rcases this with rfl | rfl <;> cases hx <;> rfl
theorem elect_once : ∀ d ∈ pulls, d.m = 1 → onceOk d.K [d.p] [(2745, d.K + 1), (d.p + 1, 3249), (6486, 6487)] = true ∧ together d.K = true ∧ (line d.K).2.mask.isSome = true ∧ (line (d.p + 1)).2.mask.isSome = true ∧
    ((List.range (d.p - d.K)).all fun j => (Warp.succs (d.K + 1 + j) (line (d.K + 1 + j)).1 (line (d.K + 1 + j)).2).all (within [(d.K + 1, d.p + 2)])) = true ∧ d.K ∉ standLs ∧ (2745 ≤ d.K ∧ d.K < d.p ∧ headOf d.p ≤ d.K ∧ d.p + 1 < 3089) ∧ Warp.succs d.K (line d.K).1 (line d.K).2 = [d.K + 1] := by decide +kernel

namespace World
/-- Whoever stands has done nothing behind its record. -/
theorem Stands.last (h : W.Stands t i) {e : W.E} {i' j' : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i') j' y) : i' ≤ i := by
  rcases h with ⟨j, a, h, -⟩ | ⟨h1, h2, h3⟩
  · have := h.last he; omega
  · by_contra hc
    have := ev_len he
    rcases (W.way t).goes (i := i) h1 with h4 | ⟨h4, -⟩
    · exact (W.way t).goes_len (i := i + 1) (by omega) h4
    · rw [show (W.st t i).pc = 6486 from h3, show Warp.succs 6486 (line 6486).1 (line 6486).2 = [] by decide +kernel] at h4; cases h4

/-- Some lane of each warp stands, at a wait of its own or at the end. -/
theorem some_stands (S : W.Stopped) (t : Thread k) : ∃ u i, Mate t u ∧ W.Stands u i := by
  rcases S.stands t with h | ⟨i, j, a, h⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 (left_by S h))
    obtain ⟨m, h1, h2, -⟩ := (W.way t).last_visit hn
    exact ⟨t, m, ⟨rfl, rfl⟩, .inr ⟨h1, h.1.mono h1.le, h2⟩⟩
  · by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, h1, h2, h3, -⟩ := mate_halts S _ h hat rfl
      exact ⟨u, iu, h1, .inl ⟨ju, au, h2, h3⟩⟩
    · exact ⟨t, i, ⟨rfl, rfl⟩, .inl ⟨j, a, h, hat⟩⟩

/-- At a gate. -/
def AtGate (p : Nat) : Prop := p = 3089 ∨ p = 3092
theorem sched_bit {u : Thread k} (h7 : wp u = 7) (h0 : rk u = 0) : (roleAt (W.pc u i)).testBit (2 * wp u + rk u) = (roleAt (W.pc u i)).testBit 14 := by rw [h7, h0]
/-- **What a scheduler's lane that stands from the gates on has drawn of the experts' tickets.** -/
theorem stands_rest (S : Sums W) (h7 : wp u = 7) (h0 : rk u = 0) (hs : W.Stands u i) (hl : 3089 ≤ W.pc u i) :
    ∃ g, Arith.Rest (expertBlks k C) (home u) (W.tickets u 1 i) g ∧ (AtGate (W.pc u i) → ∃ a, g = some a ∧ W.ρ u i 139938 = a / 14) ∧ (¬AtGate (W.pc u i) → g = none) := by
  have hi := hs.lt
  have hp := hs.past
  have hr := role hi hp (stand_lt hs)
  rw [sched_bit h7 h0] at hr
  have go : ∀ J ≤ i, 3118 ≤ W.pc u J ∧ W.pc u J < 3245 → (∀ x, J ≤ x → x < i → 3118 ≤ W.pc u x) → Arith.Rest (expertBlks k C) (home u) (W.tickets u 1 i) none := fun J hJ hj hall => by
    have h1 := (after1 S (show J ≤ _ by omega) (hp.mono hJ) hj).1
    rwa [tickets_same hJ fun x a b => quiet_late (hall x a b)]
  rcases sched_stands _ (stands_in hs) hl hr with h | h | h | h | h
  · obtain ⟨φ, x, a, l, -, h1, -, -, -, -, -, -, h2, -⟩ := holding (fitE S u) (fun y hy => began (fitE S u) y (by omega)) hi.le hp (by rw [h]; decide)
    exact ⟨_, h1, fun _ => ⟨a, rfl, h2⟩, fun hn => absurd (.inl h) hn⟩
  · obtain ⟨φ, x, a, l, -, h1, -, -, -, -, -, -, h2, -⟩ := holding (fitE S u) (fun y hy => began (fitE S u) y (by omega)) hi.le hp (by rw [h]; decide)
    exact ⟨_, h1, fun _ => ⟨a, rfl, h2⟩, fun hn => absurd (.inr h) hn⟩
  · exact ⟨none, go i le_rfl h fun x a b => by omega, fun hg => by unfold AtGate at hg; omega, fun _ => rfl⟩
  · obtain ⟨J, h1, h2, h3⟩ := sched_end h7 h0 hi hp (by rw [h]; decide)
    exact ⟨none, go J h1.le (by omega) fun x a b => by have := h3 x a b.le; omega, fun hg => by unfold AtGate at hg; omega, fun _ => rfl⟩
  · have h1 := (stand_ahead (K := 3247) (X := []) (m := 49152) a4567.2.2.2 (by rw [h7, h0]; decide) shuns_nil hs fun hr => by rw [h]; decide).resolve_right fun h1 => by rw [h] at h1; cases h1.1
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h1)
    obtain ⟨m, m1, m2, m3⟩ := (W.way u).last_visit hn
    have m2 : W.pc u m = 3247 := m2
    obtain ⟨J, j1, j2, j3⟩ := sched_end h7 h0 (show m < _ by omega) (hp.mono m1.le) (by rw [m2]; decide)
    exact ⟨none, go J (by omega) (by omega) fun x a b => by
      by_cases hx : x ≤ m
      · have := j3 x a hx; omega
      · have h4 : ∀ n, m + 1 + n ≤ i → W.pc u (m + 1 + n) = 3248 ∨ W.pc u (m + 1 + n) = 6486 := fun n => by
          obtain ⟨g1, g2, g3⟩ := end_goes
          have step : ∀ {y}, y + 1 ≤ i → W.pc u (y + 1) ∈ Warp.succs (W.pc u y) (line (W.pc u y)).1 (line (W.pc u y)).2 := fun {y} hy => by
            rcases (W.way u).goes (i := y) (by omega) with h | ⟨h, -⟩
            · exact ((W.way u).goes_len (i := y + 1) (by omega) h).elim
            · exact h
          induction n with
          | zero => intro hn; have := step hn; rw [m2, g1] at this; exact .inl (List.mem_singleton.1 this)
          | succ n ih =>
            intro hn
            have h5 := step (y := m + 1 + n) (by omega)
            rcases ih (by omega) with h6 | h6
            · rw [h6] at h5; exact .inr (g2 _ h5)
            · rw [h6, g3] at h5; cases h5
        have := h4 (x - (m + 1)) (by omega)
        rw [show m + 1 + (x - (m + 1)) = x by omega] at this; omega, fun hg => by unfold AtGate at hg; omega, fun _ => rfl⟩

variable (S : W.Stuck)
include S

/-- **No ticket is lost**: a lane that has drawn has a mate in each lane that stands from the gates on, who has heard it. -/
theorem heard_by (h7 : wp u = 7) (h0 : rk u = 0) (hs : W.Stands u i) (hl : 3089 ≤ W.pc u i) {two : Bool} {q : Nat} (hq : q < 2) {e : W.E} (he : e ∈ W.drawsOf 1 two q) {w : Thread k} {j : Nat} {y : Ev Loc} (hj : W.H.ev e = .own w (w, j) 0 y) (hm : Mate w u) :
    (two, q, W.rank_ 1 two q e) ∈ W.tickets u 1 i := by
  have T : Sums W := S.tot.toSums
  have U := S.uses
  have O := S.opened
  obtain ⟨d, hd, t, i0, v, h1, hdm, rfl, h2, hpc, hi, hp⟩ := mem_draws.1 he
  have hx : ∃ d' ∈ pulls, d'.m = 1 ∧ d'.two = d.two := ⟨d, hd, hdm, rfl⟩
  obtain ⟨rfl, rfl⟩ : t = w ∧ i0 = j := by rw [h1] at hj; injection hj with a b; simp at a b; exact ⟨a, b.2⟩
  obtain ⟨on, tg, mk, mk', cl, ns, ⟨k1, k2, k3, k4⟩, k5⟩ := elect_once d hd hdm
  -- the election before the draw
  have hpp : d.p < len := by unfold len; omega
  obtain ⟨a1, a2⟩ := (W.way t).stretch hi.le hpc hpp
  have a3 : W.pc t (i0 - (d.p - d.K)) = d.K := by have := a2 (d.p - d.K) (by omega); rwa [show d.p - (d.p - d.K) = d.K by omega] at this
  have a4 : i0 - (d.p - d.K) < (W.runs t).length := by omega
  obtain ⟨n, n1, e2, y2, b1, b2, b3⟩ := mate_met (u := t) (t := u) hm a4 (hp.mono (by omega)) (by rw [a3]; exact mk)
  rw [a3] at b2
  have hni : n < i := lt_of_le_of_ne (hs.last b1) (by rintro rfl; exact ns (b2 ▸ stands_in hs))
  -- from there it has come to the shuffle
  have step : ∀ {y}, y < i → W.pc u (y + 1) ∈ Warp.succs (W.pc u y) (line (W.pc u y)).1 (line (W.pc u y)).2 := fun {y} hy => by
    have := hs.lt
    rcases (W.way u).goes (i := y) (by omega) with h | ⟨h, -⟩
    · exact ((W.way u).goes_len (i := y + 1) (by omega) h).elim
    · exact h
  have way : ∀ x, n + 1 + x ≤ i → (∀ y, n < y → y ≤ n + 1 + x → d.K < W.pc u y ∧ W.pc u y < d.p + 1) ∨ ∃ n', n < n' ∧ n' ≤ n + 1 + x ∧ W.pc u n' = d.p + 1 ∧ ∀ y, n < y → y ≤ n' → d.K < W.pc u y := fun x => by
    induction x with
    | zero =>
      intro hx
      have h5 := step (y := n) (by omega)
      rw [b2, k5] at h5
      have h5 := List.mem_singleton.1 h5
      exact .inl fun y y1 y2 => by obtain rfl : y = n + 1 := by omega
                                   omega
    | succ x ih =>
      intro hx
      rcases ih (by omega) with h5 | ⟨n', c1, c2, c3⟩
      · obtain ⟨h6, h7⟩ := h5 (n + 1 + x) (by omega) le_rfl
        have h8 := List.all_eq_true.1 cl (W.pc u (n + 1 + x) - (d.K + 1)) (List.mem_range.2 (by omega))
        rw [show d.K + 1 + (W.pc u (n + 1 + x) - (d.K + 1)) = W.pc u (n + 1 + x) by omega] at h8
        have h9 : d.K + 1 ≤ W.pc u (n + 1 + x + 1) ∧ W.pc u (n + 1 + x + 1) < d.p + 2 := inn.1 (List.all_eq_true.1 h8 _ (step (y := n + 1 + x) (by omega)))
        have up : ∀ y, n < y → y ≤ n + 1 + (x + 1) → d.K < W.pc u y := fun y y1 y2 => by
          rcases Nat.lt_or_eq_of_le y2 with h | h
          · exact (h5 y y1 (by omega)).1
          · rw [h, show n + 1 + (x + 1) = n + 1 + x + 1 by omega]; omega
        by_cases h10 : W.pc u (n + 1 + x + 1) = d.p + 1
        · exact .inr ⟨n + 1 + x + 1, by omega, by omega, h10, fun y y1 y2 => up y y1 (by omega)⟩
        · refine .inl fun y y1 y2 => ⟨up y y1 y2, ?_⟩
          rcases Nat.lt_or_eq_of_le y2 with h | h
          · exact (h5 y y1 (by omega)).2
          · rw [h, show n + 1 + (x + 1) = n + 1 + x + 1 by omega]; omega
      · exact .inr ⟨n', c1, by omega, c3⟩
  obtain ⟨n', c1, c2, c3, c4⟩ : ∃ n', n < n' ∧ n' < i ∧ W.pc u n' = d.p + 1 ∧ ∀ y, n < y → y ≤ n' → d.K < W.pc u y := by
    rcases way (i - (n + 1)) (by omega) with h5 | ⟨n', c1, c2, c3, c4⟩
    · have := h5 i hni (by omega); omega
    · exact ⟨n', c1, lt_of_le_of_ne (by omega) (by rintro rfl; omega), c3, c4⟩
  have hlt := hs.lt
  have hpn : W.Past u (n' + 1) := hs.past.mono c2
  -- what it hears there is this draw
  obtain ⟨w, j', e1, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := heard_draw U O hd (t := u) (i := n') (by omega) hpn c3
  obtain rfl : w = t := first_one W ⟨g1.1.trans hm.1.symm, g1.2.trans hm.2.symm⟩ g2 (pull_first hd hi hp hpc)
  obtain ⟨⟨hT, -⟩, -⟩ := (prem W).meet hm g3 (show n' < _ by omega) g4 (hpn.mono (Nat.le_succ _)) (W.clean g4) (W.clean (hpn.mono (Nat.le_succ _))) (by rw [g7]; exact mk') (by rw [c3]; exact mk') trivial g5
  have e3 : cnt (W.st w) d.K (j' + 1) = cnt (W.st u) d.K n' := hT.cnt d.K tg
  have e4 : cnt (W.st u) d.K n' = cnt (W.st u) d.K n + 1 := by
    rw [Look.cnt_same (show n + 1 ≤ n' from c1) fun y x1 x2 => by have := c4 y x1 x2.le; change W.pc u y ≠ _; omega]
    simp only [cnt]; rw [ite_eq_left (show (W.st u n).pc = d.K from b2)]
  have e5 : cnt (W.st w) d.K i0 = cnt (W.st w) d.K (i0 - (d.p - d.K)) + 1 := by
    rw [Look.cnt_same (show i0 - (d.p - d.K) + 1 ≤ i0 by omega) fun y x1 x2 => by
      have := a2 (i0 - y) (by omega)
      rw [show i0 - (i0 - y) = y by omega] at this
      change W.pc w y ≠ _
      change W.pc w y = _ at this; omega]
    simp only [cnt]; rw [ite_eq_left (show (W.st w (i0 - (d.p - d.K))).pc = d.K from a3)]
  have e6 : cnt (W.st w) d.K (j' + 1) = cnt (W.st w) d.K j' := by
    simp only [cnt]; rw [ite_eq_right (by change W.pc w j' ≠ _; omega), Nat.add_zero]
  obtain rfl : j' = i0 := (W.way w).once_eq on (by omega) hi (by rw [show (W.st w j').pc = d.p from g6]; simp) (by rw [show (W.st w i0).pc = d.p from hpc]; simp) (by have := b3 d.K tg; omega)
  have he1 := draw_ev hd g8 g6
  rw [hdm, h2] at he1
  have k6 := one_rank U T O (m := 1) (by decide) hq hx he he1 h1 g8
  have few := few_draws U T O (m := 1) (by decide) hx _ hq
  have hh : home u = home w := by unfold home; rw [hm.1]
  have h3 : (d.two, q, W.rank_ 1 d.two q e) ∈ W.heardT u 1 n' := by
    rw [← hdm, heard_at hd c3, List.mem_singleton, g9, hh, h2, hdm, Nat.mod_mod, k6, Nat.mod_eq_of_lt ((rank_lt he1).trans few)]
  have h4 : W.tickets u 1 (n' + 1) <+: W.tickets u 1 i := tickets_pre (show n' + 1 ≤ i from c2)
  exact h4.subset (List.mem_append_right _ h3)

/-- What a draw leaves: one more than it read. -/
theorem draw_wv {two : Bool} {q : Nat} (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = 1 ∧ d.two = two) {e : W.E} (he : e ∈ W.drawsOf 1 two q) : W.H.wv e = .num (W.rank_ 1 two q e + 1) := by
  obtain ⟨d, hd, u, j, v, k1, -⟩ := mem_draws.1 he
  have hR := draw_reads S.uses S.opened (by decide) hq hx he
  obtain rfl : v = _ := by simpa [Exec.rv, Exec.acc?, k1, Op.rv?, Op.mapR] using hR
  have hN := few_draws S.uses S.tot.toSums S.opened (m := 1) (by decide) hx q hq
  have hlt := rank_lt he
  simp only [Exec.wv, Exec.acc?, k1, Op.mapR, Upd.eval]
  generalize W.rank_ 1 two q e = r at *
  change Val.num ((r % 2 ^ 32 % 2 ^ (8 * 4) + 1) % 2 ^ 32 % 2 ^ (8 * 4)) = _
  congr 1; omega

/-- **Nobody rests at a gate whose tile both first counters are past**: the counter's last write leaves the number of its draws. -/
theorem gate_open (hpc : AtGate (W.pc t i)) (h : ∀ q < 2, 12 * W.ρ t i 139938 + 12 ≤ (W.drawsOf 1 false q).card) : ¬W.Rests t i := by
  classical
  intro hrest
  obtain ⟨j, a, hh, hat⟩ := id hrest
  have U := S.uses
  have O := S.opened
  have T : Sums W := S.tot.toSums
  obtain ⟨q, hq, hask⟩ : ∃ q < 2, AskAt (W.pc t i) q := by
    rcases hpc with h | h
    · exact ⟨0, by decide, .inl ⟨h, rfl⟩⟩
    · exact ⟨1, by decide, .inr ⟨h, rfl⟩⟩
  have hb : 2626 ≤ W.pc t i ∧ W.pc t i < 3245 := by unfold AtGate at hpc; omega
  obtain ⟨c, u0, u1, hrec, -, hev⟩ := ask_rec hh.lt hh.past hask
  have hr := (List.getElem?_eq_getElem hh.lt).trans (congrArg some hrec)
  obtain ⟨-, v, hv, hne⟩ := hh.poll hr
  obtain ⟨h7, h0⟩ := draw_who hh.lt hh.past (.inr hb)
  have hF := draw_early hh.lt hh.past (.inr hb)
  have hx : ∃ d ∈ pulls, d.m = 1 ∧ d.two = false := MegaMoeEightGpus.kinds_all.2.1
  have hc : ctrOf 1 false q = 28 + 4 * q := by unfold ctrOf; simp
  have hN := h q hq
  have few := few_draws U T O (m := 1) (by decide) hx q hq
  -- it has not done its wait, so nobody is behind the farewell
  have undone : ¬W.Done t i := fun hd => by
    obtain ⟨m, hm⟩ := hh.at_
    have hm := (own_of hr).1 hm
    have hbl := hh.blocks
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ a = ⟨MegaMoeEightGpus.bytesOf k k.r (28 + 4 * q) 4, .read (.strong .relaxed .sys) (.wait c) u1⟩ := by
      rcases j with _ | _ | j
      · rcases m with _ | m
        · simp at hm; subst hm; cases hbl
        · simp at hm
      · rcases m with _ | m
        · simp at hm; exact ⟨rfl, hm.symm⟩
        · simp at hm
      · simp at hm
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rfl) : ownAt W.X.all t i 1 0 = some (askE k q (.wait c) u1))
    exact hh.absent hr (by rfl) he
  have calm : ∀ {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i2) j2 y → ¬Aft W u i2 := fun he ha => by
    obtain ⟨I, g1, g2, g3⟩ := all_gone U O.begins he ha t (by omega)
    unfold Fore at hF
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hF
    rcases Nat.lt_trichotomy I i with h1 | h1 | h1
    · have := cntL_mono (L := barLs 9) (st := W.st t) (show I + 1 ≤ i from h1)
      simp only [cntL] at this; rw [ite_eq_left (show (W.st t I).pc ∈ barLs 9 from g3)] at this; omega
    · exact hF.2 (h1 ▸ g3)
    · exact undone (g2 i h1)
  obtain ⟨a0, ha0⟩ := card_pos.1 (show 0 < (W.drawsOf 1 false q).card by omega)
  have inA : ∀ {x}, x ∈ W.drawsOf 1 false q → ∀ b < 4, W.Mine x ∧ W.H.Writes x ∧ W.H.In x (buf k (28 + 4 * q + b)) := fun hx b hb => by
    obtain ⟨k1, -, k2, k3⟩ := draw_facts hx
    exact ⟨k1, k2, by rw [Exec.In, k3, hc]; exact mem_word.2 ⟨b, hb, rfl⟩⟩
  have lasts : ∀ {w b}, b < 4 → W.LastW w (buf k (28 + 4 * q + b)) → w ∈ W.drawsOf 1 false q ∧ ∀ x ∈ W.drawsOf 1 false q, x ≠ w → W.H.co x w := fun {w b} hb hw => by
    obtain ⟨m0, w0, l0⟩ := inA ha0 b hb
    have hm := last_mine U hrest (own_low (by omega) (by omega)) hw m0 w0 l0
    have hD : w ∈ W.drawsOf 1 false q := by
      rcases ctr_writer (by decide) hq hx hm hw.1 hb (by rw [hc]; exact hw.2.1) with h1 | ⟨u, i2, x, hx', k1, k2⟩
      · exact h1
      · exact (calm k1 (wipe_ev k1 hx' k2).2.2.2.2).elim
    refine ⟨hD, fun x hx hne => ?_⟩
    obtain ⟨-, w1, l1⟩ := inA hx b hb
    exact (W.ha.wf.co_total x w w1 hw.1 ⟨_, l1, hw.2.1⟩ hne).resolve_right (hw.2.2 x w1 l1)
  obtain ⟨w, hw⟩ := S.last_ (buf k (28 + 4 * q + 0))
  obtain ⟨hwA, hwt⟩ := lasts (by decide) hw
  have hrk : W.rank_ 1 false q w + 1 = (W.drawsOf 1 false q).card := by
    have h1 : (W.drawsOf 1 false q).filter (W.H.co · w) = (W.drawsOf 1 false q).erase w := by
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by rintro rfl; exact W.ha.wf.co_irrefl _ h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, hwt x h2 h1⟩⟩
    have h2 := card_erase_of_mem hwA
    have h3 := card_pos.2 ⟨w, hwA⟩
    unfold rank_
    rw [show ((W.drawsOf 1 false q).filter (W.H.co · w)).card = _ from congrArg card h1, h2]; omega
  have hvn : v = .num (W.drawsOf 1 false q).card := by
    rw [show (MegaMoeEightGpus.bytesOf k k.r (28 + 4 * q) 4).map k.byte = wordAt k.r (28 + 4 * q) 4 from byte_words (W := W) W.set.gpu] at hv
    refine holding_num S.toStopped hv (fun l hl => Run.space_word l hl) (word_ne (by decide)) (w0 := w) (by rw [(draw_facts hwA).2.2.2, hc]) (by rw [draw_wv S hq hx hwA, hrk]) (by rw [word_length]; omega) fun w' l hl hw2 => ?_
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    obtain ⟨h1, h2⟩ := lasts hb hw2
    by_contra hne
    exact W.ha.co_cycle (h2 w hwA (Ne.symm hne)) (hwt w' h1 hne)
  refine hne ?_
  rw [hvn, hev]
  exact congrArg some (decide_eq_true (by omega))

/-- **Schedulers do not stop for good at gates**: where a kernel has stopped and no scheduler rests before the gates, none rests at a gate. -/
theorem no_gate (all : ∀ {t : Thread k} {i : Nat}, wp t = 7 → rk t = 0 → W.Rests t i → 3089 ≤ W.pc t i) (hpc : AtGate (W.pc t i)) : ¬W.Rests t i := by
  classical
  intro hrest
  have U := S.uses
  have O := S.opened
  have T : Sums W := S.tot.toSums
  have hi : i < (W.runs t).length := by obtain ⟨_, _, h, -⟩ := hrest; exact h.lt
  have hp : W.Past t i := by obtain ⟨_, _, h, -⟩ := hrest; exact h.past
  obtain ⟨h7, h0⟩ := draw_who hi hp (.inr (by unfold AtGate at hpc; omega))
  -- a lane of each scheduler that stands, at a gate if any does
  have ex : ∀ s : Fin 74, ∃ (u : Thread k) (F : Nat), u.1.val = 2 * s.val ∧ wp u = 7 ∧ W.Stands u F ∧ 3089 ≤ W.pc u F ∧ ((∃ (v : Thread k) (n : Nat), v.1.val = 2 * s.val ∧ wp v = 7 ∧ W.Rests v n ∧ AtGate (W.pc v n)) → AtGate (W.pc u F)) := fun s => by
    by_cases hg : ∃ (v : Thread k) (n : Nat), v.1.val = 2 * s.val ∧ wp v = 7 ∧ W.Rests v n ∧ AtGate (W.pc v n)
    · obtain ⟨v, n, h1, h2, h3, h4⟩ := hg
      exact ⟨v, n, h1, h2, .inl h3, by unfold AtGate at h4; omega, fun _ => h4⟩
    · obtain ⟨u0, a1, a2, -⟩ := W.thread (2 * s.val) 7 0 (by have := s.isLt; omega) (by decide) (by decide)
      obtain ⟨u, F, h1, h2⟩ := some_stands S.toStopped u0
      have c1 : u.1.val = 2 * s.val := by rw [← h1.1]; exact a1
      have c2 : wp u = 7 := h1.2.symm.trans a2
      refine ⟨u, F, c1, c2, h2, ?_, fun h => absurd h hg⟩
      rcases h2 with h2 | h2
      · exact all c2 (by unfold rk; omega) h2
      · rw [h2.2.2]; decide
  choose z F e1 e2 e3 e4 e5 using ex
  have r0 : ∀ s, rk (z s) = 0 := fun s => by have := e1 s; unfold rk; omega
  choose g g1 g2 g3 using fun s => stands_rest T (e2 s) (r0 s) (e3 s) (e4 s)
  have hz : W.Upto z F := fun s => ⟨e1 s, (e3 s).lt.le, (e3 s).past⟩
  have hx : ∀ two, ∃ d ∈ pulls, d.m = 1 ∧ d.two = two := fun two => by cases two; exacts [MegaMoeEightGpus.kinds_all.2.1, MegaMoeEightGpus.kinds_all.2.2.1]
  have once : ∀ two, ∀ q < 2, ∀ c, ∑ s, (W.tickets (z s) 1 (F s)).count (two, q, c) = if c < (W.drawsOf 1 two q).card then 1 else 0 := fun two q hq c => by
    have h1 := ticket_once U T O hz (m := 1) (by decide) hq (hx two) c
    split
    · rename_i hc
      refine le_antisymm h1 ?_
      obtain ⟨e, he, rfl⟩ := has_draw U O (m := 1) (by decide) hq (hx two) hc
      obtain ⟨d, hd, w, i0, v, k1, k2, -, -, k3, k4, k5⟩ := mem_draws.1 he
      have hl := (pulls_low d hd).2
      obtain ⟨w7, w0⟩ := draw_who k4 k5 (by omega)
      have hc := W.set.cta w
      have hs : w.1.val = 2 * (w.1.val / 2) := by unfold rk at w0; omega
      let s : Fin 74 := ⟨w.1.val / 2, by omega⟩
      have h2 := heard_by S (e2 s) (r0 s) (e3 s) (e4 s) hq he k1 ⟨Fin.ext (by rw [e1 s]; exact hs), w7.trans (e2 s).symm⟩
      exact (List.one_le_count_iff.2 h2).trans (single_le_sum (f := fun s => (W.tickets (z s) 1 (F s)).count (two, q, W.rank_ 1 two q e)) (fun _ _ => Nat.zero_le _) (mem_univ s))
    · rename_i hc
      refine sum_eq_zero fun s _ => List.count_eq_zero.2 fun h2 => hc ?_
      exact heard_below U T O (hz s).2.1 (hz s).2.2 h2
  -- the lowest gate
  have hct := W.set.cta t
  have h2t : t.1.val = 2 * (t.1.val / 2) := by unfold rk at h0; omega
  obtain ⟨s, hs, least⟩ := exists_min_image (univ.filter fun s => AtGate (W.pc (z s) (F s))) (fun s => W.ρ (z s) (F s) 139938) ⟨⟨t.1.val / 2, by omega⟩, mem_filter.2 ⟨mem_univ _, e5 _ ⟨t, i, h2t, h7, hrest, hpc⟩⟩⟩
  have hs := (mem_filter.1 hs).2
  obtain ⟨c, c1, c2⟩ := g2 s hs
  have h3 := Arith.open_ (fun s => by have := g1 s; rwa [show home (z s) = s.val % 2 by unfold home; rw [e1 s]; omega] at this) (N := fun two q => (W.drawsOf 1 two q).card) once c1 fun s' c' h => by
    have h4 : AtGate (W.pc (z s') (F s')) := by by_contra h4; rw [g3 s' h4] at h; cases h
    obtain ⟨c'', d1, d2⟩ := g2 s' h4
    obtain rfl : c'' = c' := Option.some.inj (d1.symm.trans h)
    rw [← c2, ← d2]; exact least s' (mem_filter.2 ⟨mem_univ _, h4⟩)
  rw [← c2] at h3
  exact gate_open S hs h3 ((e3 s).resolve_right fun h => by have := h.2.2; unfold AtGate at hs; omega)
end World
end Lachesis.MegaMoeEightGpus
