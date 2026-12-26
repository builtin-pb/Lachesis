import Kernels.MegaMoe.OwnPull
import Kernels.MegaMoe.OwnOver

/-! # What a turn has done by the time a lane waits for its rows, or adds its own -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

theorem k429 : ∀ q < len, potOk (tab [(0, 430, 0), (430, 440, 1), (440, 576, 0), (616, 852, 0), (5924, 5929, 0)]) [(429, 1), (439, -1)] q = true := tab_ok (by decide +kernel)
theorem k451 : ∀ q < len, potOk (tab [(0, 452, 0), (452, 460, 1), (460, 576, 0), (616, 852, 0), (5924, 5929, 0)]) [(451, 1), (459, -1)] q = true := tab_ok (by decide +kernel)
theorem k691 : ∀ q < len, potOk (tab [(0, 576, 0), (616, 692, 0), (692, 702, 1), (702, 852, 0), (5924, 5929, 0)]) [(691, 1), (701, -1)] q = true := tab_ok (by decide +kernel)
theorem k707 : ∀ q < len, potOk (tab [(0, 576, 0), (616, 708, 0), (708, 718, 1), (718, 852, 0), (5924, 5929, 0)]) [(707, 1), (717, -1)] q = true := tab_ok (by decide +kernel)
theorem k721 : ∀ q < len, potOk (tab [(0, 576, 0), (616, 722, 0), (722, 730, 1), (730, 852, 0), (5924, 5929, 0)]) [(721, 1), (729, -1)] q = true := tab_ok (by decide +kernel)
theorem k526 : ∀ q < len, potOk (tab [(0, 527, 0), (527, 540, 1), (540, 576, 0), (616, 852, 0), (5924, 5929, 0)]) [(526, 1), (539, -1)] q = true := tab_ok (by decide +kernel)
theorem k812 : ∀ q < len, potOk (tab [(0, 576, 0), (616, 813, 0), (813, 827, 1), (827, 852, 0), (5924, 5929, 0)]) [(812, 1), (826, -1)] q = true := tab_ok (by decide +kernel)

/-- An election at `K`, the line `p` that its lane alone comes to, and the meeting `B` behind; all in a turn's body, that ends before `E`. -/
def loneL : List (Nat × Nat × Nat × Nat) := [(429, 438, 439, 575), (451, 457, 459, 575), (691, 700, 701, 847), (707, 716, 717, 847), (721, 727, 729, 847), (526, 537, 539, 575), (793, 804, 806, 847), (812, 823, 826, 847)]
def loneLok (x : Nat × Nat × Nat × Nat) : Bool := match x with
  | (K, p, B, E) => soleOk K p && straightOk K p && Nat.blt (K + 1) p && Nat.blt p B && together K && syncLs [B] && flat p B && domOk B [(B + 1, E)] && Nat.blt B E && !(Nat.beq B 846) && Nat.ble 425 K && (Nat.beq E 575 || Nat.beq E 847 && Nat.ble 687 K) && Nat.blt B 846
theorem loneL_ok : (loneL.all loneLok) = true ∧ domOk 460 [(461, 575)] = true ∧ domOk 730 [(731, 847)] = true ∧ together 846 = true ∧ (∃ m, line 460 = (none, .barWarp m)) ∧ (∃ m, line 730 = (none, .barWarp m)) ∧ Warp.succs 846 (line 846).1 (line 846).2 = [847] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, rfl⟩, ⟨_, rfl⟩, by decide +kernel⟩

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- The visit before to a line that every way to this one passes, in the same turn. -/
theorem dom_visit {t : Thread k} {i H E : Nat} (hd : domOk H [(H + 1, E)] = true) (hi : i ≤ (W.runs t).length) (h1 : H < W.pc t i) (h2 : W.pc t i < E) (hE : E ≤ 847) (hH : H ≠ 846) : ∃ j < i, W.pc t j = H ∧ trn W t j = trn W t i ∧ ∀ m, j < m → m ≤ i → H < W.pc t m ∧ W.pc t m < E := by
  have T := W.way t
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom hd hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h1, h2⟩) (by change W.pc t i < len; unfold len; omega)
  have j3 : ∀ m, j < m → m ≤ i → H < W.pc t m ∧ W.pc t m < E := fun m m1 m2 => by
    have := j3 m m1 m2
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; exact this
  refine ⟨j, j1, j2, T.cnt_same j1.le fun m m1 m2 hm => ?_, j3⟩
  rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
  · have g2 := j3 (m + 1) (by omega) m2
    rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
    · have g3 : W.pc t (m + 1) = len := g3
      unfold len at g3; omega
    · rw [hm, loneL_ok.2.2.2.2.2.2, List.mem_singleton] at g3
      have g3 : W.pc t (m + 1) = 847 := g3
      omega
  · exact hH (j2.symm.trans hm)

/-- **The lane elected has done its line** when a mate is past the meeting behind. -/
theorem lone_done {t : Thread k} {K p B E i i2 j2 : Nat} {e2 : W.E} {y2 : Ev Loc} (hx : (K, p, B, E) ∈ loneL) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (c2 : W.H.tcgen05 e2 = false) (hle : i ≤ i2) (h1 : B < W.pc t i) (hE : W.pc t i < E) :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ W.pc u j = p ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.Done u j ∧ trn W u j = trn W t i := by
  have T := W.way t
  have hi2 := ev_lt h2
  have h := List.all_eq_true.1 loneL_ok.1 _ hx
  simp only [loneLok, Bool.and_eq_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩ := h
  obtain ⟨i', j1, j3, j4, -⟩ := dom_visit a9 (show i ≤ _ by omega) h1 hE (by omega) (by omega)
  have fin : ∀ {l : List (Nat × Nat × Int)}, (∀ q < len, potOk (tab l) [(K, 1), (B, -1)] q = true) → tab l B = some 1 → ∃ (u : Thread k) (j : Nat), Mate u t ∧ W.pc u j = p ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.Done u j ∧ trn W u j = trn W t i := fun {l} hl hB => by
    have h0 : 0 < cnt (W.st t) K i' := by
      have := T.pot hl (i := i') (by omega) (a := 1) (T.pc_lt (by omega)) (by rw [show (W.st t i').pc = B from j3]; exact hB)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    obtain ⟨u, J, b1, b2, b3, b4, b5, b6, -⟩ := chosen a1 a2 a3 a4 a5 a7 a8 hl (β := 1) hB h2 c2 (i' := i') (by omega) j3 h0
    exact ⟨u, J, b1, b2, b3, b4, b5, (b6 846 loneL_ok.2.2.2.1 (.inr (by omega))).trans j4⟩
  simp only [loneL, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact fin k429 (by decide)
  · exact fin k451 (by decide)
  · exact fin k691 (by decide)
  · exact fin k707 (by decide)
  · exact fin k721 (by decide)
  · exact fin k526 (by decide)
  · exact fin p806b (by decide)
  · exact fin k812 (by decide)

/-- **What a copy into a warp's place records.** -/
theorem in_rec {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i δ : Nat} (hx : (W.pc t i, δ) ∈ pullIn) (hi : i < (W.runs t).length) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ ls ld u0 u1, (W.runs t)[i] = ⟨[[.issue .bulkMb]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ (some (Access.signal (mb t.1 (205632 + 8 * wp t)) (.mb 0 (-2048)) u1)).toList]⟩ := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨dst, src, n, q, hl, h⟩ := pullIn_line hx
  have h24 : 395 ≤ W.pc t i ∧ W.pc t i < 850 := by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hw := pull_warp hi hp h24
  have hsm : smBytes = 205940 := rfl
  obtain ⟨y0, v1, v2, y1, y2⟩ := in_src TN hx hi hp hl
  have v3 := val hi hp rfl (by omega) _ _ h.1 (fun _ => rfl)
  have v4 := val hi hp rfl (by omega) _ _ h.2 (fun _ => rfl)
  obtain ⟨z, hz⟩ : ∃ z, z = 2048 := ⟨_, rfl⟩
  rw [← hz] at v2
  have hmb := mb_own' W t (o := 205632 + 8 * wp t) (by omega) (by omega)
  obtain ⟨ls, ld, u0, u1, a4, a5, a7⟩ := N0.rec_bytes_mb hl hv v2 (by omega) v3 v1 v4 hmb
  have hzi : (-(z : Int)) = -2048 := by rw [hz]; rfl
  rw [hzi] at a7
  exact ⟨ls, ld, u0, u1, a7⟩

/-- A copy's signal is there with its issue. -/
theorem copy_signal {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc} {c0 : AsyncOp} {a b : Access Loc Nat .unit} {u1 : Val} {m : List Loc} {z : Int} (hr : (W.runs t)[i]? = some ⟨[[.issue c0]], [[a, b] ++ (some (Access.signal m (.mb 0 z) u1)).toList]⟩) (he : W.H.ev e0 = .own t (t, i) j y) :
    ∃ s v, W.H.ev s = .unit e0 (.signal m (.mb 0 z) v) := by
  obtain ⟨i1, n1, rc, h1, h2, h3⟩ := own_pos he
  cases h1
  rw [hr] at h2; cases h2
  obtain rfl : j = 0 := by
    match j, h3 with
    | 0, _ => rfl
    | j + 1, h3 => simp at h3
  obtain ⟨e', i', bb, g1, g2, name', g3⟩ := W.units he hr (u := 0) (j' := 2) rfl ((own_of hr).2 rfl)
  obtain rfl := own_one hr rfl g2 he
  refine ⟨e', u1, ?_⟩
  rw [g1]
  obtain ⟨h6, h7⟩ := Access.mk.inj g3
  rcases bb with ⟨f, op⟩
  simp only [Access.signal] at h6 h7 ⊢
  subst h6
  cases op <;> simp [Op.mapR] at h7
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h7; rfl

/-- **Where a lane waits for its turn's rows, the arrival and the copies that bring them have been made.** -/
theorem pull_filled {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ pullWait) :
    ∀ p < ((pullP W t.1 (wp t)).mode () (trn W t i)).slots, ∃ a, (pullP W t.1 (wp t)).arr () (trn W t i) p a := by
  classical
  -- an event of the meeting before
  have ev2 : ∀ {H E : Nat}, domOk H [(H + 1, E)] = true → (∃ m, line H = (none, .barWarp m)) → H < W.pc t i → W.pc t i < E → E ≤ 847 → H ≠ 846 → ∃ (i2 : Nat) (e2 : W.E) (y : Ev Loc), W.pc t i2 = H ∧ trn W t i2 = trn W t i ∧ W.H.ev e2 = .own t (t, i2) 0 y ∧ W.H.tcgen05 e2 = false := fun {H E} hd ⟨m, hl⟩ h1 h2 h3 h4 => by
    obtain ⟨i2, j1, j2, j3, -⟩ := dom_visit hd hi.le h1 h2 h3 h4
    have hl2 : line (W.pc t i2) = (none, .barWarp m) := by rw [j2]; exact hl
    have h5 : i2 < (W.runs t).length := by omega
    obtain ⟨o, y, u, v, hrec⟩ := warp_rec h5 hl2 (.inl (W.all_good (List.getElem?_eq_getElem h5) (by rw [hl2]; rfl) (hp i2 j1) (hp.mono j1.le)))
    obtain ⟨e2, he2⟩ := hp i2 j1 ((own_of (List.getElem?_eq_getElem h5)).2 (by rw [hrec]; rfl) : ownAt W.runs t i2 0 1 = some _)
    exact ⟨i2, e2, _, j2, j3, he2, by unfold Exec.tcgen05; rw [he2]⟩
  -- the arrival or copy that one lane has made
  have mk : ∀ {K p B E i2 q a1 : Nat} {x : Int} {e2 : W.E} {y : Ev Loc}, (K, p, B, E) ∈ loneL → (p, q, a1, x) ∈ pullSeat → W.H.ev e2 = .own t (t, i2) 0 y → W.H.tcgen05 e2 = false → B < W.pc t i2 → W.pc t i2 < E → trn W t i2 = trn W t i → ∃ a, (pullP W t.1 (wp t)).arr () (trn W t i) q a := fun {K p B E i2 q a1 x e2 y} hx hs he2 hc2 h1 h2 h3 => by
    obtain ⟨u, J, b1, b2, b3, b4, b5, b6⟩ := lone_done hx he2 hc2 le_rfl h1 h2
    have hv := done_valid TN b3 b5
    have hr := List.getElem?_eq_getElem b3
    have hc : u.1.val = t.1.val := congrArg Fin.val b1.1
    rcases seat_split hs with ⟨rfl, n, rfl, hn⟩ | ⟨rfl, rfl, δ, hn⟩
    · obtain ⟨u1, hrec⟩ := pull_arr (by rw [b2]; exact hn) b3 b4 hv
      obtain ⟨a, ha⟩ := b5 ((own_of hr).2 (by rw [hrec]; rfl) : ownAt W.runs u J 0 0 = some _)
      exact ⟨a, u, J, 1, n, a, hc, b1.2, b3, b4, b6.trans h3, by rw [b2]; exact hs, .inl ⟨rfl, u1, by rw [ha, hc, b1.2]⟩⟩
    · obtain ⟨ls, ld, u0, u1, hrec⟩ := in_rec TN (by rw [b2]; exact hn) b3 b4 hv
      obtain ⟨e0, h0⟩ := b5 ((own_of hr).2 (by rw [hrec]; rfl) : ownAt W.runs u J 0 0 = some (.issue .bulkMb))
      obtain ⟨s, v, h4⟩ := copy_signal (hr.trans (congrArg some hrec)) h0
      exact ⟨s, u, J, 0, -2048, e0, hc, b1.2, b3, b4, b6.trans h3, by rw [b2]; exact hs, .inr ⟨v, h0, by rw [h4, hc, b1.2]⟩⟩
  obtain ⟨-, d1, d2, -, l1, l2, -⟩ := loneL_ok
  have hcase : (533 ≤ W.pc t i ∧ W.pc t i ≤ 551) ∨ (800 ≤ W.pc t i ∧ W.pc t i ≤ 819) := by simp only [pullWait, List.mem_cons, List.not_mem_nil, or_false] at hpc; omega
  rcases hcase with hh | hh
  · have hA : Alone W t.1 (wp t) (trn W t i) := ⟨t, i, rfl, rfl, hi, hp, by omega, by omega, rfl⟩
    obtain ⟨i2, e2, y, g1, g2, g3, g4⟩ := ev2 d1 l1 (by omega) (by omega) (by omega) (by decide)
    intro p hps
    change p < 1 + (if Alone W t.1 (wp t) (trn W t i) then [2048] else [2048, 2048]).length at hps
    rw [ite_eq_left hA] at hps
    have : p = 0 ∨ p = 1 := by simp only [List.length_singleton] at hps; omega
    rcases this with rfl | rfl
    · exact mk (.tail _ (.head _)) (.head _) g3 g4 (by omega) (by omega) g2
    · exact mk (.head _) (.tail _ (.tail _ (.head _))) g3 g4 (by omega) (by omega) g2
  · obtain ⟨i2, e2, y, g1, g2, g3, g4⟩ := ev2 d2 l2 (by omega) (by omega) (by omega) (by decide)
    have hA : ¬Alone W t.1 (wp t) (trn W t i) := fun ⟨u, j, g1, g2, g3, g4, g5, g6, g7⟩ => one_kind (t := u) (u := t) ⟨Fin.ext g1, g2⟩ g3 hi g4 hp ⟨g5, g6⟩ (by omega) g7
    intro p hps
    change p < 1 + (if Alone W t.1 (wp t) (trn W t i) then [2048] else [2048, 2048]).length at hps
    rw [ite_eq_right hA] at hps
    have : p = 0 ∨ p = 1 ∨ p = 2 := by simp only [List.length_cons, List.length_nil] at hps; omega
    rcases this with rfl | rfl | rfl
    · exact mk (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) g3 g4 (by omega) (by omega) g2
    · exact mk (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) g3 g4 (by omega) (by omega) g2
    · exact mk (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) g3 g4 (by omega) (by omega) g2
end World
end Lachesis.MegaMoe
