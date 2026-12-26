import Kernels.MegaMoeEightGpus.OwnOver

/-! # What a turn has done by the time a lane waits for its row -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

theorem k662 : ∀ q < tlen, potOk (tab [(0, 663, 0), (663, 684, 1), (684, 792, 0), (6487, 6492, 0)]) [(662, 1), (683, -1)] q = true := tab_ok (by decide +kernel)
/-- An election at `K`, the line `p` that its lane alone comes to, and the meeting `B` behind. -/
def loneL : List (Nat × Nat × Nat) := [(662, 680, 683), (662, 681, 683), (726, 753, 761), (726, 757, 761)]
theorem loneL_ok : (loneL.all fun (K, p, B) => soleOk K p && straightOk K p && Nat.blt (K + 1) p && Nat.blt p B && together K && sharedVar (ans K 0) && syncLs [B] && flat p B && domOk B [(B + 1, 778)] && Nat.blt B 777) = true ∧ domOk 722 [(723, 778)] = true ∧ ∃ m, line 722 = (none, .barWarp m) := ⟨by decide +kernel, by decide +kernel, _, rfl⟩

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- The visit before to a line that every way to this one passes, in the same turn. -/
theorem dom_visit {t : Thread k} {i H : Nat} (hd : domOk H [(H + 1, 778)] = true) (hi : i ≤ (W.runs t).length) (h1 : H < W.pc t i) (h2 : W.pc t i < 778) (hH : H ≠ 777) : ∃ j < i, W.pc t j = H ∧ trn W t j = trn W t i ∧ ∀ m, j < m → m ≤ i → H < W.pc t m ∧ W.pc t m < 778 := by
  have T := W.way t
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom hd hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h1, h2⟩) (by change W.pc t i < tlen; unfold tlen; omega)
  have j3 : ∀ m, j < m → m ≤ i → H < W.pc t m ∧ W.pc t m < 778 := fun m m1 m2 => by
    have := j3 m m1 m2
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; exact this
  refine ⟨j, j1, j2, T.cnt_same j1.le fun m m1 m2 hm => ?_, j3⟩
  rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
  · have g2 := j3 (m + 1) (by omega) m2
    rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
    · have g3 : W.pc t (m + 1) = _ := g3
      rcases T.code.cases with ⟨h5, -⟩ | ⟨h5, -⟩ <;> omega
    · rw [hm, turn_ends, List.mem_singleton] at g3
      have g3 : W.pc t (m + 1) = 778 := g3
      omega
  · exact hH (j2.symm.trans hm)

/-- **The lane elected has done its line** when a mate is past the meeting behind. -/
theorem lone_done {t : Thread k} {K p B i i2 j2 : Nat} {e2 : W.E} {y2 : Ev Loc} (hx : (K, p, B) ∈ loneL) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (c2 : W.H.tcgen05 e2 = false) (hle : i ≤ i2) (h1 : B < W.pc t i) (hE : W.pc t i < 778) :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ W.pc u j = p ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.Done u j ∧ trn W u j = trn W t i := by
  have T := W.way t
  have hi2 := ev_lt h2
  have h := List.all_eq_true.1 loneL_ok.1 _ hx
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩ := h
  obtain ⟨i', j1, j3, j4, -⟩ := dom_visit a9 (show i ≤ _ by omega) h1 hE (by omega)
  have fin : ∀ {l : List (Nat × Nat × Int)}, (∀ q < tlen, potOk (tab l) [(K, 1), (B, -1)] q = true) → tab l B = some 1 → ∃ (u : Thread k) (j : Nat), Mate u t ∧ W.pc u j = p ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.Done u j ∧ trn W u j = trn W t i := fun {l} hl hB => by
    have h0 : 0 < cnt (W.st t) K i' := by
      have := T.pot hl (i := i') (by omega) (a := 1) (by change W.pc t i' < tlen; unfold tlen; omega) (by rw [show (W.st t i').pc = B from j3]; exact hB)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    obtain ⟨u, J, b1, b2, b3, b4, b5, b6, -⟩ := chosen a1 a2 a3 a4 a5 a6 a7 a8 hl (β := 1) hB h2 c2 (i' := i') (by omega) j3 h0
    exact ⟨u, J, b1, b2, b3, b4, b5, (b6 777 (by decide +kernel) (.inr (by omega))).trans j4⟩
  simp only [loneL, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact fin k662 (by decide)
  · exact fin k662 (by decide)
  · exact fin p726b (by decide)
  · exact fin p726b (by decide)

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
  obtain ⟨e', i', bb, g1, g2, name', g3⟩ := W.X.units he hr (u := 0) (j' := 2) rfl ((own_of hr).2 rfl)
  obtain rfl := own_one hr rfl g2 he
  refine ⟨e', u1, ?_⟩
  rw [g1]
  obtain ⟨h6, h7⟩ := Access.mk.inj g3
  rcases bb with ⟨f, op⟩
  simp only [Access.signal] at h6 h7 ⊢
  subst h6
  cases op <;> simp [Op.mapR] at h7
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h7; rfl

/-- **Where a lane waits for its turn's row, the arrival and the copy that brings it have been made.** -/
theorem pull_filled (TN : ToldAll W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 753) :
    ∀ p < ((pullP W t.1 (wp t)).mode () (trn W t i)).slots, ∃ a, (pullP W t.1 (wp t)).arr () (trn W t i) p a := by
  -- an event of the meeting before
  obtain ⟨d0, d1, m, l1⟩ := loneL_ok
  obtain ⟨i2, j1, j2, j3, -⟩ := dom_visit d1 hi.le (by omega) (by omega) (by decide)
  have hl2 : line (W.pc t i2) = (none, .barWarp m) := by rw [j2]; exact l1
  have h5 : i2 < (W.runs t).length := by omega
  obtain ⟨o, y, u, v, hrec⟩ := warp_rec h5 hl2 (.inl (W.all_good (List.getElem?_eq_getElem h5) (by rw [hl2]; rfl) (hp i2 j1) (hp.mono j1.le)))
  obtain ⟨e2, he2⟩ := hp i2 j1 ((own_of (List.getElem?_eq_getElem h5)).2 (by rw [hrec]; rfl) : ownAt W.X.all t i2 0 1 = some _)
  have hc2 : W.H.tcgen05 e2 = false := by unfold Exec.tcgen05; rw [he2]
  -- the arrival or copy that one lane has made
  intro p hps
  change p < 1 + [7168].length at hps
  have : p = 0 ∨ p = 1 := by simp only [List.length_singleton] at hps; omega
  rcases this with rfl | rfl
  · obtain ⟨u, J, b1, b2, b3, b4, b5, b6⟩ := lone_done (p := 681) (.tail _ (.head _)) he2 hc2 le_rfl (by omega) (by omega)
    obtain ⟨u1, hrec⟩ := pull_arr b3 b4 b2 (done_valid TN b3 b5)
    obtain ⟨a, ha⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.X.all u J 0 0 = some _)
    exact ⟨a, u, J, 1, 7168, a, congrArg Fin.val b1.1, b1.2, b3, b4, b6.trans j3, by rw [b2]; decide, .inl ⟨rfl, u1, by rw [ha, congrArg Fin.val b1.1, b1.2]⟩⟩
  · obtain ⟨u, J, b1, b2, b3, b4, b5, b6⟩ := lone_done (p := 680) (.head _) he2 hc2 le_rfl (by omega) (by omega)
    obtain ⟨q, -, oq, ld, u0, u1, -, -, hrec, -⟩ := in_rec TN b3 b4 b2 (done_valid TN b3 b5)
    have hr := List.getElem?_eq_getElem b3
    obtain ⟨e0, h0⟩ := b5 ((own_of hr).2 (by rw [hrec]; rfl) : ownAt W.X.all u J 0 0 = some (.issue .bulkMb))
    obtain ⟨s, v, h4⟩ := copy_signal (hr.trans (congrArg some hrec)) h0
    exact ⟨s, u, J, 0, -7168, e0, congrArg Fin.val b1.1, b1.2, b3, b4, b6.trans j3, by rw [b2]; decide, .inr ⟨v, h0, by rw [h4, congrArg Fin.val b1.1, b1.2]⟩⟩
end World
end Lachesis.MegaMoeEightGpus
