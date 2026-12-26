import Kernels.MegaMoe.SlotR

/-! # The lanes of a warp read the same task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The loads of a task's numbers: the line, the first word of the slot, how many, and the number that is the slot. -/
def infos : List (Nat × Nat × Nat × Nat) := [(1379, 0, 1, 121248), (1380, 4, 4, 121248), (1383, 5, 1, 121248), (1688, 0, 4, 126624), (1689, 6, 2, 126624), (2068, 0, 1, 131744), (2075, 7, 1, 131744), (2076, 5, 1, 131744), (2446, 0, 1, 135584), (2453, 7, 1, 135584), (2920, 0, 1, 140448), (2921, 4, 1, 140448), (2928, 5, 1, 140448), (2929, 3, 1, 140448)]
theorem infos_ok : (infos.all fun (p, x, m, a) => (match line p with
    | (none, .ld .weak (.sp .shared) 4 ds s) => Nat.beq ds.length m && decide ds.Nodup && isAt p s [a] (fun _ r _ σ => sa r (205568 + 32 * σ a + 4 * x))
    | _ => false) && Nat.ble (x + m) 8 && Nat.ble 24 p && (Nat.beq (x % m) 0 && [1, 2, 4].any (Nat.beq m)) &&
    (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.ble 4 w && !Nat.beq w 7 && Nat.beq (lpOf w r).a a && Nat.beq (headOf p) (lpOf w r).H && Nat.blt (lpOf w r).K p && Nat.blt p (fen (lpOf w r)) && decide (tab (lpOf w r).lK p = some 0))) = true := by decide +kernel
theorem infos_all {p : Nat} (h : infoLoad p = true) : ∃ x m a, (p, x, m, a) ∈ infos := by
  have key : ∀ q ∈ [1379, 1380, 1383, 1688, 1689, 2068, 2075, 2076, 2446, 2453, 2920, 2921, 2928, 2929], ∃ y ∈ infos, y.1 = q := by decide
  have h : p ∈ [1379, 1380, 1383, 1688, 1689, 2068, 2075, 2076, 2446, 2453, 2920, 2921, 2928, 2929] := by simpa [infoLoad] using h
  obtain ⟨⟨_, x, m, a⟩, h1, rfl⟩ := key p h
  exact ⟨x, m, a, h1⟩

/-- What a load leaves in its registers. -/
theorem load_regs (f : Nat → Nat) : ∀ (ds : List Nat) (n : Nat) (s : State), ds.Nodup → ∀ i d, ds[i]? = some d → ((ds.zipIdx n).foldl (fun t (d, j) => t.set d (f j)) s).regs d = some (f (n + i))
  | [], _, _, _, i, d, h => by simp at h
  | a :: ds, n, s, hn, i, d, h => by
    rw [List.nodup_cons] at hn
    simp only [List.zipIdx_cons, List.foldl_cons]
    match i, h with
    | 0, h =>
      cases h
      have keep : ∀ (l : List Nat) (n : Nat) (s : State), a ∉ l → ((l.zipIdx n).foldl (fun t (d, j) => t.set d (f j)) s).regs a = s.regs a := by
        intro l
        induction l with
        | nil => intro _ _ _; rfl
        | cons b l ih =>
          intro n s h
          simp only [List.zipIdx_cons, List.foldl_cons]
          rw [ih (n + 1) _ fun h' => h (.tail _ h')]
          simp only [TState.set]
          rw [ite_eq_right (by rintro rfl; exact h (.head _))]
      rw [keep ds (n + 1) _ hn.1]
      simp [TState.set]
    | i + 1, h =>
      rw [load_regs f ds (n + 1) _ hn.2 i d h, show n + 1 + i = n + (i + 1) by omega]

namespace World

/-- **A task's numbers are the scheduler's**, of the round that the lane is in. -/
theorem info {t : Thread k} {i p x m a : Nat} (hx : (p, x, m, a) ∈ infos) (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : W.pc t i = p) :
    Con t ∧ ∃ n, rnd W t i = n + 1 ∧ ∀ j < m, ∃ (w : W.E) (y dj : Nat), W.SlotW t.1 n (x + j) w ∧ W.H.wv w = .num y ∧ (Instr.dsts (line p).2)[j]? = some dj ∧ (W.st t (i + 1)).regs dj = some y := by
  have h := List.all_eq_true.1 infos_ok _ hx
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h24⟩, hxm, hm4⟩, h3⟩ := h
  have hrole := role hi hp (by omega)
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h3 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [hpc] at hrole
  rw [hrole] at h3
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h3
  obtain ⟨⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h3
  have hcon : Con t := ⟨h4, h5⟩
  have h8 : (lp t).K < p := h8
  have h9 : p < fen (lp t) := h9
  have hpl : p < len := by rw [← hpc]; exact (W.way t).pc_lt hi
  obtain ⟨s1, -, s3⟩ := (lp1 t).slot (p := p) ⟨h7, lt_trans (lp2 t).pK.2.1 h8, hpl⟩ (by rw [ite_eq_left h8]; exact h10) hi hpc
  rw [ite_eq_left h8] at s1
  have s3 := s3 h8
  have hrn : rnd W t i = rnd W t i - 1 + 1 := (Nat.sub_add_cancel s3).symm
  refine ⟨hcon, rnd W t i - 1, hrn, ?_⟩
  split at h1
  · rename_i ds s hl
    simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h1
    obtain ⟨⟨h11, h12⟩, h13⟩ := h1
    have hr := List.getElem?_eq_getElem hi
    have N := W.nx hr
    have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans hl
    have e1 := val hi hp hpc h24 _ _ h13 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have ea : W.ρ t i a = (rnd W t i - 1) % 2 := by rw [← h6]; exact s1
    rw [ea] at e1
    have hc : t.1.val % 2 = rk t := rfl
    have hel : (env k d t).elems (.sp .shared) 4 ds.length (sa (rk t) (205568 + 32 * ((rnd W t i - 1) % 2) + 4 * x)) = some ((List.range ds.length).map fun j => slot4 t.1 ((rnd W t i - 1) % 2) (x + j)) := by
      rw [h11]
      have hm : m = 1 ∨ m = 2 ∨ m = 4 := by
        obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 hm4
        rw [Nat.beq_eq] at hq'; subst hq'
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hq
      rw [Nat.beq_eq] at hxm
      have hs2 : (rnd W t i - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      generalize (rnd W t i - 1) % 2 = s0 at hs2
      have ho : ∀ o al, o < smBytes → o % al = 0 → 1024 % al = 0 → (env k d t).locate (.sp .shared) al (sa (rk t) o) = some (sm t.1 o) := fun o al h1 h2 h3 => by
        have := W.set.own t (o := o) (al := al) h1 h2 h3
        rw [adr_def] at this; exact this
      unfold Env.elems
      refine bind_eq (a := ()) ?_ (mapM_all fun j hj => mapM_all fun q hq => ?_)
      · rw [guard_iff, ho _ _ (by unfold smBytes; omega) (by rcases hm with rfl | rfl | rfl <;> omega) (by rcases hm with rfl | rfl | rfl <;> decide)]; rfl
      · rw [List.mem_range] at hj hq
        rw [show sa (rk t) (205568 + 32 * s0 + 4 * x) + j * 4 + q = sa (rk t) (205568 + 32 * s0 + 4 * (x + j) + q) by unfold sa; omega]
        exact ho _ _ (by unfold smBytes; omega) (Nat.mod_one _) (Nat.mod_one _)
    have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
      obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .shared) 4 ds s).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
        exact bind_ex (f := fun v => _) e1 (bind_ex hel ⟨_, rfl⟩)
      exact N.takes (N.valid_of hl' hq)
    obtain ⟨v1, ls, u, pk, g1, g2, g3, g4⟩ := N.rec_ld hl' hv
    rw [e1] at g1; cases g1
    rw [hel] at g2; cases g2
    intro j hj
    have hds : ds[j]? = some ds[j] := List.getElem?_eq_getElem (by omega)
    obtain ⟨r, hre⟩ := hd ((own_of hr).2 (by
      rw [g3]
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range (show j < ds.length by omega), Option.map_some, Nat.zero_add]) : ownAt W.runs t i 0 j = some (.acc ⟨slot4 t.1 ((rnd W t i - 1) % 2) (x + j), .read .weak .ret (u j)⟩))
    obtain ⟨w, hw, hrf⟩ := slot_read hcon rfl hre (by omega) (by rw [hpc]; exact h8) (by rw [hpc]; exact h9) hrn
    obtain ⟨m1, m2, m3, m4, m5⟩ := slot_mem hw
    obtain ⟨u', iu, i0, y, -, -, -, -, -, -, -, -, -, -, k11, -, -, -, -, -, -, v', -, hy⟩ := id hw
    have hwv : W.H.wv w = .num y := by simp [Exec.wv, k11, Exec.acc?]
    have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hre, Op.reads]
    have hrv : W.H.rv r = .num y := by
      rw [← hwv]
      refine W.ha.rv_eq hrd (fun l hl => ?_) (by simp only [Exec.fp, k11, hre]; rfl) (.inr ⟨y, 8, hwv, fun l hl => ?_, ?_⟩)
      · obtain ⟨w', hw'⟩ := W.ha.wf.rf_total r l hrd hl
        rw [← hrf l w' hw']; exact hw'
      · have : l ∈ slot4 t.1 ((rnd W t i - 1) % 2) (x + j) := by have hl := hl; unfold Exec.fp at hl; rw [hre] at hl; exact hl
        obtain ⟨j1, -, rfl⟩ := List.mem_map.1 this
        rw [(home_sm W _ _).2.1]; rfl
      · have : W.H.fp r = slot4 t.1 ((rnd W t i - 1) % 2) (x + j) := by simp only [Exec.fp, hre]; rfl
        rw [this, hy]
        simp only [slot4, List.length_map, List.length_range]
        exact Nat.mod_lt _ (by decide)
    have huj : u j = .num y := by rw [← hrv]; simp [Exec.rv, Exec.acc?, hre, Op.rv?]
    refine ⟨w, y, ds[j], hw, hwv, by rw [hl]; exact hds, ?_⟩
    rw [g4]
    refine (load_regs (fun j => (u j).loaded 4 (pk j)) ds 0 (W.st t i) h12 j _ hds).trans ?_
    rw [Nat.zero_add, huj]
    simp only [Val.loaded]
    rw [Nat.mod_eq_of_lt (by rw [hy]; exact Nat.mod_lt _ (by decide))]
  · cases h1
end World
end Lachesis.MegaMoe
