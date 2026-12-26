import Kernels.MegaMoeEightGpus.TailG
import Kernels.MegaMoeEightGpus.DataGiven
import Kernels.MegaMoeEightGpus.OutEnd
import Kernels.MegaMoeEightGpus.OutFirst
import Kernels.MegaMoeEightGpus.Near

/-!
# The output's numbers (`Row`, `Close`)

A number of the output is stored by one lane, once. What it stores is the sum, narrowed, of what its rounds loaded; each round's copy is one of the row's results, and that is what the rank of the copy's expert has stored: its work's number, rounded to bf16. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- **Every kernel of the run has finished**, and shows what the numbers rest on. -/
def AllDone {S : Launches} (X : Run S C) : Prop := ∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Finished (X.at (k := ⟨S, κ⟩) h)
theorem AllDone.rooms {S : Launches} {X : Run S C} (E : AllDone X) : X.Each Rooms := fun κ h _ => (E κ h).rooms

/-- The rank that owes copy `c` of a row's result. -/
def owes (k : Job) (C : Calls) (x c : Nat) : Nat := if c = 6 then k.r else C.expert k.j k.r x c / 48

namespace World

/-- A copy of the last part reads a number. -/
theorem result_num (F : Finished W) {u : Thread k} {j : Nat} {e0 r : W.E} {u0 : Val} (hu : W.pc u j = 5892 ∨ W.pc u j = 6047) (hj : j < (W.runs u).length) (hpu : W.Past u j) (hev : W.H.ev r = .unit e0 ⟨bufRun k k.r (resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2))) 7168, .read .weak (.feed .src) u0⟩) : ∃ n, W.H.rv r = .num n := by
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hev, Op.reads]
  obtain ⟨-, -, hh, -⟩ := half_is hj.le hpu (by omega)
  obtain ⟨-, -, -, -, hR⟩ := out_room W
  have h6 : copyAt W u j ≤ 6 := by rcases copyAt_is hj.le hpu hu with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  refine Run.fetched F.uses hrd fun l hl => ?_
  rw [fp_unit hev] at hl
  obtain ⟨l0, h1, rfl⟩ := List.mem_map.1 hl
  obtain ⟨b, h2, h3⟩ := bufRun_byte W.set W.set.gpu l0 h1
  exact ⟨k.r, W.set.gpu, _, h3, .inr (by unfold resultAt At.size; omega)⟩

/-- **What a copy of the last part reads of a result** is what the kernel of the rank that owes it has written. -/
theorem result_finds (E : AllDone W.X) (F : Finished W) {u : Thread k} {j r' : Nat} {e0 r : W.E} {u0 : Val} (hu : W.pc u j = 5892 ∨ W.pc u j = 6047) (hj : j < (W.runs u).length) (hpu : W.Past u j) (h0 : W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb)) (hev : W.H.ev r = .unit e0 ⟨bufRun k k.r (resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2))) 7168, .read .weak (.feed .src) u0⟩)
    {κ' : Fin k.S.launches.length} (hk : κ'.val = kernel k.j r') (hr' : r' < 8) (h' : Setup ⟨k.S, κ'⟩ C) {b v : Nat} (hb : b < 7168) (hw : (W.X.at (k := ⟨k.S, κ'⟩) h').Wrote (bufOf k.r (resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2) + b))) v) :
    (W.H.rv r).part 8 b = some v := by
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hev, Op.reads]
  have nw : ¬W.H.Writes r := by simp [Exec.Writes, Exec.acc?, hev, Op.writes]
  have hat : (W.H.fp r)[b]? = some (bufOf k.r (resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2) + b))) := by
    rw [fp_unit hev]
    simp only [bufRun, List.map_map, List.getElem?_map, List.getElem?_range hb, Option.map_some, Function.comp]
    refine congrArg some ?_
    change k.byte (k.own _) = _
    rw [k.byte_heap, W.set.host.memories k.r (by have := W.set.gpu; omega), ite_eq_left W.set.gpu]
    exact congrArg (fun o => ((none, .heap k.r o) : Loc)) (by unfold resultAt; omega)
  have hin := List.mem_of_getElem? hat
  have h1 : 1965103872 ≤ resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2) + b) := by unfold resultAt; omega
  generalize hl : bufOf k.r (resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2) + b)) = l at *
  generalize resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2) + b) = o at *
  subst hl
  obtain ⟨⟨a, a1, a2, a3⟩, all⟩ := hw
  have oa : W.X.Of κ'.val a := Run.mine_iff.1 a1
  have hM : W.Mine r := ⟨u, by simp [Exec.thOf, hev, h0]⟩
  have ob : W.X.Of k.κ.val r := (Run.mine_iff (h := W.set)).1 hM
  have hab : W.H.Cause a r := by
    by_cases hκ : κ' = k.κ
    · subst hκ
      exact results_first F.uses F.opened.begins (experts F.uses) F.told ((Run.mine_iff (h := W.set)).2 oa) hM a2 hrd nw h1 a3 hin
    · exact (Run.results_order F.lone (h := h') (h' := W.set) hk hr' W.set.number W.set.gpu (E κ' h').rooms (E k.κ W.set).rooms (F.uses k.κ W.set ⟨r, hM⟩) oa a2 ob nw (.inl hrd) h1 a3 hin hκ).1 le_rfl
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd hin
  have ow := Run.result_source F.lone F.uses E.rooms hr' W.set.gpu (hk ▸ oa) a2 (W.set.number ▸ ob) nw hab h1 a3 hrf
  obtain ⟨g1, -, g3, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hv : LeavesAt W.X w (bufOf k.r o) v := all w (Run.mine_iff.2 (hk ▸ ow)) g1 g3
  exact get_part hrf hv (by rw [show W.H.space (bufOf k.r o) = .global from space_global _]; rfl) (result_num F hu hj hpu hev) hat
/-- The copies that a row has: the shared expert's, and those of its experts. -/
def Has_ (k : Job) (C : Calls) (x c : Nat) : Prop := c = 6 ∨ c < 6 ∧ C.expert k.j k.r x c < 384

/-- **What the rank that owes a copy has written among the row's results.** -/
theorem owed_numbers (E : AllDone W.X) {x c : Nat} (hx : x < k.rows) (hc : Has_ k C x c) :
    ∃ (κ' : Fin k.S.launches.length) (r' : Nat) (_ : κ'.val = kernel k.j r') (_ : r' < 8) (h' : Setup ⟨k.S, κ'⟩ C) (out : Nat → Option Nat), (workOf k C k.r x c).Gives out ∧
      ∀ h < 7168, ∀ v, out h = some v → ∃ a < 2 ^ 16, Narrow v a ∧ ∀ b < 2, (W.X.at (k := ⟨k.S, κ'⟩) h').Wrote (bufOf k.r (resultAt c x (2 * h + b))) (a / 256 ^ b % 256) := by
  have hr' : owes k C x c < 8 := by
    unfold owes
    rcases hc with rfl | ⟨h1, h2⟩
    · rw [ite_eq_left rfl]; exact W.set.gpu
    · rw [ite_eq_right (by omega)]; omega
  have hlt : kernel k.j (owes k C x c) < k.S.launches.length := by
    obtain ⟨_, hC, -⟩ := W.set.all
    have h1 := (List.getElem?_eq_some_iff.1 W.set.rows).1
    rw [hC.calls.2]; unfold kernel; omega
  have hk : (⟨_, hlt⟩ : Fin k.S.launches.length).val = kernel k.j (owes k C x c) := rfl
  generalize hκ : (⟨_, hlt⟩ : Fin k.S.launches.length) = κ' at hk
  have h' := W.X.ksetup hk hr'
  obtain ⟨e1, e2⟩ := Run.job_kernel hk hr'
  have hrows : (⟨k.S, κ'⟩ : Job).rows = k.rows := by
    have := h'.rows; rw [e1, W.set.rows] at this; exact (Option.some.inj this).symm
  obtain ⟨out, g1, g2⟩ := given_numbers (E κ' h') (q := k.r) (x := x) (c := c) W.set.gpu (by rw [hrows]; exact hx) (by
    rw [e1, e2]
    rcases hc with rfl | ⟨h1, h2⟩
    · exact .inr ⟨rfl, by unfold owes; rw [ite_eq_left rfl]⟩
    · exact .inl ⟨h1, h2, by unfold owes; rw [ite_eq_right (by omega)]⟩)
  refine ⟨κ', _, hk, hr', h', out, ?_, g2⟩
  have : workOf ⟨k.S, κ'⟩ C k.r x c = workOf k C k.r x c := by unfold workOf; rw [e1]
  rwa [this] at g1

/-- The round's copy is one that the row has. -/
theorem copyIn_has (K : Experts W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6365) : Has_ k C (W.ρ t i 164000 / 2) (copyIn W t i) := by
  obtain ⟨m, hm, h1, h2⟩ := ballot_row K hi.le hp (by omega)
  have h3 : trnL W t i - 1 - baseL W t i ≤ (places (W.ρ t i 46868 - 64)).length := by
    rcases late_is hi.le hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h0, h1, -, T, -⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact T.2.2.2.1 | (exfalso; omega)
  have h4 : copyIn W t i ∈ order (W.ρ t i 46868 - 64) := by
    unfold copyIn
    have : trnL W t i - 1 - baseL W t i < (order (W.ρ t i 46868 - 64)).length := by unfold order; rw [List.length_cons]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    exact List.getElem_mem _
  rw [h1, Nat.add_sub_cancel_left] at h4
  rcases List.mem_cons.1 h4 with h | h
  · exact .inl h
  · obtain ⟨h5, h6⟩ := mem_places.1 h
    exact .inr ⟨h5, (h2 _ h5).1 h6⟩

/-- **A row's results**: for each copy that it has, numbers as its work gives them, which a round's word holds rounded. -/
theorem holds_all (E : AllDone W.X) (F : Finished W) (K : Experts W) {x : Nat} (hx : x < k.rows) : ∃ out : Nat → Nat → Option Nat, (∀ c, Has_ k C x c → (workOf k C k.r x c).Gives (out c)) ∧
    ∀ {t : Thread k} {h z : Nat} {V : Nat → Nat}, h / 2 = x → z < 112 → (∀ c, Has_ k C x c → out c (3584 * (h % 2) + 8 * ln t + 256 * (z / 8) + z % 8) = some (V c)) → Holds_ W t h z V := by
  classical
  refine ⟨fun c => if hc : Has_ k C x c then (owed_numbers E hx hc).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose else fun _ => none, fun c hc => ?_, fun {t h z V} hh hz hV i hi hp hpc hr => ?_⟩
  · dsimp only
    rw [dite_eq_left hc]
    exact (owed_numbers E hx hc).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  · have hln := ln_lt t
    have hc : Has_ k C x (copyIn W t i) := by have := copyIn_has K hi hp hpc; rwa [hr, hh] at this
    have h1 := hV _ hc
    dsimp only at h1
    rw [dite_eq_left hc] at h1
    obtain ⟨a, ha, h2, h3⟩ := (owed_numbers E hx hc).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2 _ (by omega) _ h1
    refine ⟨a, ha, h2, load_num F hi hp hpc hz ha (fun b hb u j e0 r u0 hm hu hj hpu hn h0 hev => ?_) fun u j e0 r u0 hm hu hj hpu hn h0 hev => result_num F hu hj hpu hev⟩
    obtain ⟨r1, r2⟩ := round_copy hi hp hpc hm hu hj hpu hn
    refine result_finds E F hu hj hpu h0 hev (owed_numbers E hx hc).choose_spec.choose_spec.choose (owed_numbers E hx hc).choose_spec.choose_spec.choose_spec.choose (owed_numbers E hx hc).choose_spec.choose_spec.choose_spec.choose_spec.choose (by omega) ?_
    have h4 := h3 b hb
    rw [r1, r2, hr, hh]
    rwa [show 2 * (3584 * (h % 2) + 8 * ln t + 256 * (z / 8) + z % 8) + b = 7168 * (h % 2) + (512 * (z / 8) + 16 * ln t + 2 * (z % 8) + b) by omega] at h4

/-- The row's copies in their order, by its experts. -/
def rowOrder (k : Job) (C : Calls) (x : Nat) : List Nat := 6 :: (List.range 6).filter fun p => C.expert k.j k.r x p < 384
theorem order_row {x m : Nat} (h : ∀ q < 6, m.testBit q = true ↔ C.expert k.j k.r x q < 384) : order m = rowOrder k C x := by
  unfold order places rowOrder
  exact congrArg _ (List.filter_congr fun p hp => Bool.eq_iff_iff.2 ((h p (List.mem_range.1 hp)).trans decide_eq_true_iff.symm))
theorem works_row (x : Nat) : works k.S C k.j k.r x = (rowOrder k C x).map fun c => workOf k C k.r x c := by
  unfold works rowOrder
  rw [List.map_cons]
  refine congrArg₂ _ (by unfold workOf; rw [ite_eq_left rfl]) (List.map_congr_left fun p hp => ?_)
  have := List.mem_range.1 (List.mem_filter.1 hp).1
  unfold workOf; rw [ite_eq_right (by omega)]
theorem mem_rowOrder {x c : Nat} (h : c ∈ rowOrder k C x) : Has_ k C x c := by
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    exact .inr ⟨List.mem_range.1 h1, of_decide_eq_true h2⟩

/-- A byte of a stored word is that of its half. -/
theorem byte_half (w : Nat) {g b : Nat} (hg : g < 2) (hb : b < 2) : bits (w % 2 ^ 32) (8 * (2 * g + b)) 8 = bits (bits w (16 * g) 16) (8 * b) 8 := by
  simp only [bits]
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals (obtain rfl | rfl : b = 0 ∨ b = 1 := by omega)
  all_goals (norm_num; try omega)

/-- **The output's rows.** -/
theorem row_of (E : AllDone W.X) (F : Finished W) {x : Nat} (hx : x < k.rows) : Row k.S C W.H k.j k.r x := by
  have K : Experts W := experts F.uses
  obtain ⟨out, h1, h2⟩ := holds_all E F K hx
  refine ⟨(rowOrder k C x).map out, ?_, fun h hh vs hvs => ?_⟩
  · rw [works_row, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun c hc => h1 c (mem_rowOrder hc)
  obtain ⟨g1, g2⟩ := Num.numbers_of hvs
  obtain ⟨e, t, i, n, q, b0, S, hb0, hX, hρ⟩ := out_there F (x := 14336 * x + 2 * h) (by omega)
  have hln := ln_lt t
  have hn14 : n < 14 := (List.getElem?_eq_some_iff.1 S.line).1
  have hq := S.el
  obtain ⟨H, hH⟩ : ∃ H, W.ρ t i 164000 = H := ⟨_, rfl⟩
  unfold outO at hX
  rw [hH] at hX hρ
  obtain ⟨g, hg, rfl⟩ : ∃ g < 2, b0 = 2 * g := ⟨b0 / 2, by omega, by omega⟩
  have hHx : H / 2 = x := by omega
  obtain ⟨s, hs, hy⟩ := store_sum (V := fun c => (out c h).getD 0) (h := H) (h2 hHx (show 8 * n + 2 * q + g < 112 by omega) fun c hc => by
    rw [show 3584 * (H % 2) + 8 * ln t + 256 * ((8 * n + 2 * q + g) / 8) + (8 * n + 2 * q + g) % 8 = h by omega]
    exact g2 c (by
      rcases hc with rfl | ⟨a, b⟩
      · exact .head _
      · exact .tail _ (List.mem_filter.2 ⟨List.mem_range.2 a, decide_eq_true b⟩))) S.lt S.past hH S.line hq hg
  obtain ⟨m, hm, m1, m2⟩ := ballot_row K S.lt.le S.past (by have := (by decide : ∀ p ∈ outLs, 6367 < p ∧ p < 6483) _ (List.mem_of_getElem? S.line); omega)
  rw [hH, hHx] at m2
  rw [m1, Nat.add_sub_cancel_left, order_row m2, ← g1] at hs
  refine ⟨s, _, hs, hy, fun b hb => ?_⟩
  obtain ⟨L1, L2⟩ := out_last F.told S (show 2 * g + b < 4 by omega)
  have hpos : outO W t i n + 4 * q + (2 * g + b) = 2 * (7168 * x + h) + b := by unfold outO; rw [hH]; omega
  rw [hpos] at L1 L2
  exact ⟨e, _, _, L1, L2, by simp [Exec.wv, Exec.acc?, S.ev, Op.mapR], byte_half _ hg hb⟩

/-- **And they are near the exact ones.** -/
theorem close_of {x : Nat} (hr : Row k.S C W.H k.j k.r x) {h : Nat} (hh : h < 7168) : Close k.S C W.H k.j k.r x h := by
  intro hc
  obtain ⟨outs, g1, g2⟩ := hr
  have hlen : (works k.S C k.j k.r x).length ≤ 7 := by
    unfold works; rw [List.length_cons, List.length_map]
    have := List.length_filter_le (fun p => decide (C.expert k.j k.r x p < 384)) (List.range 6)
    rw [List.length_range] at this; omega
  have types : ∀ w ∈ works k.S C k.j k.r x, w.type = Lachesis.Float.e4m3 ∨ w.type = Lachesis.Float.e2m1 := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact .inl rfl
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hw; exact .inr rfl
  obtain ⟨vs, h1, h2⟩ := Lachesis.MegaMoeEightGpus.near hlen types g1 hc hh
  obtain ⟨s, y, a1, a2, a3⟩ := g2 h hh vs h1
  obtain ⟨b1, b2⟩ := h2 s y a1 a2
  exact ⟨y, a3, b1, b2⟩
end World
end Lachesis.MegaMoeEightGpus
