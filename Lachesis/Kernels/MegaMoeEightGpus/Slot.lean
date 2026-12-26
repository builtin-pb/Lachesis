import Kernels.MegaMoeEightGpus.Turn

/-! # What a lane reads of its task is what the scheduler wrote in that round -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Word `x` of slot `s` in block `c`. -/
def slot4 (k : Job) (c s x : Nat) : List Loc := (List.range 4).map fun j => sm k c (229376 + 32 * s + 4 * x + j)
theorem mem_slot4 {c s x c' o : Nat} : sm k c' o ∈ slot4 k c s x ↔ c' = c ∧ 229376 + 32 * s + 4 * x ≤ o ∧ o < 229376 + 32 * s + 4 * x + 4 := by
  simp only [slot4, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, h, e⟩; obtain ⟨rfl, rfl⟩ := sm_inj e; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨o - (229376 + 32 * s + 4 * x), by omega, by rw [show 229376 + 32 * s + 4 * x + (o - (229376 + 32 * s + 4 * x)) = o by omega]⟩

/-- Every barrier's word has one name. -/
theorem mb_address {c o : Nat} : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address (mb k c o) = some 0 := by
  rw [World.mb_cons, sm_def]; exact Launches.address_own (by intro _ _ h; cases h) _

namespace World

/-- Event `w` writes word `x` of block `c`'s task of round `n`. -/
def SlotW (W : World k C) (c n x : Nat) (w : W.E) : Prop := ∃ (u : Thread k) (iu : Nat) (i0 : W.E) (y : Nat), W.Past u iu ∧ iu < (W.runs u).length ∧ ld u.1 + ln u = c ∧ ln u < 2 ∧ u.1.val = ld c ∧ wp u = 7 ∧ W.tn u iu = n ∧ fillS (W.pc u iu) = true ∧ half (W.pc u iu) = x / 4 ∧
  W.H.ev i0 = .own u (u, iu) 0 (.issue .elem) ∧ W.H.ev w = .unit i0 ⟨slot4 k c (n % 2) x, .write .weak y⟩ ∧
  ∃ a xs mb' b, line (W.pc u iu) = (none, .stAsync 4 a xs mb') ∧ xs[x % 4]? = some b ∧ ∃ v, (W.st u iu).val (env k u) b = some v ∧ y = v % 2 ^ 32

theorem slot4_lone {c s x : Nat} : ∀ l ∈ slot4 k c s x, (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l := fun l hl => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl; infer_instance

/-- **What a lane's returned wait has heard of the scheduler**: each half's signal of each round. -/
theorem heard_fill {c s m : Nat} {q : W.E} (hq : (taskP W).wait ⟨true, c, s⟩ m q) {j h : Nat} (hj : j < m) (hh : h < 2) :
    ∃ (u : Thread k) (iu : Nat) (i0 a : W.E) (v : Val), W.Past u iu ∧ iu < (W.runs u).length ∧ ld u.1 + ln u = c ∧ ln u < 2 ∧ u.1.val = ld c ∧ wp u = 7 ∧ W.tn u iu = 2 * j + s ∧ fillS (W.pc u iu) = true ∧ half (W.pc u iu) = h ∧
      W.H.ev i0 = .own u (u, iu) 0 (.issue .elem) ∧ W.H.ev a = .unit i0 (.signal (mb k c (229728 + 8 * s)) (.mb 0 (-16)) v) ∧ W.H.Before a q ∧ W.H.Sync a q := by
  obtain ⟨a, ha, hb, hsync⟩ := ((W.rules.good W.ha q).wait hq).reached j hj (1 + h) (show 1 + h < 3 by omega)
  obtain ⟨hs, u, iu, i0, hpa, hi, h0, hln, h1, hp, hhit⟩ := arr_fill.1 ha
  obtain ⟨g1, g2, g3⟩ := hp.resolve_left fun h => by omega
  obtain ⟨-, t, i, n, v, -, htc, -, -, -, -, -, hqe⟩ := wait_fill.1 hq
  obtain ⟨w1, r1⟩ := at_sched hi hpa (fills_sched (.inr g2))
  rcases hhit.upd with ⟨rfl, _, _, _, h6, -⟩ | ⟨v', h6⟩
  · rw [g3] at h6; cases h6
  rw [ite_eq_right (by omega)] at h6
  have hca : W.H.ctaOf a = (k.κ.val, c) := cta_unit h6 g3 (show (Access.signal (mb k c (229728 + 8 * s)) (.mb 0 (-16)) v' : Access Loc W.E .unit).fp = _ from mb_cons)
  have hcq : W.H.ctaOf q = (k.κ.val, c) := by rw [cta_own hqe, htc]
  have hsy := hsync ⟨.inr ⟨?_, ?_⟩, ?_, fun _ _ => ⟨fun l => by unfold Exec.In; rw [fp_unit_lone h6 mb_lone, fp_own_lone hqe mb_lone]; exact Iff.rfl, .inl (by unfold Exec.address; rw [h6, hqe]; exact mb_address.trans mb_address.symm)⟩⟩
  · exact ⟨u, iu, i0, a, v', hpa, hi, h0, hln, by unfold rk ld at *; omega, w1, h1, g2, by omega, g3, h6, hb, hsy.2 (by simp [Exec.rel, Exec.acc?, h6, Access.signal, Op.rel]) (by simp [Exec.acq, Exec.acc?, hqe, Op.acq])⟩
  · simp [ScopeIncludes, scope?, acc?, h6, Access.signal, Op.scope?, cluOf, hca, hcq]
  · simp [ScopeIncludes, scope?, acc?, hqe, Op.scope?, hca, hcq]
  · rw [proxy_own hqe (by simp)]; simp [Exec.proxy, h6, Access.signal, Op.obj, Op.operand?, Upd.obj]

/-- A half's writes are there with its issue. -/
theorem slot_there {u : Thread k} {iu : Nat} {i0 : W.E} (hi : iu < (W.runs u).length) (hp : W.Past u iu) (h2 : fillS (W.pc u iu) = true) (h3 : W.H.ev i0 = .own u (u, iu) 0 (.issue .elem)) {c n x : Nat} (hx : x < 8) (hc : ld u.1 + ln u = c) (hn : W.tn u iu = n) (hh : half (W.pc u iu) = x / 4) : ∃ w, W.SlotW c n x w ∧ W.H.issueOf w = some i0 := by
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨ls, ys, v, h6, ⟨a, xs, mb', hl, hxl, h7⟩, h8⟩ := sc_sig hi h2 hp hr (valid_of_ev h3 (by simp) hr)
  rw [hn] at h6 h8
  obtain ⟨w1, r1⟩ := at_sched hi hp (fills_sched (.inr h2))
  have hln := low_lane hi hp (.inr h2)
  have hls : ls[x % 4]? = some (slot4 k c (n % 2) x) := by
    rw [h6, List.getElem?_map, List.getElem?_range (by omega), hc]
    simp only [Option.map_some, Option.some.injEq, slot4, hh]
    refine List.map_congr_left fun j hj => ?_
    congr 1; omega
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h7
  obtain ⟨b, hb⟩ : ∃ b, xs[x % 4]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y, ys[x % 4]? = some y ∧ (W.st u iu).val (env k u) b = some y := by
    have hlt : x % 4 < ys.length := by omega
    refine ⟨_, List.getElem?_eq_getElem hlt, ?_⟩
    have := hget (x % 4)
    simpa [hb, List.getElem?_eq_getElem hlt] using this
  have hz : ((W.runs u)[iu].unit[0]?).bind (·[x % 4]?) = some (⟨slot4 k c (n % 2) x, .write .weak (y % 2 ^ 32)⟩ : Access Loc Nat .unit) := by
    rw [h8]
    simp only [List.getElem?_cons_zero, Option.bind_some]
    have hzip : (ls.zip ys)[x % 4]? = some (slot4 k c (n % 2) x, y) := by rw [List.getElem?_zip_eq_some]; exact ⟨hls, hy⟩
    rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hzip).1), List.getElem?_map, hzip]; rfl
  obtain ⟨w, i1, b1, g1, g2, name', g3⟩ := W.X.units h3 hr hz ((own_of hr).2 (by rw [h8]; rfl) : ownAt W.X.all u iu 0 0 = some (.issue .elem))
  obtain rfl : i1 = i0 := own_one hr (by rw [h8]; rfl) g2 h3
  have hb1 : b1 = ⟨slot4 k c (n % 2) x, .write .weak (y % 2 ^ 32)⟩ := by
    obtain ⟨fp, op⟩ := b1
    injection g3 with g4 g5
    simp only at g4 g5
    subst g4
    cases op <;> simp [Op.mapR] at g5
    obtain ⟨rfl, rfl⟩ := g5; rfl
  refine ⟨w, ⟨u, iu, i1, y % 2 ^ 32, hp, hi, hc, hln, by unfold rk ld at *; omega, w1, hn, h2, hh, h3, by rw [g1, hb1], a, xs, mb', b, hl, hb, y, hy', rfl⟩, by simp [Exec.issueOf, g1]⟩

/-- A word of a round's task has one writer. -/
theorem slot_unique {c n x : Nat} {w w' : W.E} (h : W.SlotW c n x w) (h' : W.SlotW c n x w') : w = w' := by
  obtain ⟨u, iu, i0, y, hp, hi, hc, hln, hu, hw, hn, h2, hh, h3, h4, -⟩ := h
  obtain ⟨u', iu', i0', y', hp', hi', hc', hln', hu', hw', hn', h2', hh', h3', h4', -⟩ := h'
  obtain rfl : u = u' := thr_ext (hu.trans hu'.symm) (hw.trans hw'.symm) (by unfold ld at *; omega)
  have hii : iu = iu' := by
    have ok : ∀ q, fillS q = true → (half q = 0 ∧ q ∈ [1199, 2703, 3107, 3203, 3229]) ∨ (half q = 1 ∧ q ∈ [1203, 2707, 3109, 3207, 3231]) := fun q h => (by decide : ∀ q ∈ fillsS, (half q = 0 ∧ q ∈ [1199, 2703, 3107, 3203, 3229]) ∨ (half q = 1 ∧ q ∈ [1203, 2707, 3109, 3207, 3231])) _ (fillS_mem.1 h)
    have T := W.way u
    rcases ok _ h2 with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases ok _ h2' with ⟨g1', g2'⟩ | ⟨g1', g2'⟩
    · exact T.once_turn_eq onceS0 hi hi' g2 g2' (hn.trans hn'.symm)
    · omega
    · omega
    · exact T.once_turn_eq onceS1 hi hi' g2 g2' (hn.trans hn'.symm)
  subst hii
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨ls, ys, v, h6, -, h8⟩ := sc_sig hi h2 hp hr (valid_of_ev h3 (by simp) hr)
  rw [hn] at h6 h8
  refine unit_one h4 h4' h3 h3' hr fun {u1 j1 u2 j2 a1 a2} g1 g2 f1 f2 _ _ => ?_
  rw [h8] at g1 g2
  have key : ∀ {u1 j1 : Nat} {a1 : Access Loc Nat .unit}, (([(ls.zip ys).map (fun (l, y) => (⟨l, .write .weak (y % 2 ^ 32)⟩ : Access Loc Nat .unit)) ++ [Access.signal (mb k (ld u.1 + ln u) (229728 + 8 * (n % 2))) (.mb 0 (-16)) v]] : List (List (Access Loc Nat .unit)))[u1]?).bind (·[j1]?) = some a1 → a1.fp = slot4 k c (n % 2) x → u1 = 0 ∧ j1 = x % 4 := fun {u1 j1 a1} g f => by
    match u1, g with
    | 0, g =>
      refine ⟨rfl, ?_⟩
      simp only [List.getElem?_cons_zero, Option.bind_some] at g
      by_cases hj : j1 < (ls.zip ys).length
      · rw [List.getElem?_append_left (by rw [List.length_map]; exact hj), List.getElem?_map] at g
        obtain ⟨⟨l, y⟩, g3, rfl⟩ := Option.map_eq_some_iff.1 g
        have g4 := (List.getElem?_zip_eq_some.1 g3).1
        rw [h6, List.getElem?_map] at g4
        obtain ⟨x0, g5, rfl⟩ := Option.map_eq_some_iff.1 g4
        obtain ⟨g6, g7⟩ := List.getElem?_eq_some_iff.1 g5
        rw [List.getElem_range] at g7
        rw [List.length_range] at g6
        subst g7
        have f : (List.range 4).map (fun j => sm k (ld u.1 + ln u) (229376 + 16 * half (W.pc u iu) + 32 * (n % 2) + (j1 * 4 + j))) = slot4 k c (n % 2) x := f
        have g8 : sm k (ld u.1 + ln u) (229376 + 16 * half (W.pc u iu) + 32 * (n % 2) + (j1 * 4 + 0)) ∈ slot4 k c (n % 2) x := by rw [← f]; exact List.mem_map_of_mem (f := fun j => sm k (ld u.1 + ln u) (229376 + 16 * half (W.pc u iu) + 32 * (n % 2) + (j1 * 4 + j))) (List.mem_range.2 (show 0 < 4 by decide))
        have := mem_slot4.1 g8
        omega
      · exfalso
        rw [List.getElem?_append_right (by rw [List.length_map]; omega)] at g
        have g := List.mem_singleton.1 (List.mem_of_getElem? g)
        rw [g] at f
        have := congrArg List.length f
        simp [mb, slot4, Access.signal] at this
    | u1 + 1, g => simp at g
  obtain ⟨rfl, rfl⟩ := key g1 f1
  obtain ⟨rfl, rfl⟩ := key g2 f2
  exact ⟨rfl, rfl⟩
end World
end Lachesis.MegaMoeEightGpus
