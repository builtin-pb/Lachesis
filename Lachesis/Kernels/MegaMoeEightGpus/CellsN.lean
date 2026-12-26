import Kernels.MegaMoeEightGpus.CellsR
import Kernels.MegaMoeEightGpus.LoadG

/-! # Two copies of scales of one step write the same -/

namespace Lachesis.Exec
variable {I : Ids} {E : Type} {G : Exec I E} {r r' : E}

/-- Two reads of the same places from the same writes of numbers return the same number. -/
theorem Admitted.rv_same (h : G.Admitted) (hr : G.Reads r) (hr' : G.Reads r') (hfp : G.fp r = G.fp r') {k : Nat} (hk : ∀ l ∈ G.fp r, (G.space l).bits = k) (hne : G.fp r ≠ [])
    (src : ∀ l ∈ G.fp r, ∃ w n, G.rf w l r ∧ G.rf w l r' ∧ G.wv w = .num n) : G.rv r = G.rv r' ∧ ∃ n, G.rv r = .num n := by
  have num : ∀ {r : E}, G.Reads r → (∀ l ∈ G.fp r, ∃ w n, G.rf w l r ∧ G.wv w = .num n) → (∃ n, G.rv r = .num n ∧ n < 2 ^ ((G.fp r).map fun l => (G.space l).bits).sum) ∧ ∀ w l, G.rf w l r → (G.wv w).obj = false ∧ ∀ i j x, (G.fp r)[i]? = some l → (G.fp w)[j]? = some l → (G.wv w).part (G.space l).bits j = some x → (G.rv r).part (G.space l).bits i = some x := fun {r} hr hs => by
    rcases h.wf.rv_wf r hr with ⟨ho, w', l, hw', hv⟩ | h1
    · exfalso
      obtain ⟨w, n, h1, h2⟩ := hs l (h.wf.rf_wf w' l r hw').2.2.2
      rw [hv, h.wf.rf_unique w' w l r hw' h1, h2] at ho; cases ho
    · exact h1
  obtain ⟨⟨n, h1, h2⟩, h3⟩ := num hr fun l hl => by obtain ⟨w, n, h1, -, h2⟩ := src l hl; exact ⟨w, n, h1, h2⟩
  obtain ⟨⟨n', h1', h2'⟩, h3'⟩ := num hr' fun l hl => by obtain ⟨w, n, -, h1, h2⟩ := src l (hfp ▸ hl); exact ⟨w, n, h1, h2⟩
  refine ⟨?_, n, h1⟩
  rw [h1, h1']; congr 1
  have ws : ∀ {ls : List I.Loc}, (∀ l ∈ ls, (G.space l).bits = k) → (ls.map fun l => (G.space l).bits).sum = k * ls.length := fun {ls} => by
    induction ls with
    | nil => intro _; rfl
    | cons a ls ih => intro h; rw [List.map_cons, List.sum_cons, h a (.head _), ih fun l hl => h l (.tail _ hl), List.length_cons, Nat.mul_succ, Nat.add_comm]
  rw [← hfp] at h2'
  rw [ws hk] at h2 h2'
  refine num_eq_of_parts (k := k) h2 h2' fun i hi => ?_
  have hl : (G.fp r)[i]? = some (G.fp r)[i] := List.getElem?_eq_getElem hi
  have hkl : (G.space (G.fp r)[i]).bits = k := hk _ (List.getElem_mem hi)
  obtain ⟨w, m, a1, a2, a3⟩ := src _ (List.getElem_mem hi)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (h.wf.rf_wf _ _ _ a1).2.2.1
  have b1 := (h3 w _ a1).2 i j (bits m (k * j) k) hl hj (by rw [a3, hkl, Val.part])
  have b2 := (h3' w _ a2).2 i j (bits m (k * j) k) (hfp ▸ hl) hj (by rw [a3, hkl, Val.part])
  rw [h1, hkl, Val.part, Option.some.injEq] at b1
  rw [h1', hkl, Val.part, Option.some.injEq] at b2
  exact b1.trans b2.symm
end Lachesis.Exec

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u s : Thread k} {i i' j j' n n' c x y r : Nat} {e e' q q' a i0 i1 : W.E}

private theorem bytes_ne {e : Env Nat Loc} {sp : Win} {al m n : Nat} {ls : List Loc} (h : e.bytes sp al m n = some ls) (hm : 0 < m) : ls ≠ [] := by
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  have := (Front.mapM_getElem? h).1
  rw [List.length_range] at this
  rintro rfl; simp at this; omega
/-- What a unit reads of shared memory is just the places that it names. -/
theorem unit_sm {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) (hl : ∀ l ∈ b.fp, ∃ c o, l = sm k c o) : W.H.fp e = b.fp :=
  fp_unit_lone h fun l h1 => by obtain ⟨c, o, rfl⟩ := hl l h1; rw [sm_def]; exact lone_own k.S nofun

/-- The number of a step's stage: the turn's, or the one after it. -/
def stT (h : Bool) : Term := bif h then .ternary .selp (.lit 0) (.binary (.add 32) (.var 129442) (.lit 1)) (.binary (.setp .eq 32 false) (.var 129442) (.lit 5)) else .var 129442
/-- Where the tokens' scales of the step lie; where the second copy's do; and a descriptor of such a place. -/
def scT (h : Bool) : Term := .binary (.add 32) (.ternary (.madLo 32) (stT h) (.lit 1016) (.binary (.add 32) (.disp (.var 4) 64 1024) (.binary (.shl 32) (stT h) (.lit 3)))) (.lit 219136)
def sc2T (h : Bool) : Term := .binary (.shr 32 false) (.binary (.add 32) (scT h) (.ternary .selp (.lit 512) (.lit 0) (.binary (.setp .gt 32 false) (.binary (.and 32) (.binary (.add 32) (.var 16972) (.lit 15)) (.lit 4294967280)) (.lit 128)))) (.lit 4)
def deT (x : Term) (m : Nat) : Term := .binary (.or 64) (.unary (.cvt 64 32 false) (.binary (.and 32) x (.lit m))) (.lit 70403103916032)
def descAt (p : Nat) : Option Term := match line p with | (none, .tcCp _ _ _ q) => rd (bankAt p) q | _ => none
theorem cp_terms : (descAt 2201).any (fun t => sameT (strip t) (strip (deT (.binary (.shr 32 false) (scT false) (.lit 4)) 16320))) = true ∧ (descAt 2207).any (fun t => sameT (strip t) (strip (deT (sc2T false) 16383))) = true ∧
    (descAt 2300).any (fun t => sameT (strip t) (strip (deT (.binary (.shr 32 false) (scT true) (.lit 4)) 16320))) = true ∧ (descAt 2306).any (fun t => sameT (strip t) (strip (.binary (.or 64) (.unary (.cvt 64 32 false) (.var 18524)) (.lit 70403103916032)))) = true ∧
    (raw 2303).any (fun t => sameT (strip t) (strip (.binary (.and 32) (sc2T true) (.lit 16383)))) = true := by decide +kernel
/-- In a tile of at most 128 rows both copies name one place. -/
theorem de_same : ∀ rk < 2, ∀ s < 6, ((rk * 2 ^ 24 + 1024 + 1024 * s + 219136) / 16) &&& 16320 = ((rk * 2 ^ 24 + 1024 + 1024 * s + 219136) / 16) &&& 16383 := by decide +kernel
theorem stT_eval {ρ : Valuation} {h : Bool} (h1 : ρ 129442 ≤ 5) : ∃ s < 6, (stT h).eval ρ = s := by
  cases h with
  | false => exact ⟨ρ 129442, by omega, rfl⟩
  | true =>
    refine ⟨_, ?_, rfl⟩
    simp only [stT, Bool.cond_true, Term.eval, op_sel, op_eq, op_add]
    by_cases h2 : ρ 129442 % 2 ^ 32 = 5 % 2 ^ 32
    · rw [ite_eq_left h2, ite_eq_right (by decide)]; decide
    · rw [ite_eq_right h2, ite_eq_left rfl]; omega
theorem scT_eval {ρ : Valuation} {h : Bool} {rk : Nat} (h4 : ρ 4 = rk * 2 ^ 24) (hr : rk < 2) (h1 : ρ 129442 ≤ 5) : ∃ s < 6, (scT h).eval ρ = rk * 2 ^ 24 + 1024 + 1024 * s + 219136 := by
  obtain ⟨s, h2, h3⟩ := stT_eval (h := h) h1
  refine ⟨s, h2, ?_⟩
  have e : (Term.disp (.var 4) 64 1024).eval ρ = rk * 2 ^ 24 + 1024 := by
    rw [show (1024 : Int) = ((1024 : Nat) : Int) from rfl, disp_eval]; simp only [Term.eval, h4]; omega
  rw [show (scT h).eval ρ = AluOp.apply (.add 32) [AluOp.apply (.madLo 32) [(stT h).eval ρ, 1016, AluOp.apply (.add 32) [(Term.disp (.var 4) 64 1024).eval ρ, AluOp.apply (.shl 32) [(stT h).eval ρ, 3]]], 219136] from rfl, h3, e]
  simp only [op_add, op_mad, op_shl 32 _ 3 (by decide) (by decide)]
  omega
theorem de_eq {ρ : Valuation} {h : Bool} {rk : Nat} (h4 : ρ 4 = rk * 2 ^ 24) (hr : rk < 2) (h1 : ρ 129442 ≤ 5) (h2 : ρ 16972 ≤ 192) (h3 : ¬128 < r16 (ρ 16972)) : (Term.binary (.and 32) (sc2T h) (.lit 16383)).eval ρ = (Term.binary (.and 32) (.binary (.shr 32 false) (scT h) (.lit 4)) (.lit 16320)).eval ρ := by
  obtain ⟨s, h5, h6⟩ := scT_eval (h := h) h4 hr h1
  have e : (sc2T h).eval ρ = (rk * 2 ^ 24 + 1024 + 1024 * s + 219136) / 16 := by
    rw [show (sc2T h).eval ρ = AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [(scT h).eval ρ, (Term.ternary .selp (.lit 512) (.lit 0) (.binary (.setp .gt 32 false) (.binary (.and 32) (.binary (.add 32) (.var 16972) (.lit 15)) (.lit 4294967280)) (.lit 128))).eval ρ], 4] from rfl, h6]
    have e2 : (Term.ternary .selp (.lit 512) (.lit 0) (.binary (.setp .gt 32 false) (.binary (.and 32) (.binary (.add 32) (.var 16972) (.lit 15)) (.lit 4294967280)) (.lit 128))).eval ρ = 0 := by
      simp only [Term.eval, op_sel, op_gt, op_and, op_add]
      rw [Nat.mod_eq_of_lt (show ρ 16972 + 15 < 2 ^ 32 by omega), and16 _ (by omega)]
      have : r16 (ρ 16972) ≤ 192 := by unfold r16; omega
      rw [ite_eq_right (show ¬ _ % _ < _ % _ % _ by omega)]; rfl
    rw [e2, op_add, op_shr 32 _ 4 (by decide) (by decide)]; omega
  rw [show (Term.binary (.and 32) (sc2T h) (.lit 16383)).eval ρ = AluOp.apply (.and 32) [(sc2T h).eval ρ, 16383] from rfl, e,
    show (Term.binary (.and 32) (.binary (.shr 32 false) (scT h) (.lit 4)) (.lit 16320)).eval ρ = AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [(scT h).eval ρ, 4], 16320] from rfl, h6, op_and, op_and, op_shr 32 _ 4 (by decide) (by decide),
    show (rk * 2 ^ 24 + 1024 + 1024 * s + 219136) % 2 ^ 32 / 2 ^ 4 = (rk * 2 ^ 24 + 1024 + 1024 * s + 219136) / 16 by omega, de_same rk hr s h5]

namespace World
/-- **Two copies into the same columns in one step read the same places.** -/
theorem cp_same (TN : Sums W) (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (hp : W.Past t i) (hq : W.Past t j) {tq tq' : Term} (h : W.pc t i = 2201 ∧ W.pc t j = 2207 ∧ j = i + 6 ∨ W.pc t i = 2300 ∧ W.pc t j = 2306 ∧ j = i + 6)
    (h1 : descAt (W.pc t i) = some tq) (h2 : descAt (W.pc t j) = some tq') (hr : ¬128 < r16 (W.ρ t i 16972)) : tq.eval (W.ρ t i) = tq'.eval (W.ρ t j) := by
  have T := W.way t
  have hij' : i ≤ j := by rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega
  have hij : j = i + 6 := by rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact h
  have hstr : ∀ m, i ≤ m → m ≤ j → W.pc t m = W.pc t i + (m - i) := fun m m1 m2 => by
    obtain ⟨-, g2⟩ := T.stretch hj.le rfl (T.pc_lt hj)
    have hh : headOf (W.st t j).pc ≤ (W.st t j).pc - 6 ∧ 6 ≤ (W.st t j).pc := by
      rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [show (W.st t j).pc = _ from h] <;> decide +kernel
    have h3 := g2 (j - m) (by omega)
    rw [show j - (j - m) = m by omega] at h3
    change W.pc t m = W.pc t j - (j - m) at h3
    rw [h3]; rcases h with ⟨h4, h5, -⟩ | ⟨h4, h5, -⟩ <;> rw [h4, h5] <;> omega
  have hrow : ∀ j', i ≤ j' → j' ≤ j → W.ρ t j' 16972 = W.ρ t i 16972 := fun j' l1 l2 => by
    refine T.hold_ans (K := 2109) (k := 0) (by decide) (by decide) l1 (by omega) fun m m1 m2 h3 => ?_
    rw [show (W.st t m).pc = _ from hstr m (by omega) (by omega)] at h3
    rcases h with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] at h3 <;> omega
  have hstage : ∀ j', i ≤ j' → j' ≤ j → W.ρ t j' 129442 = W.ρ t i 129442 := fun j' l1 l2 => T.same (H := 2176) (by decide +kernel) (by decide) l1 (by omega) fun m m1 m2 h3 => by
    rw [show (W.st t m).pc = _ from hstr m (by omega) (by omega)] at h3
    rcases h with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] at h3 <;> omega
  have hwin : ∀ {m}, m < (W.runs t).length → W.ρ t m 4 = rk t * 2 ^ 24 := fun hm => (W.nx (List.getElem?_eq_getElem hm)).win.trans (W.set.window t)
  have h24 : (24 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ W.pc t i ∈ matLs := by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have hsm : W.ρ t i 129442 ≤ 5 := by
    exact (fit hi.le hp h24.1).1.small 129442 5 rfl
  obtain ⟨w6, r0⟩ := solo_role hi hp (List.mem_append_left _ h24.2)
  obtain ⟨n, -, -, -, h240, -⟩ := mat_rows TN w6 r0 hi.le hp (by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide)
  have ev : ∀ {ρ : Valuation} {t t' : Term}, sameT (strip t) (strip t') = true → t.eval ρ = t'.eval ρ := fun h => by rw [← strip_eval, sameT_eq h, strip_eval]
  -- the numbers are those of the second copy's line
  have e1 : ∀ m, i ≤ m → m ≤ j → ∀ x ∈ [4, 129442, 16972], W.ρ t m x = W.ρ t i x := by
    intro m l1 l2 x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hwin hi, hwin (by omega)]
    · exact hstage m l1 l2
    · exact hrow m l1 l2
  have hE : ∀ b, (Term.binary (.and 32) (sc2T b) (.lit 16383)).eval (W.ρ t j) = (Term.binary (.and 32) (.binary (.shr 32 false) (scT b) (.lit 4)) (.lit 16320)).eval (W.ρ t i) := fun b => by
    rw [← de_eq (h := b) (hwin hi) (rk_lt t) hsm h240 hr]
    exact uses_eval (us := [4, 129442, 16972]) (e1 j hij' le_rfl) (by cases b <;> decide)
  obtain ⟨c1, c2, c3, c4, c5⟩ := cp_terms
  rcases h with ⟨h4, h5, -⟩ | ⟨h4, h5, -⟩
  · rw [h4] at h1; rw [h5] at h2
    rw [h1, Option.any_some] at c1; rw [h2, Option.any_some] at c2
    rw [ev c1, ev c2]
    simp only [deT]
    rw [show ∀ (x : Term) (ρ : Valuation), (Term.binary (.or 64) (.unary (.cvt 64 32 false) x) (.lit 70403103916032)).eval ρ = AluOp.apply (.or 64) [AluOp.apply (.cvt 64 32 false) [x.eval ρ], 70403103916032] from fun _ _ => rfl, show ∀ (x : Term) (ρ : Valuation), (Term.binary (.or 64) (.unary (.cvt 64 32 false) x) (.lit 70403103916032)).eval ρ = AluOp.apply (.or 64) [AluOp.apply (.cvt 64 32 false) [x.eval ρ], 70403103916032] from fun _ _ => rfl, hE]
  · rw [h4] at h1; rw [h5] at h2
    rw [h1, Option.any_some] at c3; rw [h2, Option.any_some] at c4
    rw [ev c3, ev c4]
    have h18 : W.ρ t j 18524 = (Term.binary (.and 32) (sc2T true) (.lit 16383)).eval (W.ρ t j) := by
      obtain ⟨b1, b2, b3, b4⟩ := ans_seen W hj h5 (q := 2303) (by decide +kernel) (by decide)
      have hr2 := List.getElem?_eq_getElem b1
      have N := W.nx hr2
      obtain ⟨tx, a1, a2⟩ := (Option.any_eq_true _ _).1 c5
      have a3 := raw_ok N (by rw [show (W.st t (j - (2306 - 2303))).pc = 2303 from b3]; exact a1)
      rw [show (W.st t (j - (2306 - 2303))).pc = 2303 from b3] at a3
      have b5 := b4 0 (by decide)
      rw [show ans 2303 0 = 18524 from rfl] at b5
      rw [b5, a3, ev a2]
      exact uses_eval (us := [4, 129442, 16972]) (fun x hx => (e1 _ (by omega) (by omega) x hx).trans (e1 j hij' le_rfl x hx).symm) (by decide)
    simp only [deT]
    rw [show ∀ (x : Term) (ρ : Valuation), (Term.binary (.or 64) (.unary (.cvt 64 32 false) x) (.lit 70403103916032)).eval ρ = AluOp.apply (.or 64) [AluOp.apply (.cvt 64 32 false) [x.eval ρ], 70403103916032] from fun _ _ => rfl, show ∀ (x : Term) (ρ : Valuation), (Term.binary (.or 64) (.unary (.cvt 64 32 false) x) (.lit 70403103916032)).eval ρ = AluOp.apply (.or 64) [AluOp.apply (.cvt 64 32 false) [x.eval ρ], 70403103916032] from fun _ _ => rfl, ← hE, ← h18]
    rfl

/-- What a copy of scales writes it has read, as the same unit, where its descriptor says. -/
theorem scales_src (TN : Sums W) {q0 : W.E} {q col : Nat} (h : W.H.ev e = .unit i0 ⟨cpCells k c q col, .copy q0⟩) (hq : q < 4) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true))) (hpc : W.pc t i ∈ cpLs) :
    ∃ (L : List Loc) (v : Val) (tq : Term), W.H.ev q0 = .unit i0 ⟨L, .read .weak (.feed .src) v⟩ ∧ descAt (W.pc t i) = some tq ∧ SrcOf t (tq.eval (W.ρ t i)) (c - ld t.1) L := by
  obtain ⟨name, hinj, h2⟩ := W.named
  obtain ⟨t1, n1, u, j, rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  obtain ⟨a1, m, g1, g2, -⟩ := Prog.own_name h2 h0
  rw [h6] at g2; cases g2; cases g1
  have hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1)) := valid_of_ev h0 (by simp) h4
  obtain ⟨-, -, n, r, w, qs, tq, L, f, -, -, -, -, -, -, ⟨ad, hln⟩, a3, a4, rfl, a5⟩ := cp_at TN h4 (past_of h0) hv hpc
  obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
  have hu : u < 8 := by have := (List.getElem?_eq_some_iff.1 h8).1; simpa using this
  have h8' := h8
  rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at h8; subst h8
  injection h7 with h10 h11
  have hj : b0 = ⟨cpCells k (ld t.1 + u / 4) (u % 4) (cpCol (W.pc t i) r), .copy 0⟩ := by
    match j, h9 with
    | 0, h9 => simp at h9; subst h9; simp [Op.mapR] at h11
    | 1, h9 => simp at h9; exact h9.symm
    | j + 2, h9 => simp at h9
  subst hj
  simp only [Op.mapR, Op.copy.injEq] at h11
  have h10 : cpCells k c q col = cpCells k (ld t.1 + u / 4) (u % 4) (cpCol (W.pc t i) r) := h10
  have hc : c = ld t.1 + u / 4 := by
    have h12 : k.own (.cell c (32 * q + 0) (col + 0)) ∈ cpCells k (ld t.1 + u / 4) (u % 4) (cpCol (W.pc t i) r) := by rw [← h10]; exact mem_cpCells.2 ⟨0, by decide, 0, by decide, rfl⟩
    obtain ⟨_, -, _, -, h13⟩ := mem_cpCells.1 h12
    have h13 := (Prod.mk.inj h13).2
    injection h13
  have h15 := h2 q0
  rw [h11] at h15
  simp only [Prog.evAt, h4, h8', List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.some.injEq] at h15
  cases hev : W.H.ev q0 with
  | init l v => rw [hev] at h15; cases h15
  | own t r k x => rw [hev] at h15; cases h15
  | unit i1 b =>
    rw [hev] at h15
    simp only [Event.mapE] at h15
    injection h15 with h16 h17
    injection h17 with h18 h19
    obtain rfl : i1 = i0 := hinj (h16.symm.trans h6.symm)
    refine ⟨L u, f u, tq, ?_, by unfold descAt; rw [hln]; exact a3, by rw [hc, ← a4, Nat.add_sub_cancel_left]; exact a5 u hu⟩
    rcases b with ⟨f1, op⟩
    simp only at h18 h19
    subst h18
    cases op <;> simp [Op.mapR] at h19 ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨rfl, rfl, rfl⟩

/-- Every place of such a read is a byte of the stages' scales. -/
theorem src_bytes (hS : Setup k C) {n h : Nat} {L : List Loc} (h1 : SrcOf t (cpV n) h L) (hn : n < 18) : L ≠ [] ∧ ∀ l ∈ L, ∃ c o, 219136 + 512 * n ≤ o ∧ o < 219136 + 512 * n + 512 ∧ l = sm k c o := by
  obtain ⟨ss, cc, dc, g4, a2, g3, g6⟩ := h1
  have hsm : smBytes = 229764 := rfl
  have hmid := List.all_eq_true.1 stage_cps n (List.mem_range.2 hn)
  rw [g3, Option.any_some] at hmid
  obtain ⟨lls, g7, rfl⟩ := Option.map_eq_some_iff.1 g6
  have hc := List.mem_of_getElem? a2
  obtain ⟨i2, hi2, hsh⟩ := (side_of hS g4).2 cc hc
  constructor
  · intro h0
    have h2 := (Front.mapM_getElem? g7).1
    have h3 : lls ≠ [] := by rintro rfl; rw [List.length_nil] at h2; exact absurd h2 (by decide)
    obtain ⟨l1, h4⟩ := List.exists_mem_of_ne_nil _ h3
    have h5 : l1 = [] := (List.flatten_eq_nil_iff.1 h0) l1 h4
    subst h5
    obtain ⟨⟨r, j⟩, -, k2⟩ := mapM_mem g7 _ h4
    obtain ⟨_, -, k2⟩ := bind_iff.1 k2
    exact bytes_ne k2 (by decide) rfl
  · intro l hl
    obtain ⟨l1, g8, g9⟩ := List.mem_flatten.1 hl
    obtain ⟨⟨r, j⟩, k1, k2⟩ := mapM_mem g7 _ g8
    have k3 := List.all_eq_true.1 hmid _ k1
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at k3
    simp only at k2
    generalize dc.address false 4 r j = v1 at *
    obtain ⟨⟨w', a'⟩, k4, k2⟩ := bind_iff.1 k2
    rw [hsh v1 (by omega) (by omega)] at k4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj k4)
    obtain ⟨j', k5, k6⟩ := mem_bytes k2 g9
    obtain ⟨c', o', k7, -, k8, k9, rfl⟩ := hS.both_inv t k6
    rw [adr_add] at k9
    obtain ⟨rfl, rfl⟩ := adr_pair k7 hi2 (by omega) k8 k9
    exact ⟨_, _, by omega, by omega, rfl⟩

/-- The place that a copy of the tokens' scales names. -/
theorem desc_word (hi : i < (W.runs t).length) (hp : W.Past t i) {tq : Term} (h : descAt (W.pc t i) = some tq) (hpc : W.pc t i = 2201 ∨ W.pc t i = 2300) : ∃ n < 12, tq.eval (W.ρ t i) = cpV n := by
  obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i, δ) ∈ takeL := by rcases hpc with h | h <;> rw [h] <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  have hok := List.all_eq_true.1 takes_ok _ hx
  unfold takeOk at hok
  unfold descAt at h
  simp only at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hok
  obtain ⟨h24, hok⟩ := hok
  split at h
  swap
  · cases h
  rename_i hln
  rw [hln] at hok
  simp only [Bool.and_eq_true, h, Option.any_some] at hok
  obtain ⟨σ, h1, -⟩ := tried hi hp h24 hok.2.2
  have hne : (Nat.beq (W.pc t i) 2216 || Nat.beq (W.pc t i) 2315) = false := by rcases hpc with h | h <;> rw [h] <;> decide
  simp only [hne, Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h1
  have := Nat.mod_lt (σ 129442 + δ) (show 0 < 6 by decide)
  rcases h1.2 with h2 | h2
  · exact ⟨_, by omega, h2⟩
  · exact ⟨_, by omega, h2⟩

/-- The place that a copy of scales names. -/
theorem desc_any (hi : i < (W.runs t).length) (hp : W.Past t i) {tq : Term} (h : descAt (W.pc t i) = some tq) (hpc : W.pc t i ∈ cpLs) : ∃ n < 18, tq.eval (W.ρ t i) = cpV n := by
  obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i, δ) ∈ takeL := by
    obtain ⟨⟨_, δ⟩, h1, rfl⟩ := (by decide : ∀ p ∈ cpLs, ∃ x ∈ takeL, x.1 = p) _ hpc
    exact ⟨δ, h1⟩
  have hok := List.all_eq_true.1 takes_ok _ hx
  unfold takeOk at hok
  unfold descAt at h
  simp only at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hok
  obtain ⟨h24, hok⟩ := hok
  split at h
  swap
  · cases h
  rename_i hln
  rw [hln] at hok
  simp only [Bool.and_eq_true, h, Option.any_some] at hok
  obtain ⟨σ, h1, -⟩ := tried hi hp h24 hok.2.2
  have hm := Nat.mod_lt (σ 129442 + δ) (show 0 < 6 by decide)
  cases hc : (Nat.beq (W.pc t i) 2216 || Nat.beq (W.pc t i) 2315) with
  | true =>
    simp only [hc, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq] at h1
    exact ⟨_, by omega, h1.2⟩
  | false =>
    simp only [hc, Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h1
    rcases h1.2 with h2 | h2
    · exact ⟨_, by omega, h2⟩
    · exact ⟨_, by omega, h2⟩

/-- **Two copies of one step into the same columns write the same number.** -/
theorem copies_same (TN : Sums W) (L : Lent W) {q0 q1 : W.E} {q r r' : Nat} (h : W.H.ev e = .unit i0 ⟨cpCells k c q (cpCol (W.pc t i) r), .copy q0⟩) (hq : q < 4) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true))) (hpc : W.pc t i ∈ cpLs)
    (h' : W.H.ev e' = .unit i1 ⟨cpCells k c q (cpCol (W.pc t j) r'), .copy q1⟩) (h1 : W.H.ev i1 = .own t (t, j) 0 (.issue (.tcCp true))) (hpc' : W.pc t j ∈ cpLs)
    (hs : stp W t i = stp W t j) (hp : W.pc t i = 2201 ∧ W.pc t j = 2207 ∧ j = i + 6 ∨ W.pc t i = 2300 ∧ W.pc t j = 2306 ∧ j = i + 6) (hr : ¬128 < r16 (W.ρ t i 16972)) : W.H.wv e = W.H.wv e' ∧ ∃ n, W.H.wv e = .num n := by
  obtain ⟨L0, v0, tq, a1, a2, a3⟩ := scales_src TN h hq h0 hpc
  obtain ⟨L1, v1, tq', b1, b2, b3⟩ := scales_src TN h' hq h1 hpc'
  have h2 := cp_same TN (in_runs h0) (in_runs h1) (past_of h0) (past_of h1) hp a2 b2 hr
  rw [← h2] at b3
  obtain rfl := a3.one b3
  obtain ⟨n, hn, hw⟩ := desc_word (in_runs h0) (past_of h0) a2 (by rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
  rw [hw] at a3
  obtain ⟨c1, c2⟩ := src_bytes W.set a3 (by omega)
  have f0 : W.H.fp q0 = L0 := unit_sm a1 fun l hl => by obtain ⟨c, o, -, -, h⟩ := c2 l hl; exact ⟨c, o, h⟩
  have f1 : W.H.fp q1 = L0 := unit_sm b1 fun l hl => by obtain ⟨c, o, -, -, h⟩ := c2 l hl; exact ⟨c, o, h⟩
  have r0 : W.H.Reads q0 := by simp [Exec.Reads, Exec.acc?, a1, Op.reads]
  have r1 : W.H.Reads q1 := by simp [Exec.Reads, Exec.acc?, b1, Op.reads]
  have ni : ¬W.H.IsInit q0 := by rintro ⟨_, _, h⟩; rw [a1] at h; cases h
  obtain ⟨g1, n1, g2⟩ := W.ha.rv_same r0 r1 (f0.trans f1.symm) (k := 8) (fun l hl => by
      obtain ⟨c', o, -, -, rfl⟩ := c2 l (f0 ▸ hl); rw [(home_sm W c' o).2]; rfl) (by rw [f0]; exact c1) fun l hl => by
    rw [f0] at hl
    obtain ⟨c', o, d1, d2, rfl⟩ := c2 l hl
    obtain ⟨w0, e0⟩ := W.ha.wf.rf_total q0 _ r0 (show sm k c' o ∈ W.H.fp q0 by rw [f0]; exact hl)
    obtain ⟨w1, e1⟩ := W.ha.wf.rf_total q1 _ r1 (show sm k c' o ∈ W.H.fp q1 by rw [f1]; exact hl)
    obtain rfl := L.one a1 h0 b1 h1 hs (by omega) (by omega) e0 e1
    obtain ⟨n2, g3⟩ := L.numb (by omega) (by omega) e0 ni (by simp [Exec.obj, Exec.acc?, a1, Op.obj])
    exact ⟨w0, n2, e0, e1, g3⟩
  have w0 : W.H.wv e = W.H.rv q0 := by simp [Exec.wv, Exec.acc?, h]
  have w1 : W.H.wv e' = W.H.rv q1 := by simp [Exec.wv, Exec.acc?, h']
  exact ⟨by rw [w0, w1, g1], n1, by rw [w0, g2]⟩

/-- **A copy of scales writes a number.** -/
theorem scales_num (TN : Sums W) (L : Lent W) {q0 : W.E} {q col : Nat} (h : W.H.ev e = .unit i0 ⟨cpCells k c q col, .copy q0⟩) (hq : q < 4) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true))) (hpc : W.pc t i ∈ cpLs) : ∃ n, W.H.wv e = .num n := by
  obtain ⟨L0, v0, tq, a1, a2, a3⟩ := scales_src TN h hq h0 hpc
  obtain ⟨n, hn, hw⟩ := desc_any (in_runs h0) (past_of h0) a2 hpc
  rw [hw] at a3
  obtain ⟨c1, c2⟩ := src_bytes W.set a3 hn
  have f0 : W.H.fp q0 = L0 := unit_sm a1 fun l hl => by obtain ⟨c, o, -, -, h⟩ := c2 l hl; exact ⟨c, o, h⟩
  have r0 : W.H.Reads q0 := by simp [Exec.Reads, Exec.acc?, a1, Op.reads]
  have ni : ¬W.H.IsInit q0 := by rintro ⟨_, _, h⟩; rw [a1] at h; cases h
  obtain ⟨-, n1, g2⟩ := W.ha.rv_same r0 r0 rfl (k := 8) (fun l hl => by
      obtain ⟨c', o, -, -, rfl⟩ := c2 l (f0 ▸ hl); rw [(home_sm W c' o).2]; rfl) (by rw [f0]; exact c1) fun l hl => by
    rw [f0] at hl
    obtain ⟨c', o, d1, d2, rfl⟩ := c2 l hl
    obtain ⟨w0, e0⟩ := W.ha.wf.rf_total q0 _ r0 (show sm k c' o ∈ W.H.fp q0 by rw [f0]; exact hl)
    obtain ⟨n2, g3⟩ := L.numb (by omega) (by omega) e0 ni (by simp [Exec.obj, Exec.acc?, a1, Op.obj])
    exact ⟨w0, n2, e0, e0, g3⟩
  exact ⟨n1, by rw [← g2]; simp [Exec.wv, Exec.acc?, h]⟩
end World
end Lachesis.MegaMoeEightGpus
