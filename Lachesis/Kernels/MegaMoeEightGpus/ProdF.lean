import Kernels.MegaMoeEightGpus.CellsN
import Kernels.MegaMoeEightGpus.ProdB

/-! # The scales in Tensor Memory

The scales of a step lie in the stage with four words together of the rows `m`, `32 + m`, `64 + m` and `96 + m`; the copy lays each four in one lane, and the same in all quarters of the lanes. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i : Nat} {e i0 q0 : W.E}

/-- A term with `v` for every part that is `c`. -/
def putT (c : Term) (v : Nat) (t : Term) : Term := bif sameT t c then .lit v else match t with
  | .unary o x => .unary o (putT c v x)
  | .binary o x y => .binary o (putT c v x) (putT c v y)
  | .ternary o x y z => .ternary o (putT c v x) (putT c v y) (putT c v z)
  | .disp x w n => .disp (putT c v x) w n
  | t => t
theorem putT_eval {ρ : Valuation} {c : Term} {v : Nat} (h : c.eval ρ = v) : ∀ t : Term, (putT c v t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | lit | var | part => unfold putT; cases hs : sameT _ c <;> simp only [Bool.cond_true, Bool.cond_false] <;> (try rw [sameT_eq hs, h]; rfl)
  | unary o x ih => unfold putT; cases hs : sameT _ c <;> simp only [Bool.cond_true, Bool.cond_false]; (· simp only [Term.eval, ih]); (· rw [sameT_eq hs, h]; rfl)
  | binary o x y i1 i2 => unfold putT; cases hs : sameT _ c <;> simp only [Bool.cond_true, Bool.cond_false]; (· simp only [Term.eval, i1, i2]); (· rw [sameT_eq hs, h]; rfl)
  | ternary o x y z i1 i2 i3 => unfold putT; cases hs : sameT _ c <;> simp only [Bool.cond_true, Bool.cond_false]; (· simp only [Term.eval, i1, i2, i3]); (· rw [sameT_eq hs, h]; rfl)
  | disp x w n ih => unfold putT; cases hs : sameT _ c <;> simp only [Bool.cond_true, Bool.cond_false]; (· simp only [Term.eval, ih]); (· rw [sameT_eq hs, h]; rfl)

/-- Whether a tile has more than 128 rows. -/
def tallT : Term := .binary (.setp .gt 32 false) (.binary (.and 32) (.binary (.add 32) (.var 16972) (.lit 15)) (.lit 4294967280)) (.lit 128)
/-- Which of the eighteen 512 bytes of scales a copy takes, for stage `s`. -/
def cpIdx (p s : Nat) (tall : Bool) : Nat := bif Nat.beq p 2216 || Nat.beq p 2315 then 12 + s else bif tall && (Nat.beq p 2207 || Nat.beq p 2306) then 2 * s + 1 else 2 * s
def cpD : List (Nat × Nat) := [(2201, 0), (2207, 0), (2216, 0), (2300, 1), (2306, 1), (2315, 1)]
theorem cpD_ok : (∀ x ∈ cpD, x ∈ takeL ∧ x.2 < 2) ∧ ∀ p ∈ cpLs, ∃ δ, (p, δ) ∈ cpD := by
  refine ⟨by decide, ?_⟩
  have key : ∀ p ∈ cpLs, ∃ x ∈ cpD, x.1 = p := by decide
  intro p hp
  obtain ⟨⟨_, δ⟩, h, rfl⟩ := key p hp
  exact ⟨δ, h⟩
def cpAsk (p : Nat) (v : Nat) (T : Term) : Term := putT tallT v (strip (expand [] p 40 T))
theorem cp_asks : (cpD.all fun (p, δ) => Nat.ble 24 p && Nat.blt p 6503 && (descAt p).any fun T => [(1, true), (0, false)].all fun (v, b) => onTurn p (cpAsk p v T) && tryAt p (cpAsk p v T) fun _ _ _ σ x => Nat.beq x (cpV (cpIdx p ((σ 129442 + δ) % 6) b))) = true := by decide +kernel

/-- **The words of a copy**, by their numbers. -/
theorem words_fp (hS : Setup k C) {n h : Nat} {L : List Loc} (h1 : SrcOf t (cpV n) h L) (hn : n < 18) (hh : h < 2) : ∀ v < 128, ∀ z < 4, L[4 * v + z]? = some (sm k (ld t.1 + h) (219136 + 512 * n + 4 * v + z)) := by
  intro v hv z hz
  obtain ⟨ss, cc, dc, g4, a2, g3, g6⟩ := h1
  have hsm : smBytes = 229764 := rfl
  obtain ⟨c, rfl, hc⟩ := sides_at hS g4
  have hci : [c 0, c 1][h]? = some (c h) := by rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> rfl
  obtain rfl := Option.some.inj (hci.symm.trans a2)
  have hw := List.all_eq_true.1 words_at n (List.mem_range.2 hn)
  rw [g3, Option.any_some] at hw
  have hw := List.all_eq_true.1 (List.all_eq_true.1 hw (v / 4) (List.mem_range.2 (by omega))) (v % 4) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  rw [Nat.beq_eq, show 4 * (v / 4) + v % 4 = v by omega] at hw
  obtain ⟨lls, g7, rfl⟩ := Option.map_eq_some_iff.1 g6
  have hget := (Front.mapM_getElem? g7).2 v
  have hword : (CpShape.s32x128b.words)[v]? = some (v / 4, v % 4) := by
    have := flat_at (f := fun r => (List.range 4).map (r, ·)) (n := 4) (j := v % 4) (m := 32) (i := v / 4) (fun _ => by simp) (by omega) (Nat.mod_lt _ (by decide))
    rw [show 4 * (v / 4) + v % 4 = v by omega, List.getElem?_map, List.getElem?_range (Nat.mod_lt _ (by decide))] at this
    exact this
  have h8 : ∀ {o : Nat} {l1 : List Loc}, (env k t).bytes .cluster 4 4 (adr (ld t.1 + h) o) = some l1 → l1.length = 4 ∧ (o + 4 ≤ smBytes → ∀ z < 4, l1[z]? = some (sm k (ld t.1 + h) (o + z))) := fun {o l1} hb => by
    unfold Env.bytes at hb
    obtain ⟨_, -, hb⟩ := bind_iff.1 hb
    obtain ⟨b1, b2⟩ := Front.mapM_getElem? hb
    refine ⟨by simpa using b1, fun ho z hz => ?_⟩
    have := b2 z
    rw [List.getElem?_range hz, Option.bind_some, adr_add] at this
    rw [← this]
    exact hS.both t (by unfold ld; omega) (by omega) (Nat.mod_one _) (Nat.mod_one _)
  have hlen : ∀ l ∈ lls, l.length = 4 := fun l hl => by
    obtain ⟨⟨r, j⟩, k1, k2⟩ := mapM_mem g7 _ hl
    have hr : r < 32 ∧ j < 4 := (by decide : ∀ x ∈ CpShape.s32x128b.words, x.1 < 32 ∧ x.2 < 4) _ k1
    have hw' := List.all_eq_true.1 words_at n (List.mem_range.2 hn)
    rw [g3, Option.any_some] at hw'
    have hw' := List.all_eq_true.1 (List.all_eq_true.1 hw' r (List.mem_range.2 hr.1)) j (List.mem_range.2 hr.2)
    rw [Nat.beq_eq] at hw'
    simp only [hw'] at k2
    rw [(hc h hh).1 _ (Nat.le_add_right ..) (by omega), Option.bind_eq_bind, Option.bind_some, Nat.add_sub_cancel_left] at k2
    exact (h8 k2).1
  rw [flatten_getElem? hlen hz]
  rw [hword, Option.bind_some] at hget
  simp only [hw] at hget
  rw [(hc h hh).1 _ (Nat.le_add_right ..) (by omega), Option.bind_eq_bind, Option.bind_some, Nat.add_sub_cancel_left] at hget
  obtain ⟨l1, hl1⟩ : ∃ l1, lls[v]? = some l1 := by
    have : lls.length = 128 := (Front.mapM_getElem? g7).1.trans (by decide)
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [hl1] at hget ⊢
  rw [Option.bind_some, (h8 hget).2 (by omega) z hz]

namespace World
/-- The place that a copy's descriptor names. -/
theorem cp_place (hi : i < (W.runs t).length) (hp : W.Past t i) {δ : Nat} (hx : (W.pc t i, δ) ∈ cpD) {tq : Term} (h : descAt (W.pc t i) = some tq) (h3 : 1 ≤ W.ρ t i 16972 ∧ W.ρ t i 16972 ≤ 192) :
    tq.eval (W.ρ t i) = cpV (cpIdx (W.pc t i) ((W.ρ t i 129442 + δ) % 6) (decide (128 < r16 (W.ρ t i 16972)))) := by
  have hok := List.all_eq_true.1 cp_asks _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hok
  obtain ⟨h24, hok⟩ := hok
  rw [h, Option.any_some] at hok
  have hcond : tallT.eval (W.ρ t i) = if 128 < r16 (W.ρ t i 16972) then 1 else 0 := by
    simp only [tallT, Term.eval, op_gt, op_and, op_add]
    rw [Nat.mod_eq_of_lt (show W.ρ t i 16972 + 15 < 2 ^ 32 by omega), and16 _ (by omega)]
    have : r16 (W.ρ t i 16972) ≤ 192 := by unfold r16; omega
    have h9 : (r16 (W.ρ t i 16972) % 2 ^ 32) % 2 ^ 32 = r16 (W.ρ t i 16972) := by omega
    rw [h9, Nat.mod_eq_of_lt (show 128 < 2 ^ 32 by decide)]
  have eval : ∀ v, tallT.eval (W.ρ t i) = v → (cpAsk (W.pc t i) v tq).eval (W.ρ t i) = tq.eval (W.ρ t i) := fun v hv => by
    unfold cpAsk
    rw [putT_eval hv, strip_eval, (W.way t).expand_ok (W.set.hmap t) hi.le rfl ((W.way t).pc_lt hi) (ks := []) (by intro x hx; cases hx) 40 tq]
  have look : ∀ {v : Nat} {b : Bool}, tallT.eval (W.ρ t i) = v → (onTurn (W.pc t i) (cpAsk (W.pc t i) v tq) && tryAt (W.pc t i) (cpAsk (W.pc t i) v tq) fun _ _ _ σ x => Nat.beq x (cpV (cpIdx (W.pc t i) ((σ 129442 + δ) % 6) b))) = true → tq.eval (W.ρ t i) = cpV (cpIdx (W.pc t i) ((W.ρ t i 129442 + δ) % 6) b) := fun {v b} hv h => by
    rw [Bool.and_eq_true] at h
    obtain ⟨σ, h1, h2⟩ := tried hi hp h24 h.2
    obtain ⟨u, h3, h4⟩ := List.any_eq_true.1 h.1
    rw [Nat.beq_eq] at h4; subst h4
    rw [Nat.beq_eq, h2 _ h3 (by decide), eval v hv] at h1
    exact h1
  by_cases ht : 128 < r16 (W.ρ t i 16972)
  · rw [ite_eq_left ht] at hcond
    rw [decide_eq_true ht]
    exact look hcond (List.all_eq_true.1 hok (1, true) (by decide))
  · rw [ite_eq_right ht] at hcond
    rw [decide_eq_false ht]
    exact look hcond (List.all_eq_true.1 hok (0, false) (by decide))

/-- **A scale's cell holds the word that the copy took**: byte `z` of cell `(x, col + j)` is that of word `4 (x mod 32) + j`. -/
theorem scale_word (TN : Sums W) {c x v h δ : Nat} (he : W.H.ev e = .unit i0 ⟨cpCells k c (x / 32) (cpCol (W.pc t i) h), .copy q0⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true))) (hx : (W.pc t i, δ) ∈ cpD) (hx128 : x < 128) (hc : ld c = ld t.1) (hv : v < 4) {val : Nat → Nat}
    (hF : ∀ z < 4, W.Finds q0 (sm k c (219136 + 512 * cpIdx (W.pc t i) ((W.ρ t i 129442 + δ) % 6) (decide (128 < r16 (W.ρ t i 16972))) + 4 * (4 * (x % 32) + v) + z)) (val z)) :
    ∃ p wa, (W.H.fp e)[p]? = some (k.own (.cell c x (cpCol (W.pc t i) h + v))) ∧ (W.H.wv e).part 32 p = some wa ∧ ∀ z < 4, bits wa (8 * z) 8 = val z := by
  have hi := in_runs h0
  have hp := past_of h0
  have hpc : W.pc t i ∈ cpLs := (by decide : ∀ x ∈ cpD, x.1 ∈ cpLs) _ hx
  obtain ⟨w6, r0⟩ := solo_role hi hp (List.mem_append_left _ (List.mem_append_right _ hpc))
  obtain ⟨n, -, -, m3, m4, -⟩ := mat_rows TN w6 r0 hi.le hp ((by decide : ∀ p ∈ cpLs, 2110 ≤ p ∧ p < 2377) _ hpc)
  obtain ⟨L, u, tq, h1, h2, h3⟩ := scales_src TN he (by omega) h0 hpc
  rw [cp_place hi hp hx h2 ⟨m3, m4⟩] at h3
  obtain ⟨idx, hidx⟩ : ∃ idx, idx = cpIdx (W.pc t i) ((W.ρ t i 129442 + δ) % 6) (decide (128 < r16 (W.ρ t i 16972))) := ⟨_, rfl⟩
  rw [← hidx] at h3 hF
  have hidx15 : idx < 18 := by
    have : (W.ρ t i 129442 + δ) % 6 < 6 := Nat.mod_lt _ (by decide)
    rw [hidx]; unfold cpIdx
    cases (Nat.beq (W.pc t i) 2216 || Nat.beq (W.pc t i) 2315) <;> cases (decide (128 < r16 (W.ρ t i 16972)) && (Nat.beq (W.pc t i) 2207 || Nat.beq (W.pc t i) 2306)) <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  have hw := words_fp W.set h3 hidx15 (by unfold ld at hc ⊢; omega) (4 * (x % 32) + v) (by omega)
  have hcc : ld t.1 + (c - ld t.1) = c := by unfold ld at hc ⊢; omega
  rw [hcc] at hw
  have hrv : W.H.rv q0 = u := by simp [Exec.rv, Exec.acc?, h1, Op.rv?]
  have part : ∀ z < 4, u.part 8 (4 * (4 * (x % 32) + v) + z) = some (val z) := fun z hz => by
    rw [← hrv]
    exact hF z hz _ (unit_at_sm h1 (hw z hz))
  obtain ⟨n0, hn0⟩ : ∃ n, u = .num n := by
    have := part 0 (by decide)
    cases u with
    | num n => exact ⟨n, rfl⟩
    | _ => cases this
  subst hn0
  refine ⟨4 * (x % 32) + v, bits n0 (32 * (4 * (x % 32) + v)) 32, ?_, by simp [Exec.wv, Exec.acc?, he, hrv, Val.part], fun z hz => ?_⟩
  · refine unit_at_cell he ?_
    simp only
    unfold cpCells CpShape.words
    rw [List.getElem?_map]
    have := flat_at (f := fun r => (List.range CpShape.s32x128b.cols).map (r, ·)) (n := 4) (j := v) (m := CpShape.s32x128b.rows) (i := x % 32) (fun _ => by simp [CpShape.cols]) (by change x % 32 < 32; omega) hv
    rw [this, List.getElem?_map, show CpShape.s32x128b.cols = 4 from rfl, List.getElem?_range hv]
    simp only [Option.map_some, Option.some.injEq]
    rw [Nat.div_add_mod]
  · have := part z hz
    simp only [Val.part, Option.some.injEq] at this
    rw [← this]
    unfold bits
    rw [bits_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]; congr 3; omega
end World
end Lachesis.MegaMoeEightGpus
