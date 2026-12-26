import Kernels.MegaMoe.Weak
import Kernels.MegaMoe.Out
import Kernels.MegaMoe.Heads
import Kernels.MegaMoe.Scales

/-! # Which line may have written a word at the head of the buffer

Whatever threads are told: a line that clears, or one of a few in its own table. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The slices alone. -/
def slG : List (Nat × Iv) := tick ++ [(21521, ⟨0, 0, 15, 1, 0⟩)]
def slT : List (Nat × Iv) := [(120480, ⟨0, 0, 15, 1, 0⟩), (137120, ⟨0, 0, 15, 1, 0⟩), (137889, ⟨0, 0, 15, 1, 0⟩), (138400, ⟨0, 0, 15, 1, 0⟩)]
theorem slT_ok : (slT.all fun x => rangeOk [] (slT ++ slG) x) = true := by decide +kernel
theorem slG_ok : (slG.all givenOk) = true := by decide +kernel
def farG : List (Nat × Iv) := [(23468, ⟨0, 0, 4294967295, 1, 0⟩), (23532, ⟨0, 0, 15, 1, 0⟩), (144544, ⟨0, 0, 159, 1, 0⟩)]
def farT : List (Nat × Iv) := ranges.filter fun x => [28900, 33940, 34012, 39052, 39124].any (Nat.beq x.1) || Nat.ble 144000 x.1 && Nat.ble x.1 153000
theorem farT_ok : (farT.all fun x => rangeOk [] (farT ++ farG) x) = true := by decide +kernel
theorem farG_ok : (farG.all givenOk) = true := by decide +kernel
def farOk (p : Nat) : Bool := Nat.ble 118 p && (gtaps (line p).2).all fun x => Nat.ble x.2 16 && (rd (bankAt p) x.1).any fun t => (rngAt (farT ++ farG) p [] t).any (·.le ⟨1, 192314112, 371311872 - x.2, 1, 0⟩)
theorem fars_ok : ([3605, 4241, 4880].all farOk) = true := by decide +kernel

/-- What a term is at most, whatever its numbers. -/
def top : Term → Option Nat
  | .lit n => some n
  | .ternary .selp x y _ => (top x).bind fun a => (top y).map fun b => Nat.max a b
  | .binary (.mulWide 32 false) _ (.lit c) => some (4294967295 * c)
  | .binary (.add 64) x y => (top x).bind fun a => (top y).map fun b => Nat.add a b
  | .unary (.cvt 64 32 false) _ => some 4294967295
  | _ => none
theorem top_ok (ρ : Valuation) : ∀ {t : Term} {n : Nat}, top t = some n → t.eval ρ ≤ n := by
  intro t
  induction t with
  | lit m => intro n h; cases h; exact le_rfl
  | unary o x ih =>
    intro n h
    unfold top at h
    split at h <;> first | cases h; done | skip
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq; cases heq; cases h
      simp only [Term.eval, op_cvt]; omega
  | binary o x y ihx ihy =>
    intro n h
    unfold top at h
    split at h
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq; cases heq; cases h
      simp only [Term.eval, op_wide32]
      exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))) (Nat.mod_le ..)
    · rename_i heq; cases heq
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Term.eval, op_add]
      exact (Nat.mod_le ..).trans (Nat.add_le_add (ihx h1) (ihy h2))
    · rename_i heq; cases heq
    · cases h
  | ternary o x y z ihx ihy =>
    intro n h
    unfold top at h
    split at h
    · rename_i heq; cases heq
    · rename_i heq; cases heq
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Term.eval, op_sel]
      split
      · exact (ihy h2).trans (Nat.le_max_right _ _)
      · exact (ihx h1).trans (Nat.le_max_left _ _)
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · cases h
  | var | part | disp => intro n h; cases h
def highOk (p : Nat) : Bool := Nat.ble 118 p && (gtaps (line p).2).all fun x => Nat.ble x.2 16 && (rd (bankAt p) x.1).any fun t => match strip t with
  | .disp (.binary (.add 64) (.var 1036) t) 64 300532992 => (top t).any (Nat.ble · (2 ^ 62))
  | _ => false
theorem highs_ok : (second.all highOk) = true := by decide +kernel

/-- The lines that only clear. -/
def zeroSt (p : Nat) : Bool := match line p with
  | (none, .st _ (.sp .global) _ _ xs) => xs.all fun a => (rd (bankAt p) a).any fun t => sameT (strip t) (.lit 0)
  | _ => false
/-- The other lines' tables, but for the table of rows, which line 335 fills. -/
def putL : List (Nat × Nat × Nat) := [(292, 768, 896), (304, 17152, 17280), (306, 33536, 33664), (506, 246381312, 246465792), (509, 155357952, 155611384), (510, 155357956, 155611388), (573, 37632, 37984), (496, 235567872, 252434176), (763, 235567872, 245795584), (773, 246381312, 246465792), (776, 155357952, 155611384), (777, 155357956, 155611388), (845, 37632, 37984), (1132, 0, 4), (1155, 20, 28), (1163, 16, 20), (1287, 28, 36), (1309, 28, 36), (2590, 36, 44), (2612, 36, 44), (2753, 128, 136), (4918, 8426240, 8426944), (4921, 4231936, 4232288), (4938, 16814848, 16815200), (5411, 4, 8), (5426, 128, 136)]
def inTab (p lo hi : Nat) : Bool := Nat.ble 118 p && (gtaps (line p).2).all fun x => Nat.ble x.2 hi && (rd (bankAt p) x.1).any fun t => (rngAt (allAt facts (plainR ++ plainG) p) p [] t).any (·.le ⟨1, lo, hi - x.2, 1, 0⟩)
def handL : List Nat := 608 :: rowLs ++ clears.map (·.1)
def deadW (p : Nat) : Bool := Nat.ble 118 p && (consAt (allAt facts (plainR ++ plainG) p) p).any fun c => Nat.blt c.hi c.lo
def putOk (p : Nat) : Bool := !gwr (line p).2 || [3605, 4241, 4880].any (Nat.beq p) || second.any (Nat.beq p) || outLs.any (Nat.beq p) || Nat.beq p 335 || deadW p || handL.any (Nat.beq p) && zeroSt p ||
  zeroSt p && (inTab p 0 192106752 || inTab p 192314112 371311872) || putL.any fun x => Nat.beq x.1 p && inTab p x.2.1 x.2.2
theorem puts_ok : ((List.range len).all putOk) = true := by decide +kernel

theorem num_high {B z j o : Nat} (h64 : B + 371311872 ≤ 2 ^ 64) (hz : z ≤ 2 ^ 62) (hj : j < 16) (h : ((B + z) % 2 ^ 64 + 300532992) % 2 ^ 64 + j = B + o) (ho : o < 192314112) : False := by omega
namespace World
/-- Whoever reads it, a task's slice is below 16. -/
theorem slice_plain (W : World k d C) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 23532 ≤ 15 := by
  have G : ∀ (t : Thread k) (i : Nat), i ≤ (W.runs t).length → W.Past t i → Given W slG t i := fun t i => by
    induction i with
    | zero => intro _ _ j hj; omega
    | succ i ih =>
      intro hi hp j hj x hx hne
      by_cases hji : j < i
      · exact ih (by omega) (hp.mono (by omega)) j hji x hx hne
      obtain rfl : j = i := by omega
      have hil : j < (W.runs t).length := by omega
      have hpj : W.Past t j := hp.mono (by omega)
      have hd : W.Done t j := hp j (by omega)
      rcases List.mem_append.1 hx with hx | hx
      · have h := List.all_eq_true.1 tick_ok x hx
        split at h
        swap
        · cases h
        rename_i md dd pp a b c m hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, blt_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        obtain ⟨c1, c2, c3⟩ := ans_change W hil h3 hne
        have hpc : W.pc t j = (x.1 - 100) / 8 := by unfold ans at c1 c2 h2; omega
        rw [← hpc] at hl h2
        obtain ⟨u, i', tm, -, -, -, -, -, g6⟩ := shfl_gives hil hpj hd hl h1
        have : W.ρ t (j + 1) x.1 = tm.eval (W.ρ u i') % 2 ^ 32 := by
          rw [c3, hl, ← h2, Nat.sub_self]
          change ((W.st t (j + 1)).regs dd).getD 0 = _
          rw [g6]; rfl
        rw [this, (by decide +kernel : ∀ x ∈ tick, x.2 = ⟨0, 0, 4294967295, 1, 0⟩) x hx]
        exact num_ok W (by omega)
      · rw [List.mem_singleton] at hx; subst hx
        have K := (wide (F := []) rfl slT_ok slG_ok (by omega) hpj (ih (by omega) hpj)).1
        obtain ⟨c1, c2, c3⟩ := ans_change W hil (by decide) hne
        have hpc : W.pc t j = 2677 := by unfold ans at c1 c2; omega
        have R := spin_regs hil hpj (W.clean hpj) hpc
        obtain ⟨s3, s5, s6⟩ := spin2677
        rw [hpc] at c3
        rw [c3, show (21521 : Nat) - ans 2677 0 = 5 from rfl, s5]
        change InIv _ (((W.st t (j + 1)).regs 960).getD 0) _
        rw [R (960, W.ρ t j 137889) (by simp)]
        exact K (137889, ⟨0, 0, 15, 1, 0⟩) (by simp [slT])
  intro i
  induction i with
  | zero => intro _ _; rw [zero_at W t (by decide)]; decide
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hc : W.ρ t (j + 1) 23532 = W.ρ t j 23532
    · rw [hc]; exact ih hj.le hpj
    · obtain ⟨c1, c2, c3⟩ := ans_change W hj (by decide) hc
      have hpc : W.pc t j = 2929 := by unfold ans at c1 c2; omega
      obtain ⟨n, y, u, iu, -, g1, g2⟩ := read_task (p := 2929) (x := 3) (m := 1) (a := 140448) (by decide) hj (hp j (Nat.lt_succ_self j)) hpj hpc (j := 0) (by decide) rfl (by decide)
      rw [c3, hpc]
      change ((W.st t (j + 1)).regs 2292).getD 0 ≤ 15
      rw [g1, Option.getD_some]
      obtain ⟨a1, a2, -, -, -, -, g3⟩ := g2
      rcases g3 with ⟨-, tm, a5, g3⟩ | ⟨-, g3⟩
      · obtain rfl : tm = .var 138400 := (Option.some.inj a5).symm
        obtain ⟨z, e, -, g, -⟩ := (wide (F := []) rfl slT_ok slG_ok a1.le a2 (G u iu a1.le a2)).1 (138400, ⟨0, 0, 15, 1, 0⟩) (List.mem_append_left _ (by simp [slT]))
        have e : W.ρ u iu 138400 = 0 + z := e
        have g : z ≤ 15 := g
        simp only [Term.eval] at g3; omega
      · rw [g3]; decide

/-- The output is no part of the buffer. -/
theorem out_apart (W : World k d C) {m w o : Nat} (hm : m < 256 * w) (hw : w ≤ rows k) {j : Nat} (hj : j < 16) (ho : o < 371311872) : Arr.output.addr k + 16 * m + j ≠ bufA k + o := by
  intro h
  have ht := W.set.host.tensors
  have h0 := congrArg (·[0]?) ht
  have h1 := congrArg (·[1]?) ht
  simp only [List.getElem?_map, List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 h0
  obtain ⟨A, hA, hs'⟩ := Option.map_eq_some_iff.1 h1
  have ha : bufA k = B.base := by unfold bufA Arr.addr; rw [show Arr.nth .buffer = 0 from rfl, hB]; rfl
  have hb : Arr.output.addr k = A.base := by unfold Arr.addr; rw [show Arr.nth .output = 1 from rfl, hA]; rfl
  have hdis := W.set.admits.apart
  have hd := hdis 0 1 B A hB hA (by decide)
  have hs : B.size = 371311872 := hs
  have hs' : A.size = 4096 * rows k := by rw [hs']; rfl
  have : 16 * m + 16 ≤ 4096 * rows k := by have := Nat.mul_le_mul_left 256 hw; omega
  omega

/-- **Who may have written a word at the head of the buffer**: a line that clears, or a line of the list in its table, or line 335 in the table of rows. -/
theorem put_by {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : gwr (line (W.pc t i)).2 = true) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) (h : v + j = bufA k + o) (ho : o < 192314112) :
    zeroSt (W.pc t i) = true ∧ o < 192106752 ∨ (∃ x ∈ putL, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2) ∨ W.pc t i = 335 ∧ 21140224 ≤ o ∧ o < 22246144 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hs := starts_ok W t
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hok := List.all_eq_true.1 puts_ok _ (List.mem_range.2 N.lt)
  change putOk (W.pc t i) = true at hok
  have hW := wide plainF_ok plainR_ok plainG_ok hi.le hp (plain_given W i hi.le hp)
  have K : 118 ≤ W.pc t i → Known (starts k t) (allAt facts (plainR ++ plainG) (W.pc t i)) (W.pc t i) (W.ρ t i) := fun h118 =>
    known hi hp h118 (fun _ _ => rfl) (fit hi.le hp (le_trans (by decide) h118)).1.small fun x hx => (List.mem_append.1 hx).elim (hW.2 N.lt x) (hW.1 x)
  have tab : ∀ {lo hi' : Nat}, inTab (W.pc t i) lo hi' = true → lo ≤ o ∧ o < hi' := fun {lo hi'} ht => by
    unfold inTab at ht
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at ht
    have h2 := List.all_eq_true.1 ht.2 y hy
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
    obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h2.2
    obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
    obtain ⟨z, z1, z2, z3, -⟩ := le_ok ((K ht.1).at_ hs (by simp) g3) g4
    have hv' := rd_ok N.win N.lt32 N.on.2 g1
    rw [hv, z1, starts_one] at hv'
    have := Option.some.inj hv'
    have z2 : lo ≤ z := z2
    have z3 : z ≤ hi' - y.2 := z3
    have := h2.1
    omega
  unfold putOk at hok
  rw [hg] at hok
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hok
  rcases hok with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · -- the scales between the layers
    exfalso
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hc
    rw [Nat.beq_eq] at h2
    have h3 := List.all_eq_true.1 fars_ok _ (h2 ▸ h1)
    unfold farOk at h3
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h3
    have G : Given W farG t i := fun j hj x hx _ => by
      have hpj : W.Past t (j + 1) := hp.mono hj
      have hx' : x = (23468, ⟨0, 0, 4294967295, 1, 0⟩) ∨ x = (23532, ⟨0, 0, 15, 1, 0⟩) ∨ x = (144544, ⟨0, 0, 159, 1, 0⟩) := by simpa [farG] using hx
      rcases hx' with rfl | rfl | rfl
      · exact (wide plainF_ok plainR_ok plainG_ok (by omega) hpj (plain_given W (j + 1) (by omega) hpj)).1 _ (List.mem_append_right _ (by simp [plainG]))
      · exact num_ok W (slice_plain W (j + 1) (by omega) hpj)
      · by_cases hq : W.pc t (j + 1) = 3590
        · obtain ⟨a1, a2, -⟩ := loop3590 (i := j + 1) (by omega) hpj hq
          have hf := (fit (t := t) (i := j + 1) (by omega) hpj (by rw [hq]; decide)).1
          have hw : W.ρ t (j + 1) 284 < 16 := by rw [hf.base 284 rfl]; exact W.wp_lt t
          change InIv _ (W.ρ t (j + 1) 144544) _
          rw [a2]; exact num_ok W (by omega)
        · rename_i hne
          exact absurd (head_change W (by omega) (v := 144544) (q := 3590) (by decide) (by decide +kernel) hne) hq
    have hF := (wide (F := []) rfl farT_ok farG_ok hi.le hp G).1
    have hK := known (T := farT ++ farG) hi hp h3.1 (fun _ _ => rfl) (fit hi.le hp (le_trans (by decide) h3.1)).1.small hF
    have h4 := List.all_eq_true.1 h3.2 y hy
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
    obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h4.2
    obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
    obtain ⟨z, z1, z2, z3, -⟩ := le_ok (hK.at_ hs (by simp) g3) g4
    have hv' := rd_ok N.win N.lt32 N.on.2 g1
    rw [hv, z1, starts_one] at hv'
    have := Option.some.inj hv'
    have z2 : 192314112 ≤ z := z2
    omega
  · -- the second layer's results
    exfalso
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hc
    rw [Nat.beq_eq] at h2
    have h3 := List.all_eq_true.1 highs_ok _ (h2 ▸ h1)
    unfold highOk at h3
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h3
    have h4 := List.all_eq_true.1 h3.2 y hy
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
    obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h4.2
    split at g2
    swap
    · cases g2
    rename_i tz heq
    obtain ⟨z, z1, z2⟩ := (Option.any_eq_true _ _).1 g2
    rw [ble_dec, decide_eq_true_eq] at z2
    have hv' := rd_ok N.win N.lt32 N.on.2 g1
    rw [hv, ← strip_eval, heq, show (300532992 : Int) = ((300532992 : Nat) : Int) from rfl, disp_eval] at hv'
    simp only [Term.eval, op_add, buf hi.le hp h3.1 N.lt] at hv'
    have := top_ok (W.ρ t i) z1
    have e := Option.some.inj hv'
    exact num_high h64 (this.trans z2) (hj.trans_le h4.1) (by rw [← e]; exact h) ho
  · -- the output
    exfalso
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hc
    rw [Nat.beq_eq] at h2
    obtain ⟨a, w, m, g1, g2, g3, g4, g5⟩ := outs_in hi hp (h2 ▸ h1) hy
    rw [hv] at g1; cases g1
    exact out_apart (o := o) W g4 g5 (hj.trans_eq g2) (by omega) (by rw [← g3]; exact h)
  · -- the table of rows
    rw [Nat.beq_eq] at hc
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := line335
    rw [hc, a1, List.mem_singleton] at hy; subst hy
    have T := W.way t
    have c1 := T.passed1 (i := i) (p := 335) (q := 322) (r := 230) (u := 336) hi.le hc (by decide) a7 (by decide) a3 a4 (by decide)
    have c2 := T.passed1 (i := i) (p := 335) (q := 328) (r := 235) (u := 336) hi.le hc (by decide) (a7.trans (by decide)) (by decide) a5 a6 (by decide)
    simp only [Term.eval, op_gt] at c1 c2
    have hv' := rd_ok N.win N.lt32 N.on.2 (a := .disp 240 64 0) (by rw [show (W.st t i).pc = 335 from hc]; exact a2)
    rw [hv, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at hv'
    have h0 : W.ρ t i 2596 = 0 := by
      obtain ⟨z, e, -, g, -⟩ := hW.1 (2596, ⟨0, 0, 0, 4294967296, 0⟩) (List.mem_append_right _ (by simp [plainG]))
      have e : W.ρ t i 2596 = 0 + z := e
      have g : z ≤ 0 := g
      omega
    have h32 : W.ρ t i 2660 ≤ 4294967295 := by
      obtain ⟨z, e, -, g, -⟩ := hW.1 (2660, ⟨0, 0, 4294967295, 1, 0⟩) (List.mem_append_right _ (by simp [plainG]))
      have e : W.ρ t i 2660 = 0 + z := e
      have g : z ≤ 4294967295 := g
      omega
    simp only [Term.eval, op_add, op_mad, op_wide32, buf hi.le hp (by rw [hc]; decide) N.lt, h0] at hv'
    have e := Option.some.inj hv'
    refine .inr (.inr ⟨hc, num335 (e := W.ρ t i 2660) (n := W.ρ t i 2708) h64 ?_ ?_ hj (by rw [← e]; exact h)⟩)
    · by_contra hx; rw [ite_eq_left (by omega)] at c1; cases c1
    · by_contra hx; rw [ite_eq_left (by omega)] at c2; cases c2
  · -- a line that no thread comes to
    exfalso
    unfold deadW at hc
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hc
    obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 hc.2
    rw [blt_dec, decide_eq_true_eq] at h4
    obtain ⟨c0, h5, h6⟩ := List.mem_flatMap.1 h3
    have hK := K hc.1
    have := hK.cons hs (pos := false) (by simp [hK.past c0 h5]) c h6
    have h7 := this.1.trans this.2
    omega
  · -- the clearing loops
    rw [Bool.and_eq_true] at hc
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hc.1
    rw [Nat.beq_eq] at h2
    rw [← h2] at h1
    refine .inl ⟨hc.2, ?_⟩
    have fin : ∀ {a}, (W.st t i).val (env k d t) y.1 = some a → InLow k a y.2 → o < 192106752 := fun {a} g1 g2 => by
      rw [hv] at g1; cases g1
      have := g2.2.1; omega
    unfold handL at h1
    rcases List.mem_cons.1 h1 with h1 | h1
    · obtain ⟨a, g1, g2⟩ := in608 hi hp h1 hy; exact fin g1 g2
    · rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨a, g1, g2⟩ := rows_in hi hp h1 hy; exact fin g1 g2
      · obtain ⟨⟨p', v', c, o', two⟩, h3, h4⟩ := List.mem_map.1 h1
        obtain ⟨a, g1, g2⟩ := clears_in hi hp (v := v') (c := c) (o := o') (two := two) (h4 ▸ h3) hy; exact fin g1 g2
  · rw [Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc.2 with h1 | h1
    · exact .inl ⟨hc.1, (tab h1).2⟩
    · exact absurd (tab h1).1 (by omega)
  · obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 hc
    rw [Bool.and_eq_true, Nat.beq_eq] at h2
    exact .inr (.inl ⟨x, h1, h2.1, tab h2.2⟩)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.put_by
