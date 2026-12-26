import Kernels.MegaMoe.TailL
import Kernels.MegaMoe.RestM
import Kernels.MegaMoe.Numbers

/-! # The output's numbers -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The registers that a store of the last part stores. -/
theorem store_ops : ((List.range 8).all fun n => (List.range 4).all fun q => match line (outLs.getD n 0) with
  | (none, .st .weak (.sp .global) 4 _ xs) => Nat.beq xs.length 4 && (match xs[q]? with | some x => (match rd (bankAt (outLs.getD n 0)) x with | some t => sameT (strip t) (.var (ans (wordL n q) 0)) | none => false) | none => false)
  | _ => false) = true := by decide +kernel

namespace World
/-- **What the last part stores**: element `q` of store `n` is a register, and it lies in order. -/
theorem out_elem (TN : Totals W N) {t : Thread k} {i n q : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : outLs[n]? = some (W.pc t i)) (hq : q < 4) {fp : List Loc} {y : Nat} {e : W.E} {z0 : Ev Loc} (he : W.H.ev e = .own t (t, i) 0 z0) (h : ownAt W.runs t i 0 q = some (.acc ⟨fp, .write .weak y⟩)) :
    y = W.ρ t i (ans (wordL n q) 0) % 2 ^ 32 ∧ ∀ (b : Nat) {x : Nat}, fp[b]? = some (.heap 1 x) → x < Arr.size k .output → x = 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + 4 * q + b := by
  have hr := List.getElem?_eq_getElem hi
  have Nx := W.nx hr
  have hn8 : n < 8 := (List.getElem?_eq_some_iff.1 hn).1
  have hc := List.mem_of_getElem? hn
  have hrg := (by decide : ∀ p ∈ outLs, 5454 < p ∧ p < 5872) _ hc
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := valid_ev TN he
  have hop := List.all_eq_true.1 (List.all_eq_true.1 store_ops n (List.mem_range.2 hn8)) q (List.mem_range.2 hq)
  rw [show outLs.getD n 0 = W.pc t i by rw [List.getD_eq_getElem?_getD, hn]; rfl] at hop
  split at hop
  swap; · cases hop
  rename_i a xs heq
  rw [Bool.and_eq_true, Nat.beq_eq] at hop
  obtain ⟨hlen, hop⟩ := hop
  split at hop
  swap; · cases hop
  rename_i xq hxq
  split at hop
  swap; · cases hop
  rename_i tm htm
  have hval := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := xq) htm
  rw [← strip_eval, sameT_eq hop] at hval
  have hadr := out_val hi hp hn (x := (a, 16)) (by have := List.all_eq_true.1 out_lines _ hc; simp only [heq] at this ⊢; simp [gtaps, hlen])
  obtain ⟨told, pick, hst⟩ := Nx.step_of (show line (W.st t i).pc = _ from heq) hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨v', e1, ls, e2, zs, e3, e4, -⟩ := hst
  rw [hadr] at e1; cases e1
  obtain ⟨hzl, hzg⟩ := Front.mapM_getElem? e3
  have hz := hzg q
  rw [hxq, Option.bind_some, hval] at hz
  unfold Env.elems at e2
  obtain ⟨_, -, e2⟩ := bind_iff.1 e2
  obtain ⟨-, hlg⟩ := Front.mapM_getElem? e2
  have hl := hlg q
  rw [List.getElem?_range (by omega), Option.bind_some] at hl
  simp only [ownAt, hr, Option.bind_some, ← e4, List.getElem?_cons_zero, List.getElem?_map] at h
  obtain ⟨⟨f, z⟩, p1, p2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨p3, p4⟩ := List.getElem?_zip_eq_some.1 p1
  simp only [Ev.acc.injEq, Access.mk.injEq] at p2
  obtain ⟨rfl, p2⟩ := p2
  have p2 : z % 2 ^ (8 * 4) = y := by simpa using p2
  rw [p4] at hz; cases hz
  rw [p3] at hl
  refine ⟨p2.symm, fun b x hb hx => ?_⟩
  obtain ⟨hfl, hfg⟩ := Front.mapM_getElem? hl
  have hb4 : b < 4 := by have : b < f.length := (List.getElem?_eq_some_iff.1 hb).1; rw [List.length_range] at hfl; have hfl : f.length = 4 := hfl; omega
  have hf := hfg b
  rw [List.getElem?_range hb4, Option.bind_some, hb, W.set.global] at hf
  have := KLaunch.allocLoc_inj hf (W.set.arr_loc .output hx)
  omega

/-- **Two stores at one place of the output are one**, in one lane's record. -/
theorem out_same {t t' : Thread k} {i i' n q n' q' b b' : Nat} (h1 : i < (W.runs t).length) (h2 : W.Past t i) (h3 : outLs[n]? = some (W.pc t i)) (h1' : i' < (W.runs t').length) (h2' : W.Past t' i') (h3' : outLs[n']? = some (W.pc t' i')) (hq : q < 4) (hq' : q' < 4) (hb : b < 4) (hb' : b' < 4)
    (h : 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + 4 * q + b = 4096 * W.ρ t' i' 160416 + 16 * ln t' + 512 * n' + 4 * q' + b') : t = t' ∧ i = i' ∧ n = n' ∧ q = q' := by
  obtain ⟨e1, e2, rfl, rfl⟩ := out_nums h (ln_lt t) (List.getElem?_eq_some_iff.1 h3).1 hq hb (ln_lt t') (List.getElem?_eq_some_iff.1 h3').1 hq' hb'
  have hpc : W.pc t i = W.pc t' i' := Option.some.inj (h3.symm.trans h3')
  have hr := (by decide : ∀ p ∈ outLs, 5454 < p ∧ p < 5872) _ (List.mem_of_getElem? h3)
  obtain ⟨g1, g2⟩ := row_is h1 h2 hr
  obtain ⟨g1', g2'⟩ := row_is h1' h2' (by omega)
  have c1 := W.set.cta t; have c2 := W.set.cta t'; have c3 := W.wp_lt t; have c4 := W.wp_lt t'
  obtain rfl : t = t' := thr_ext (by omega) (by omega) e2
  obtain rfl : i = i' := (W.way t).once_eq (List.all_eq_true.1 out_once _ (List.mem_of_getElem? h3)) h1 h1' (List.mem_singleton_self _) (List.mem_singleton.2 hpc.symm) (by omega)
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem low_bits (r : Nat) {p : Nat} (hp : p < 4) : bits (r % 2 ^ 32) (8 * p) 8 = bits r (8 * p) 8 := by
  simp only [bits]
  obtain rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  all_goals (norm_num; try omega)

/-- **The output's numbers.** -/
theorem out_numbers (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) (R : Rooms W) {x h : Nat} (hxr : x < rows k) (hh : h < 2048) : if C.expert x < 16 then
      ∀ a < 2 ^ 16, (∀ b < 2, W.Wrote (MegaMoe.buf (300532992 + 4096 * x + 2 * h + b)) (bits a (8 * b) 8)) → ∃ y, (∃ b c, Widen a b ∧ Plus 0 b c ∧ Narrow c y) ∧ ∀ b < 2, W.Wrote (.heap 1 (4096 * x + 2 * h + b)) (bits y (8 * b) 8)
    else ∀ b < 2, W.Wrote (.heap 1 (4096 * x + 2 * h + b)) 0 := by
  have TN := told_all_right W
  have sz : Arr.size k .output = 2 * 2048 * rows k := rfl
  have full := (W.remains hx hc R).full
  obtain ⟨w0, w1, w2, w3⟩ := full (4096 * x + 2 * h) (by rw [sz]; omega)
  obtain ⟨t, i, n, q, fp, y, hi, hp, hn, -, -, -, hq, b0, hb0, hX⟩ := out_use TN (by rw [sz]; omega) w3 w2
  have hc := List.mem_of_getElem? hn
  have hn8 : n < 8 := (List.getElem?_eq_some_iff.1 hn).1
  have hln := ln_lt t
  obtain ⟨g, hg, rfl⟩ : ∃ g < 2, b0 = 2 * g := ⟨b0 / 2, by omega, by omega⟩
  obtain rfl : W.ρ t i 160416 = x := by omega
  obtain rfl : h = 256 * n + 8 * ln t + 2 * q + g := by omega
  -- each of the half's two bytes is the register's
  have key : ∀ b < 2, W.Wrote (.heap 1 (4096 * W.ρ t i 160416 + 2 * (256 * n + 8 * ln t + 2 * q + g) + b)) (bits (bits (W.ρ t i (ans (wordL n q) 0)) (16 * g) 16) (8 * b) 8) := fun b hb => by
    have hX' : 4096 * W.ρ t i 160416 + 2 * (256 * n + 8 * ln t + 2 * q + g) + b < Arr.size k .output := by rw [sz]; omega
    refine ⟨full _ hX', fun w j k1 k2 k3 => ?_⟩
    obtain ⟨t', i', n', q', fp', y', a1, a2, a3, a4, -, a6, a7, b', a8, a9⟩ := out_use TN hX' (List.mem_of_getElem? k3) k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := out_same (b := 2 * g + b) hi hp hn a1 a2 a3 hq a7 (by omega) a8 (by omega)
    obtain ⟨e1, e2⟩ := out_elem TN hi hp hn hq a4 a6
    have e3 := e2 j (by simpa only [Exec.fp, a4, Ev.fp] using k3) hX'
    refine ⟨y', by simp [Exec.wv, Exec.acc?, a4, Op.mapR], ?_⟩
    rw [e1, show j = 2 * g + b by omega, low_bits _ (by omega), byte_of hb]
  rcases way_to hi hp hc with ⟨i0, h0, V⟩ | ⟨i0, h0, V⟩
  · rw [ite_eq_left (row_has hi hp h0 hc V)]
    intro a ha hW
    obtain ⟨b, c, c1, c2, c3⟩ := half_row hi hp h0 V hn hq hg
    rw [load_half hx TN hi hp h0 hc V hn8 hq hg ha hW] at c1
    exact ⟨_, ⟨b, c, c1, c2, c3⟩, key⟩
  · rw [ite_eq_right (row_hasnt hi hp h0 hc V)]
    intro b hb
    have := key b hb
    rwa [half_none hi hp h0 V hn hq hg, show bits 0 (8 * b) 8 = 0 by simp [bits]] at this
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.out_numbers
