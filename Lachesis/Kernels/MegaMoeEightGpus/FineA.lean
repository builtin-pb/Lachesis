import Kernels.MegaMoeEightGpus.Clear
import Kernels.MegaMoeEightGpus.GValid
import Kernels.MegaMoeEightGpus.Out
import Kernels.MegaMoeEightGpus.Gives

/-!
# The addresses that the ranges do not decide

The loads of parameters, whose place is what a rank's number says; the word of a row that a lane pulls (623); the loops that count their own words; and the stores of the output. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## The rank that a lane takes, below 32 whatever the ranks' mask is -/

theorem line614' : line 614 = (none, .alu .fns 462 [.reg 458, .imm 0, .reg 461]) ∧ rd (bankAt 614) (.reg 458) = some (.var 4980) ∧ rd (bankAt 614) (.reg 461) = some (.binary (.add 32) (.binary (.sub 32) (.var 107170) (.binary (.mulLo 32) (.var 4948) (.var 4900))) (.lit 1)) ∧ headOf 615 ≤ 614 ∧ headOf 642 ≤ 614 := by decide +kernel

/-- The `n`th bit set, if so many are, is one of the 32. -/
theorem nth_bit {a x n : Nat} (hx : x < AluOp.apply (.popc 32) [a]) (h : AluOp.gives .fns [a, 0, x + 1] n = true) : n < 32 := by
  have hx : x < ((List.range 32).filter a.testBit).length := hx
  have h32 : x < 32 := lt_of_lt_of_le hx ((List.length_filter_le _ _).trans (by simp))
  have e1 : AluOp.gives .fns [a, 0, x + 1] n = (match (if 32 ≤ 0 % 2 ^ 32 then some fun _ => false else if (x + 1) % 2 ^ 32 = 2 ^ 31 then some (fun n => decide (n < 2 ^ 32)) else none : Option (Nat → Bool)) with | some ok => ok n | none => n == AluOp.apply .fns [a, 0, x + 1]) := rfl
  rw [e1, ite_eq_right (by decide), ite_eq_right (by omega)] at h
  have h : n = _ := beq_iff_eq.1 h
  have ht : toInt 32 (x + 1) = ((x + 1 : Nat) : Int) := toInt_small (by decide) (by omega)
  have hl : ((List.range 32).filter fun i => a.testBit i && if toInt 32 (x + 1) = 0 then i == 0 % 2 ^ 32 else if 0 < toInt 32 (x + 1) then decide (0 % 2 ^ 32 ≤ i) else decide (i ≤ 0 % 2 ^ 32)) = (List.range 32).filter a.testBit := by
    refine List.filter_congr fun i _ => ?_
    rw [ht, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
  have e2 : AluOp.apply .fns [a, 0, x + 1] = ((List.range 32).filter a.testBit).getD x (2 ^ 32 - 1) := by
    change (if toInt 32 (x + 1) < 0 then _ else _ : List Nat).getD _ _ = _
    rw [hl, ite_eq_right (by rw [ht]; omega), ht]; rfl
  rw [h, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
  exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hx)).1

namespace World
theorem rank_few {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 642) : rankT.eval (W.ρ t i) < 32 := by
  have T := W.way t
  obtain ⟨l1, l2, l3, h1, h2⟩ := line614'
  obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := 614) hi.le hpc (by decide) h2 (by decide)
  have m2 : W.pc t (i - (642 - 614)) = 614 := m2
  obtain ⟨n, vs, e1, e2, e3⟩ := alu_gives m3 (hp.mono (Nat.sub_le ..)) ((congrArg line m2).trans l1)
  have same : ∀ v, v < ans 614 0 ∨ 100000 ≤ v → W.ρ t i v = W.ρ t (i - (642 - 614)) v := fun v hv => T.still' (q := 614) (t := .var v) hi.le hpc (by decide) h2 (by decide) (by
    simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans at *; omega)
  have hn : W.ρ t i 5012 = n := by
    have g1 : W.ρ t i 5012 = W.ρ t (i - (642 - 614) + 1) 5012 := by
      have := T.still' (q := 615) (t := .var 5012) hi.le hpc (by decide) (by decide +kernel) (by decide) (by decide)
      rwa [show i - (642 - 615) = i - (642 - 614) + 1 by omega] at this
    have g2 := T.gave (i := i - (642 - 614)) m3 (k := 0) (r := 462) (by rw [show (W.st t (i - (642 - 614))).pc = 614 from m2, l1]; rfl) (by decide)
    rw [show (W.st t (i - (642 - 614))).pc = 614 from m2, e1] at g2
    exact g1.trans g2
  have N := W.nx (List.getElem?_eq_getElem m3)
  have v1 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t (i - (642 - 614))).pc = 614 from m2]; exact l2)
  have v2 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t (i - (642 - 614))).pc = 614 from m2]; exact l3)
  have hvs : vs = [W.ρ t i 4980, 0, AluOp.apply (.add 32) [AluOp.apply (.sub 32) [W.ρ t i 107170, AluOp.apply (.mulLo 32) [W.ρ t i 4948, W.ρ t i 4900]], 1]] := by
    rw [same 4980 (by decide), same 107170 (by decide), same 4948 (by decide), same 4900 (by decide)]
    simp only [List.mapM_cons, List.mapM_nil, v1, v2, Term.eval, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at e2
    exact (Option.some.inj e2).symm
  rw [hvs] at e3
  simp only [rankT, Term.eval, op_sel, op_lt, hn]
  generalize AluOp.apply (.sub 32) [W.ρ t i 107170, AluOp.apply (.mulLo 32) [W.ρ t i 4948, W.ρ t i 4900]] = x at *
  by_cases h : x % 2 ^ 32 < AluOp.apply (.popc 32) [W.ρ t i 4980] % 2 ^ 32
  · rw [ite_eq_left h, ite_eq_right (by decide)]
    have h32 : AluOp.apply (.popc 32) [W.ρ t i 4980] ≤ 32 := (List.length_filter_le _ _).trans (by simp)
    rw [op_add, show (x + 1) % 2 ^ 32 = x % 2 ^ 32 + 1 by omega] at e3
    exact nth_bit (by omega) e3
  · rw [ite_eq_right h, ite_eq_left rfl]; decide
end World

/-! ## The loads of parameters -/

/-- The loads of what to add to an address for a rank: 8 bytes each, from the second of the third parameter's 73 on. -/
def peerLs : List Nat := [352, 389, 426, 476, 642, 1068, 5339, 5357, 5375, 5392, 5520, 5538, 5556, 5574, 5706, 5724, 5742, 5760, 5795]
def peerPlaceT (q : Term) : Term := .disp (.binary (.add 64) (.lit 1048576) (.binary (.mulWide 32 false) q (.lit 8))) 64 8
/-- The number of the thread among those that write the count, eight in all. -/
def writerT : Term := .binary (.add 32) (.binary (.shl 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 5)) (.var 2)
/-- That it is not one of the eight: what the text asks before it lets others go on. -/
def othersOutT : Term := .unary (.not 1) (.binary (.and 1) (.binary (.setp .eq 32 false) (.var 3) (.lit 0)) (.binary (.setp .lt 32 false) writerT (.lit 8)))
def peerOk (p : Nat) : Bool := match line p with
  | (none, .ld .weak (.sp .param) 8 [_] a) => Nat.ble 118 p && Nat.blt p 6503 && (rd (bankAt p) a).any fun t => Nat.beq p 642 && sameT (strip t) (peerPlaceT rankT) || (sameT (strip t) (peerPlaceT writerT) && (condsW p).any fun c => sameT (strip c) othersOutT) || (rngAt [] p [] t).any fun r => r.le ⟨0, 1048584, 1049152, 8, 0⟩
  | _ => false
theorem peers_ok : (peerLs.all peerOk) = true := by decide +kernel
theorem params_all : ((List.range len).all fun p => match (line p).2 with | .ld _ (.sp .param) .. => ([117, 286, 323, 444, 860, 1109, 3118, 5207, 5790, 5800, 5830] ++ peerLs).any (Nat.beq p) | _ => true) = true := by decide +kernel

theorem peer_eval {ρ : Valuation} {t : Term} (h : t.eval ρ < 32) : (peerPlaceT t).eval ρ = 1048584 + 8 * t.eval ρ := by
  simp only [peerPlaceT, Term.eval, op_add]
  generalize t.eval ρ = q at *
  revert q; decide

theorem writer_lt {ρ : Valuation} (h : othersOutT.eval ρ = 0) : writerT.eval ρ ≤ 7 := by
  have hw : writerT.eval ρ < 2 ^ 32 := by simp only [writerT, Term.eval, op_add]; exact Nat.mod_lt _ (by decide)
  simp only [othersOutT, Term.eval, op_not, op_lt, op_eq, op_and] at h
  generalize writerT.eval ρ = x at *
  by_contra hx
  rw [ite_eq_right (show ¬x % 2 ^ 32 < 8 % 2 ^ 32 by omega), Nat.and_zero] at h
  cases h

namespace World
/-- **Where a rank's number of the third parameter is**, as a line loads it. -/
theorem peer_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ peerLs) :
    ∃ x a q, line (W.pc t i) = (none, .ld .weak (.sp .param) 8 [x] a) ∧ q < 72 ∧ (W.st t i).val (env k t) a = some (2 ^ 18 * (3 + 1) + 8 * (q + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 peers_ok _ hc
  unfold peerOk at h
  split at h
  swap
  · cases h
  rename_i x a hl
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Option.any_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, tm, h2, h3⟩ := h
  have e := rd_ok N.win N.lt32 N.on.2 h2
  refine ⟨x, a, ?_⟩
  have K := known (T := []) hi hp h1 (fun _ _ => rfl) (fit hi.le hp (by omega)).1.small (by simp)
  rcases h3 with (⟨h3, h4⟩ | h3) | ⟨r, h4, h5⟩
  · have := rank_few hi hp h3
    refine ⟨rankT.eval (W.ρ t i), hl, by omega, ?_⟩
    rw [e, ← strip_eval, sameT_eq h4, peer_eval this]; congr 1; omega
  · obtain ⟨h3, h4⟩ := h3
    obtain ⟨c, h5, h6⟩ := List.any_eq_true.1 h4
    have h4 := writer_lt (by rw [← sameT_eq h6, strip_eval]; exact K.past c h5)
    exact ⟨writerT.eval (W.ρ t i), hl, by omega, by rw [e, ← strip_eval, sameT_eq h3, peer_eval (by omega)]; congr 1; omega⟩
  · obtain ⟨s, y, e0, e1, e2, e3, e4⟩ := le_ok (K.at_ (starts_ok W t) (by simp) h4) h5
    have e1 : tm.eval (W.ρ t i) ≡ s + y [MOD wrap 0] := e1
    rw [show wrap 0 = 0 from wrap_off (by decide) (by decide), Nat.modEq_zero_iff] at e1
    have e0 : s = 0 := e0
    have e2 : 1048584 ≤ y := e2
    have e3 : y ≤ 1049152 := e3
    have e4 : y % 8 = 0 % 8 := e4
    exact ⟨(y - 1048584) / 8, hl, by omega, by rw [e, e1]; congr 1; omega⟩

/-- **A load of a parameter has its step.** -/
theorem param_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {g : Guard Nat} {sm : Strength Rd} {w : Nat} {ds : List Nat} {a : Src Nat} (hl : line (W.pc t i) = (g, .ld sm (.sp .param) w ds a)) :
    Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have key : ∀ {j o w x : Nat} {a : Src Nat} {v : Var}, line (W.st t i).pc = (none, .ld .weak (.sp .param) w [x] a) → (W.st t i).val (env k t) a = some (2 ^ 18 * (j + 1) + o) → 0 < w → o % w = 0 → pars[j]? = some v → o + w ≤ v.size → v.align % w = 0 →
      Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := fun {j o w x a v} hl' e1 h0 how hv hvs hva => by
    obtain ⟨-, hvn, -⟩ := par_get hv
    have hb : (env k t).elems (.sp .param) w 1 (2 ^ 18 * (j + 1) + o) = some [(List.range w).map fun q => k.own (.byte v.name none (o + q))] := by
      have := W.set.par t v hv (o := o) (al := w * 1) (by omega) (by rw [Nat.mul_one]; exact how) (by rw [Nat.mul_one]; exact hva)
      simp only [Env.elems, this, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, List.range_one, List.mapM_cons, List.mapM_nil]
      rw [mapM_all (g := fun q => k.own (.byte v.name none (o + q))) fun q hq => ?_]
      · rfl
      · rw [List.mem_range] at hq
        have := W.set.par t v hv (o := o + q) (al := 1) (by omega) (Nat.mod_one _) (Nat.mod_one _)
        rw [show 2 ^ 18 * (j + 1) + o + 0 * w + q = 2 ^ 18 * (j + 1) + (o + q) by omega, this, hvn]
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .param) w [x] a).step (env k t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
      simp only [Instr.step, loadStep, e1, Option.bind_eq_bind, Option.bind_some, List.length_singleton, hb, Option.pure_def]
      exact ⟨_, rfl⟩
    exact N.takes (N.valid_of hl' hq)
  have fixed : ∀ {p j o w x}, ParLd p j o w x → W.pc t i = p → Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := fun {p j o w x} P hpc => by
    obtain ⟨⟨a, hl, ha⟩, h24, h0, how, v, hv, hvs, hva⟩ := P
    exact key ((congrArg line hpc).trans hl) (val hi hp hpc h24 _ _ ha (fun _ => rfl)) h0 how hv hvs hva
  have h2 := List.all_eq_true.1 params_all _ (List.mem_range.2 N.lt)
  rw [show line (W.st t i).pc = _ from hl] at h2
  obtain ⟨p, h3, h4⟩ := List.any_eq_true.1 h2
  obtain rfl : p = W.pc t i := Nat.beq_eq.symm ▸ h4 |>.symm
  rcases List.mem_append.1 h3 with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h
    · exact fixed p117 h
    · exact fixed p286 h
    · exact fixed p323 h
    · exact fixed p444 h
    · exact fixed p860 h
    · exact fixed p1109 h
    · exact fixed p3118 h
    · exact fixed p5207 h
    · exact fixed p5790 h
    · exact fixed p5800 h
    · exact fixed p5830 h
  · obtain ⟨x, a, q, h5, h6, h7⟩ := peer_at hi hp h
    exact key (j := 3) (v := _) h5 h7 (by decide) (by omega) rfl (by change _ ≤ (592 : Nat); omega) rfl
end World

/-- The word of a row that a lane pulls: the expert's, the rank's and the row's. -/
def pullT : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.binary (.shl 32) (.var 106400) (.lit 3)) rankT) (.lit 17280) rowT) (.lit 4))) (.lit 21140224)) 64 0
theorem pull_text : ((gtaps (line 623).2).all fun x => Nat.beq x.2 4 && (rd (bankAt 623) x.1).any fun t => sameT (strip t) pullT) = true ∧ ((rngAt (knownAt facts (ranges ++ owed) 623) 623 [] (.var 106400)).any fun r => r.le ⟨0, 0, 47, 1, 0⟩) = true := by decide +kernel

/-- **The word that a lane waits for is one of the buffer's rows' words.** -/
theorem World.pull_in {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : W.Owed t i) (hpc : W.pc t i = 623) (hr : rankT.eval (W.ρ t i) ≤ 7) (hw : rowT.eval (W.ρ t i) ≤ 17279) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) :
    x.2 = 4 ∧ W.ρ t i 106400 < 48 ∧ (W.st t i).val (env k t) x.1 = some (C.buffer k.r k.r + At.slot (W.ρ t i 106400) (rankT.eval (W.ρ t i)) (rowT.eval (W.ρ t i))) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 pull_text.1 x (hpc ▸ hx)
  rw [Bool.and_eq_true, Nat.beq_eq, Option.any_eq_true] at h
  obtain ⟨hn, tm, h1, h2⟩ := h
  obtain ⟨r, h4, h5⟩ := (Option.any_eq_true _ _).1 pull_text.2
  obtain ⟨s, y, e0, e1, -, e3, -⟩ := le_ok (((known_at hi hp hg (by omega)).at_ (starts_ok W t) (by simp) (hpc ▸ h4) : InIv _ (Term.eval _ (.var 106400)) _)) h5
  have e1 : W.ρ t i 106400 ≡ s + y [MOD wrap 0] := e1
  rw [show wrap 0 = 0 from wrap_off (by decide) (by decide), Nat.modEq_zero_iff] at e1
  have e0 : s = 0 := e0
  have e3 : y ≤ 47 := e3
  obtain ⟨-, h64, -⟩ := buf_room W W.set.gpu
  have hsz : At.size = 3699186432 := rfl
  have hB := W.buf_at hi.le hp (by omega) (by rw [hpc]; decide)
  refine ⟨hn, by omega, ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 (hpc ▸ h1), ← strip_eval, sameT_eq h2]
  have he : W.ρ t i 106400 ≤ 47 := by omega
  have key : ∀ {B e q w : Nat}, B + At.size ≤ 2 ^ 64 → e ≤ 47 → q ≤ 7 → w ≤ 17279 → (((B + ((e * 2 ^ 3 % 2 ^ 32 + q) % 2 ^ 32 * 17280 + w) % 2 ^ 32 % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 + 0) % 2 ^ 64 = B + (21140224 + 4 * (138240 * e + 17280 * q + w)) := fun {B e q w} h1 h2 h3 h4 => by
    rw [show ((e * 2 ^ 3 % 2 ^ 32 + q) % 2 ^ 32 * 17280 + w) % 2 ^ 32 % 2 ^ 32 = 138240 * e + 17280 * q + w by omega, show (4 % 2 ^ 32 : Nat) = 4 from rfl]
    have : 138240 * e + 17280 * q + w < 6635520 := by omega
    generalize 138240 * e + 17280 * q + w = z at *
    omega
  rw [At.slot, ← key h64 he hr hw, show pullT = .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.binary (.shl 32) (.var 106400) (.lit 3)) rankT) (.lit 17280) rowT) (.lit 4))) (.lit 21140224)) 64 ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, hB, op_add, op_mad, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide)]
end Lachesis.MegaMoeEightGpus
