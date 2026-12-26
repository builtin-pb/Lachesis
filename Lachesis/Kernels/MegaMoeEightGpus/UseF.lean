import Kernels.MegaMoeEightGpus.UseE
import Kernels.MegaMoeEightGpus.Rooms
import Kernels.MegaMoeEightGpus.Clear

/-! # What a kernel's reads and writes of global memory are, place by place

The fields `abroad`, `rest`, `matrices` of `Rooms`, that nobody reads the output and only fourteen stores reach it, and who uses the words at a buffer's head. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- What the rank's own buffer holds beside what ranks share. -/
def Rest_ (o : Nat) : Prop := MegaMoeEightGpus.Shared o ∨ o < 20 ∨ 28 ≤ o ∧ o < 60 ∨ 768 ≤ o ∧ o < 3840 ∨ 37632 ≤ o ∧ o < 40192 ∨ 4231936 ≤ o ∧ o < 4234496 ∨ 8426240 ≤ o ∧ o < 8431360 ∨ 16814848 ≤ o ∧ o < 16817408 ∨ 21009152 ≤ o ∧ o < 21013472 ∨ 155357952 ≤ o ∧ o < 165449472 ∨ 325393152 ≤ o
/-- A table's line asks for nothing else. -/
def spotOk (x : Nat × Nat × Nat × Nat) : Bool := Nat.beq x.1 5857 || okAt x.2.1 x.2.2.1 x.2.2.2 || Nat.beq x.2.1 1 && (Nat.ble 325393152 x.2.2.1 || Nat.ble x.2.2.2 40192 && Nat.ble 37632 x.2.2.1)
theorem all_where : (allL.all fun x => Nat.beq x.1 1041 || spotOk x) = true := by decide +kernel
theorem fetch_only : (allL.all fun x => !Nat.beq x.1 5857 || Nat.beq x.2.1 1) = true := by decide +kernel

theorem okAt_ok {b lo hi q o : Nat} (h : okAt b lo hi = true) (hb : b = 1 → q = k.r) (h1 : lo ≤ o) (h2 : o < hi) : (q = k.r ∨ MegaMoeEightGpus.Shared o) ∧ (MegaMoeEightGpus.Shared o ∨ q = k.r ∧ Rest_ o) := by
  unfold okAt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, beq_dec, decide_eq_true_eq] at h
  rcases h with h | ⟨h, h'⟩
  · have : MegaMoeEightGpus.Shared o := by unfold MegaMoeEightGpus.Shared; omega
    exact ⟨.inr this, .inl this⟩
  · exact ⟨.inl (hb h), .inr ⟨hb h, by unfold Rest_; omega⟩⟩

/-! Offsets, as plain numbers. -/
theorem num_count {l j : Nat} (h : l < 384) (hj : j < 8) : 17152 + 8 * l + j < At.size ∧ MegaMoeEightGpus.Shared (17152 + 8 * l + j) := by unfold MegaMoeEightGpus.Shared At.size; omega
theorem num_fetch {z n j : Nat} (h : 128 ≤ z) (h' : z + n ≤ 192) (hj : j < n) : z + j < At.size ∧ MegaMoeEightGpus.Shared (z + j) := by unfold MegaMoeEightGpus.Shared At.size; omega
theorem num_mid {lo hi o : Nat} (h : 325393152 ≤ lo ∨ hi ≤ 40192 ∧ 37632 ≤ lo) (h1 : lo ≤ o) (h2 : o < hi) : Rest_ o := by unfold Rest_; omega
theorem num_row {o : Nat} (h1 : 165449472 ≤ o) (h2 : o < 180129536) : o < At.size ∧ MegaMoeEightGpus.Shared o := by unfold MegaMoeEightGpus.Shared At.size At.token At.sharedInner; omega
theorem num_result {o : Nat} (h1 : 1965103872 ≤ o) (h2 : o < At.size) : MegaMoeEightGpus.Shared o := by unfold MegaMoeEightGpus.Shared; omega
theorem num_tile {o : Nat} (h : At.token ≤ o ∧ o < At.sharedInner ∨ 325393152 ≤ o ∧ o < 1965103872) : o < At.size ∧ (MegaMoeEightGpus.Shared o ∨ Rest_ o) := by
  rcases h with h | h
  · exact ⟨by unfold At.sharedInner at h; unfold At.size; omega, .inl (by unfold MegaMoeEightGpus.Shared; omega)⟩
  · exact ⟨by unfold At.size; omega, .inr (by unfold Rest_; omega)⟩
theorem num_copy {o : Nat} (h : 391748352 ≤ o ∧ o < 1272552192 ∨ 325393152 ≤ o ∧ o < 378477312 ∨ 1493244672 ≤ o ∧ o < 1870732032) : o < At.size ∧ Rest_ o := by unfold Rest_ At.size; omega

/-- Line 1041's address: of one of the 384 counts that ranks have written. -/
theorem t1041 : (gtaps (line 1041).2).all (fun x => Nat.beq x.2 8 && (rd (bankAt 1041) x.1).any fun t => sameT t (.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.shl 64) (.unary (.cvt 64 32 false) (.binary (.and 32) clearListT (.lit 511))) (.lit 3))) 64 17152)) = true ∧ domOk 981 [(982, 1042)] = true := by decide +kernel
theorem count_num {B l : Nat} (hB : B + 3699186432 ≤ 2 ^ 64) (h : l < 384) : ((B + l % 2 ^ 9 % 2 ^ 32 % 2 ^ 32 % 2 ^ 64 * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 + 17152) % 2 ^ 64 = B + (17152 + 8 * l) := by omega
theorem count_term {ρ : Valuation} {B : Nat} {t : Term} (hb : ρ 1036 = B) (hB : B + 3699186432 ≤ 2 ^ 64) (h : t.eval ρ < 384) :
    (Term.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.shl 64) (.unary (.cvt 64 32 false) (.binary (.and 32) t (.lit 511))) (.lit 3))) 64 17152).eval ρ = B + (17152 + 8 * t.eval ρ) := by
  rw [show (17152 : Int) = ((17152 : Nat) : Int) from rfl]
  simp only [Term.eval, ofInt_add]
  generalize t.eval ρ = l at *
  rw [hb]
  simp only [op_add, op_mov, op_and, op_cvt, op_shl _ _ _ (show 3 ≤ 64 by decide) (show 3 < 2 ^ 32 by decide)]
  rw [show l &&& 511 = l % 2 ^ 9 from Nat.and_two_pow_sub_one_eq_mod l 9]
  exact count_num hB h
theorem list_same {ρ ρ' : Valuation} (h1 : ρ 3 = ρ' 3) (h2 : ρ 284 = ρ' 284) : clearListT.eval ρ = clearListT.eval ρ' := by simp only [clearListT, Term.eval, h1, h2]
theorem list_low {ρ : Valuation} (h : (Term.binary (.setp .gt 32 false) clearListT (.lit 383)).eval ρ = 0) : clearListT.eval ρ < 384 := by
  have h7 : clearListT.eval ρ < 2 ^ 32 := by simp only [clearListT, Term.eval, op_add]; exact Nat.mod_lt _ (by decide)
  simp only [Term.eval, op_gt] at h
  generalize clearListT.eval ρ = l at *
  have := ite01 h
  omega

namespace World
theorem count_at1041 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1041) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) : y.2 = 8 ∧ ∃ l < 384, v = C.buffer k.r k.r + (17152 + 8 * l) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨h1, h2⟩ := t1041
  have h3 := List.all_eq_true.1 h1 y (hpc ▸ hy)
  rw [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h3
  obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h3.2
  have h6 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1041 from hpc]; exact h4)
  rw [hv, sameT_eq h5] at h6
  obtain ⟨j, j1, j2, -⟩ := (W.way t).since_dom h2 hi.le (show within _ (W.pc t i) = true by rw [hpc]; decide) (show W.pc t i < tlen by rw [hpc]; decide)
  have j2 : W.pc t j = 981 := j2
  have who : ∀ {m}, m ≤ (W.runs t).length → W.ρ t m 3 = t.1.val := fun hm => by
    obtain ⟨-, -, h2⟩ := (W.way t).inv hm
    rw [h2 _ (by decide)]; change ((env k t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl
  have a1 : W.ρ t j 3 = W.ρ t i 3 := by rw [who (by omega), who hi.le]
  have a2 : W.ρ t j 284 = W.ρ t i 284 := by rw [(fit (i := j) (by omega) (hp.mono j1.le) (by omega)).1.base 284 rfl, (fit hi.le hp (by omega)).1.base 284 rfl]
  have c1 := passed_br (q := 974) (r := 722) (z := 1042) (c := .binary (.setp .gt 32 false) clearListT (.lit 383)) (i := j) (by omega) j2 (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  have e2 := list_low c1
  rw [list_same a1 a2] at e2
  exact ⟨h3.1, _, e2, (Option.some.inj h6).trans (count_term (buf_at hi.le hp (by omega) (by unfold tlen; omega)) (buf_room W W.set.gpu).2.1 e2)⟩

/-- **Every use of a buffer, by its offset.** -/
theorem spot (K : Fetches W) (F : Tails W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} {q o : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hq : q < 8) (hl : W.H.In e (bufOf q o)) : o < At.size ∧ (q = k.r ∨ MegaMoeEightGpus.Shared o) ∧ (MegaMoeEightGpus.Shared o ∨ q = k.r ∧ Rest_ o) := by
  rcases touches F T hM hmo hl with ⟨t, i, j, a, L, -, ho, x, hx, h1, h2, h3, h4⟩ | ⟨_, _, _, _, _, hm, _⟩ | ⟨t, i, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, rfl, h⟩
  · refine ⟨ho, ?_⟩
    obtain ⟨y, hy, v, j', hv, hj, ha⟩ := L.at_
    by_cases h5 : W.pc t i = 1041
    · obtain ⟨h6, l, hl', h7⟩ := count_at1041 L.lt L.past h5 hy hv
      obtain ⟨rfl, rfl⟩ := ha.same W.set W.set.gpu (by rw [h7, Nat.add_assoc]) (num_count hl' (h6 ▸ hj)).1
      exact ⟨.inl rfl, .inl (num_count hl' (h6 ▸ hj)).2⟩
    by_cases h6 : W.pc t i = 5857
    · obtain ⟨q', hq', -, z, h7, h8, h9⟩ := fetch_site K L.lt L.past h6 hy hv
      have h10 := List.all_eq_true.1 fetch_only x hx
      rw [h1, h6] at h10
      have h11 : q = k.r := h2 (by simpa using h10)
      obtain ⟨-, rfl⟩ := ha.same W.set hq' (by rw [h7, Nat.add_assoc]) (num_fetch h8 h9 hj).1
      exact ⟨.inl h11, .inl (num_fetch h8 h9 hj).2⟩
    have h7 := List.all_eq_true.1 all_where x hx
    unfold spotOk at h7
    rw [h1] at h7
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h7
    rcases h7 with h7 | (h7 | h7) | ⟨h7, h8⟩
    · exact absurd h7 h5
    · exact absurd h7 h6
    · exact okAt_ok h7 h2 h3 h4
    · exact ⟨.inl (h2 h7), .inr ⟨h2 h7, num_mid h8 h3 h4⟩⟩
  · exact absurd hm.symm (tensor_ne hq)
  · rcases h with ⟨_, _, h1, h2⟩ | ⟨_, rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨x, _, hm⟩
    · exact ⟨(num_row h1 h2).1, .inr (num_row h1 h2).2, .inl (num_row h1 h2).2⟩
    · exact ⟨h2, .inl rfl, .inl (num_result h1 h2)⟩
    · exact ⟨(num_tile h1).1, .inl rfl, (num_tile h1).2.imp_right fun h => ⟨rfl, h⟩⟩
    · exact absurd hm.symm (tensor_ne hq)
  · exact ⟨(num_copy h).1, .inl rfl, .inr ⟨rfl, (num_copy h).2⟩⟩

/-- **Only the fourteen last stores reach the output.** -/
theorem out_only (F : Tails W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} {b : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hl : W.H.In e (tenOf k .output b)) : ∃ t i j a, Lands W e (MegaMoeEightGpus.own (kernel k.j k.r) 0) b t i j a ∧ W.pc t i ∈ outLs := by
  have ne : ∀ {q : Nat}, q < 8 → tensorMem k .output ≠ q := tensor_ne
  replace hl : W.H.In e (none, .heap (tensorMem k .output) b) := hl
  rcases touches F T hM hmo hl with ⟨_, _, _, _, _, h8, _, _⟩ | ⟨t, i, j, a, L, _, h⟩ | ⟨t, i, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, hm, h⟩
  · exact absurd rfl (ne h8)
  · exact ⟨t, i, j, a, L, h⟩
  · exfalso
    rcases h with ⟨_, h8, _⟩ | ⟨_, hm, _⟩ | ⟨hm, _⟩ | ⟨x, hx, hm⟩
    · exact ne h8 rfl
    · exact ne W.set.gpu hm
    · exact ne W.set.gpu hm
    · exact hx (tensor_inj hm).symm
  · exact absurd hm (ne W.set.gpu)
/-- **The matrices are only read**, by copies. -/
theorem matrices_read (F : Tails W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {x : Arr} (hx : x ≠ .output) {e : W.E} {b : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hl : W.H.In e (tenOf k x b)) : W.H.Data e ∧ ¬W.H.Writes e := by
  have ne : ∀ {q : Nat}, q < 8 → tensorMem k x ≠ q := tensor_ne
  replace hl : W.H.In e (none, .heap (tensorMem k x) b) := hl
  rcases touches F T hM hmo hl with ⟨_, _, _, _, _, h8, _, _⟩ | ⟨_, _, _, _, _, hm, _⟩ | ⟨t, i, _, b, _, ev, _, _, _, _, ⟨v, hv⟩, h⟩ | ⟨_, _, _, _, hm, h⟩
  · exact absurd rfl (ne h8)
  · exact absurd (tensor_inj hm) hx
  · obtain ⟨f, op⟩ := b
    simp only at hv; subst hv
    exact ⟨.unit_read ev, by simp [Exec.Writes, Exec.acc?, ev, Op.writes]⟩
  · exact absurd hm (ne W.set.gpu)

theorem heads_ok : (allL.all fun x => Nat.ble 37632 x.2.2.1 || headT.any fun y => Nat.beq y.1 x.1 && Nat.ble y.2.1 x.2.2.1 && Nat.ble x.2.2.2 y.2.2) = true := by decide +kernel
/-- **Who uses the words at the head of a rank's buffer**: a thread itself, at one of the lines of `headT`. -/
theorem use_head (F : Tails W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} {q o : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hq : q < 8) (ho : o < 37632) (hl : W.H.In e (bufOf q o)) : HeadUse W e q o := by
  rcases touches F T hM hmo hl with ⟨t, i, j, a, L, -, -, x, hx, h1, -, h2, h3⟩ | ⟨_, _, _, _, _, hm, _⟩ | ⟨t, i, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · have h4 := List.all_eq_true.1 heads_ok x hx
    rw [Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h4
    obtain ⟨z, hz, h5⟩ := List.any_eq_true.1 (h4.resolve_left (by omega))
    simp only [Bool.and_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h5
    obtain ⟨y, hy, v, j', hv, hj, ha⟩ := L.at_
    exact ⟨t, i, j, a, L.ev, y, hy, v, j', hv, hj, (ha.buffer W.set hq).1, z, hz, by omega, by omega, by omega⟩
  · exact absurd hm.symm (tensor_ne hq)
  · rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, _, hm⟩
    · omega
    · omega
    · unfold At.token at h; omega
    · exact absurd hm.symm (tensor_ne hq)
  · omega
end World
end Lachesis.MegaMoeEightGpus
