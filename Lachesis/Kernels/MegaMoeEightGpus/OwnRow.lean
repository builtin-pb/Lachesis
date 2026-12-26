import Kernels.MegaMoeEightGpus.Parts
import Kernels.MegaMoeEightGpus.OwnRec
import Kernels.MegaMoeEightGpus.OwnPlan
import Kernels.MegaMoeEightGpus.OwnPar
import Kernels.MegaMoeEightGpus.GWho
import Kernels.MegaMoeEightGpus.GValid
import Kernels.MegaMoeEightGpus.BufAt

/-! # What a pull's lines record

In a turn one lane copies a row of some rank's buffer into its warp's place (680) and says how many bytes come (681); one lane waits for them (753) and copies them on to the ring (757). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- What the four lines are, and what their operands in shared memory name. -/
theorem line680 : line 680 = (none, .cpBulk .cluster (.sp .global) (.disp 523 32 0) (.disp 517 64 0) (.bytes (.reg 524)) (some (.disp 521 32 0)) none false) ∧
    isAt 680 (.disp 523 32 0) [] (fun w r _ _ => sa r (rowAt w)) = true ∧ isAt 680 (.disp 521 32 0) [] (fun w r _ _ => sa r (rowMb w)) = true ∧ isAt 680 (.reg 524) [] (fun _ _ _ _ => 7168) = true := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem line681 : ∃ x, line 681 = (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) x (.disp 521 32 0) (.imm 1) (.reg 524)) ∧ isAt 681 (.disp 521 32 0) [] (fun w r _ _ => sa r (rowMb w)) = true ∧
    isAt 681 (.imm 1) [] (fun _ _ _ _ => 1) = true ∧ isAt 681 (.reg 524) [] (fun _ _ _ _ => 7168) = true := ⟨_, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem line753 : ∃ x body p0 pos hint, line 753 = (none, .waitLoop .acquire .cta x (.disp 571 32 0) .parity (.reg 399) body p0 pos hint) ∧ isAt 753 (.disp 571 32 0) [] (fun w r _ _ => sa r (rowMb w)) = true ∧
    isAt 753 (.reg 399) [105888] (fun _ _ _ σ => σ 105888) = true := ⟨_, _, _, _, _, rfl, by decide +kernel, by decide +kernel⟩
theorem line757 : line 757 = (none, .cpBulk (.sp .global) (.sp .shared) (.disp 584 64 0) (.disp 573 32 0) (.bytes (.reg 587)) none none false) ∧
    isAt 757 (.disp 573 32 0) [] (fun w r _ _ => sa r (rowAt w)) = true ∧ isAt 757 (.reg 587) [] (fun _ _ _ _ => 7168) = true := ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- Where a row that is copied in stands: among the rows' numbers of some rank's buffer. -/
theorem from680 : ((rd (bankAt 680) (.disp 517 64 0)).any fun t => (rngAt (knownAt facts (ranges ++ owed) 680) 680 [] t).any (·.le ⟨4, 165449472, 180122368, 7168, 165449472⟩)) = true := by decide +kernel
/-- Where it goes in the ring, as line 757's numbers have it. -/
def ringOut : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.sub 32) placeT (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) placeT (.lit 559241)) (.lit 4)) (.lit 122880))) (.lit 7168))) (.lit 391748352)) 64 0
theorem to757 : ((rd (bankAt 757) (.disp 584 64 0)).any fun t => sameT (expand [] 757 40 t) ringOut) = true := by decide +kernel

theorem div_ring {p : Nat} (h : p ≤ 840959) : p * 559241 / 2 ^ 32 / 2 ^ 4 = p / 122880 := by
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 122880 ∧ p = 122880 * a + b := ⟨p / 122880, p % 122880, Nat.mod_lt _ (by decide), by omega⟩
  have ha : a ≤ 6 := by omega
  interval_cases a <;> omega
theorem place_le (ρ : Valuation) : placeT.eval ρ ≤ 840959 := by
  unfold placeT; simp only [Term.eval]; rw [op_min]; exact (Nat.min_le_right _ _).trans (by decide)
theorem ring_eval {ρ : Valuation} {b : Nat} (hb : ρ 1036 = b) (h64 : b + At.size ≤ 2 ^ 64) : ringOut.eval ρ = b + (391748352 + 7168 * (placeT.eval ρ % 122880)) := by
  have h := place_le ρ
  have hs : At.size = 3699186432 := rfl
  rw [hs] at h64
  simp only [ringOut, Term.eval, hb]
  generalize placeT.eval ρ = p at *
  have e1 := div_ring h
  have h3 : p / 122880 * 122880 ≤ p := Nat.div_mul_le_self _ _
  have h4 := Nat.mod_add_div p 122880
  rw [op_hi, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 559241 < 2 ^ 32 by decide),
    Nat.mod_eq_of_lt (show p * 559241 / 2 ^ 32 < 2 ^ 32 by omega), e1, op_mul, Nat.mod_eq_of_lt (show p / 122880 * 122880 < 2 ^ 32 by omega), op_sub _ _ _ h3, op_wide32, op_add, op_add, show (0 : Int) = ((0 : Nat) : Int) from rfl, ofInt_add, show p - p / 122880 * 122880 = p % 122880 by omega]
  have h5 := Nat.mod_lt p (show 0 < 122880 by decide)
  generalize p % 122880 = m at *
  clear e1 h3 h4
  rw [Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), show 7168 % 2 ^ 32 = 7168 from rfl, Nat.mod_eq_of_lt (show b + m * 7168 < 2 ^ 64 by omega), Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (show b + m * 7168 + 391748352 < 2 ^ 64 by omega)]
  omega

variable {k : Job} {C : Calls} {W : World k C}
theorem sa_adr (t : Thread k) (o : Nat) : sa (rk t) o = adr t.1 o := by unfold sa rk adr; rfl

/-- **A rank's buffer, by its address.** -/
theorem buffer_byte (h : Setup k C) {q o : Nat} (hq : q < 8) (ho : o < At.size) {l : Loc} (hl : (k.ℓ.allocLoc 1 (C.buffer k.r q + o)).map k.own = some l) : l = k.own (.heap q o) ∧ k.byte l = bufOf q o := by
  obtain ⟨p, h1, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨a, A, h2, h3, h4, rfl⟩ := allocLoc_byte h1
  have ht := congrArg (·[q]?) h.host.tensors
  have hb := h.host.buffers q hq
  simp only [List.getElem?_map] at ht
  rw [List.getElem?_append_left (by simpa using hq), List.getElem?_replicate, ite_eq_left hq] at ht
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 ht
  unfold base at hb
  rw [hB] at hb
  have hs : B.size = At.size := hs
  have hb : B.base = C.buffer k.r q := hb
  obtain rfl : a = q := by
    by_contra hne
    rcases h.admits.apart a q A B h2 hB hne with h5 | h5 <;> omega
  obtain rfl := Option.some.inj (h2.symm.trans hB)
  have e : C.buffer k.r a + o - A.base = o := by omega
  have hm : k.g.memory a = _ := h.host.memories a (by omega)
  rw [ite_eq_left hq] at hm
  rw [e]
  exact ⟨rfl, by rw [k.byte_heap, hm]; rfl⟩

namespace World
theorem mb_own' (W : World k C) (t : Thread k) {o : Nat} (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) : (env k t).mbar .cluster (sa (rk t) o) = some (mb k t.1 o) := mb_both W.set t rfl ho h8

/-- What a wait for the turn's row records. -/
theorem pull_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 753) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u0 u1, (W.runs t)[i] = ⟨[[.acc ⟨mb k t.1 (rowMb (wp t)), .read (.strong .relaxed .cta) (.test (.parity ((trn W t i + 1) % 2 == 0))) u0⟩], [.acc ⟨mb k t.1 (rowMb (wp t)), .read (.strong .acquire .cta) (.wait (.parity ((trn W t i + 1) % 2 == 0))) u1⟩]], []⟩ := by
  obtain ⟨x, body, p0, pos, hint, hl, h1, h2⟩ := line753
  have hw := pull_warp hi hp (by omega)
  have v1 := val hi hp hpc (by omega) _ _ h1 (fun _ => rfl)
  have v2 := val hi hp hpc (by omega) _ _ h2 (fun h => h _ (.head _))
  obtain ⟨v, l, vq, u0, u1, h1, h2, h3, h4⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_wait ((congrArg line hpc).trans hl) hv
  rw [v1] at h1; cases h1
  rw [mb_own W.set t (o := rowMb (wp t)) (by unfold rowMb smBytes; omega) (by unfold rowMb; omega)] at h2; cases h2
  rw [v2, parity hi.le (by omega)] at h3
  have h3 := Option.some.inj h3
  have e : Phase.parity.odd vq = ((trn W t i + 1) % 2 == 0) := by
    rw [← h3]; change (trn W t i % 2 % 2 == 1) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
  exact ⟨u0, u1, by rw [h4, e]⟩

/-- What an arrival at the barrier records. -/
theorem pull_arr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 681) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨mb k t.1 (rowMb (wp t)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 7168) (some .ret) u⟩]], []⟩ := by
  obtain ⟨x, hl, h1, h2, h3⟩ := line681
  have hw := pull_warp hi hp (by omega)
  have v1 := val hi hp hpc (by omega) _ _ h1 (fun _ => rfl)
  have v2 := val hi hp hpc (by omega) _ _ h2 (fun _ => rfl)
  have v3 := val hi hp hpc (by omega) _ _ h3 (fun _ => rfl)
  obtain ⟨v, l, vn, c, vt, u, h1, h2, h3, h4, h5, h6⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_arrive ((congrArg line hpc).trans hl) hv
  rw [v1] at h1; cases h1
  rw [mb_own W.set t (o := rowMb (wp t)) (by unfold rowMb smBytes; omega) (by unfold rowMb; omega)] at h2; cases h2
  rw [v2] at h3; cases h3
  rw [v3] at h5; cases h5
  have hc : c.1 = 1 := by
    have : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl
    rw [this] at h4; cases h4; rfl
  refine ⟨u, ?_⟩
  rw [h6, hc, Nat.mod_eq_of_lt (show 7168 < 2 ^ 32 by decide)]; rfl

/-- **Where the row that a lane fetches stands**: a whole row in some rank's buffer. -/
theorem from_at (TN : ToldAll W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 680) :
    ∃ q < 8, ∃ o, (W.st t i).val (env k t) (.disp 517 64 0) = some (C.buffer k.r q + o) ∧ At.token ≤ o ∧ o + 7168 ≤ At.scale := by
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 from680
  obtain ⟨r, h3, h4⟩ := (Option.any_eq_true _ _).1 h2
  have K := known_at hi hp (TN t i hi hp).owed (by omega)
  rw [hpc] at K
  obtain ⟨s, x, ⟨q, hq, rfl⟩, h5, h6, h7, -⟩ := le_ok (K.at_ (starts_ok W t) (cs := []) (by simp) h3) h4
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h8 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = some tm by rw [show (W.st t i).pc = 680 from hpc]; exact h1)
  have hs : At.size = 3699186432 := rfl
  have h9 := (buf_room W hq).2.1
  have h10 : tm.eval (W.ρ t i) = C.buffer k.r q + x := by
    rwa [show wrap (Iv.b ⟨4, 165449472, 180122368, 7168, 165449472⟩) = 0 from wrap_off (by decide) (by decide), Nat.modEq_zero_iff] at h5
  refine ⟨q, hq, x, by rw [h8, h10], h6, ?_⟩
  have h7 : x ≤ 180122368 := h7
  have : At.scale = 289312512 := rfl
  omega
/-- **Where a lane copies its row to**: its turn's place in the ring. -/
theorem to_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 757) :
    (W.st t i).val (env k t) (.disp 584 64 0) = some (C.buffer k.r k.r + (391748352 + 7168 * (W.place t i % 122880))) := by
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 to757
  have N := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = some tm by rw [show (W.st t i).pc = 757 from hpc]; exact h1)]
  refine congrArg some ?_
  rw [← (W.way t).expand_ok (W.set.hmap t) hi.le hpc (by decide) (ks := []) (by simp [asked]) 40 tm, sameT_eq h2]
  exact ring_eval (buf_at hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)) (buf_room W W.set.gpu).2.1
end World
end Lachesis.MegaMoeEightGpus
