import Kernels.MegaMoeEightGpus.FineA
import Kernels.MegaMoeEightGpus.Polls

/-!
# What a thread knows of its numbers without being told

A parameter; what to add to an address for a rank, whichever it is; and the two places that the poll for a tile leaves beside its word (3487). Of the numbers owed only `loads` are read from memory. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-! ## What the poll for a tile leaves -/

/-- A tile's number by 640: what is left. -/
def tileLeftT : Term := .binary (.sub 32) (.var 27612) (.binary (.mulLo 32) (tileDivT 27612) (.lit 640))
theorem _root_.Lachesis.MegaMoeEightGpus.tileLeft_lt (ρ : Valuation) : tileLeftT.eval ρ = ρ 27612 % 2 ^ 32 % 640 := by
  simp only [tileLeftT, Term.eval, op_mul, div_eval]
  have h : ∀ x y : Nat, y ≤ x % 2 ^ 32 → AluOp.apply (.sub 32) [x, y] = x % 2 ^ 32 - y := fun x y h => by
    change (((x : Int) - (y : Int)) % ((2 ^ 32 : Nat) : Int)).toNat = _
    omega
  have h1 := Nat.div_mul_le_self (ρ 27612 % 2 ^ 32) 640
  have h2 := Nat.mod_lt (ρ 27612) (show 0 < 2 ^ 32 by decide)
  rw [Nat.mod_eq_of_lt (by omega), h _ _ h1]
  have h3 := Nat.div_add_mod (ρ 27612 % 2 ^ 32) 640
  omega
def addr3487T : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) tileLeftT (.lit 4))) (.lit 16814848)) 64 ((0 : Nat) : Int)
theorem line3487 : ((rd (bankAt 3487) (.disp 2782 64 0)).any fun t => sameT (strip t) addr3487T) = true ∧
    look (bankAt 3487) 2783 = some (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 27612) (.lit 3435973837)) (.lit 9)) (.lit 56)) ∧ look (bankAt 3487) 9 = some (.lit 2359296) := by decide +kernel

/-- What the poll for a tile's place leaves beside its word: the experts' products, their scales and their map. -/
theorem left3487 {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t j) (hpc : W.pc t j = 3487) : (W.st t (j + 1)).regs 2779 = some 1870732032 ∧ (W.st t (j + 1)).regs 2780 = some 983040 ∧ (W.st t (j + 1)).regs 2781 = some 2359296 := by
  have N := W.nx (List.getElem?_eq_getElem hj)
  have hl : line (W.st t j).pc = _ := (congrArg line hpc).trans l3487
  have hbk : bankAt (W.st t j).pc = bankAt 3487 := congrArg bankAt hpc
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 line3487.1
  have hv := rd_ok N.win N.lt32 N.on.2 (hbk ▸ h1)
  obtain ⟨-, h64, h128⟩ := buf_room W W.set.gpu
  have hsz : At.size = 3699186432 := rfl
  have hq := Nat.mod_lt (W.ρ t j 27612 % 2 ^ 32) (show 0 < 640 by decide)
  have e : tm.eval (W.ρ t j) = C.buffer k.r k.r + 16814848 + 4 * (W.ρ t j 27612 % 2 ^ 32 % 640) := by
    rw [← strip_eval, sameT_eq h2, addr3487T, disp_eval]
    simp only [Term.eval, op_add, op_wide32, tileLeft_lt, W.buf_at hj.le hp (by omega) (by rw [hpc]; decide)]
    generalize W.ρ t j 27612 % 2 ^ 32 % 640 = q at *
    omega
  rw [e] at hv
  obtain ⟨z, hz⟩ := N.spin_gives hl (poll_valid hj hp (by omega) ((congrArg line hpc).trans l3487) ⟨_, hv, k.r, W.set.gpu, by omega, by omega, by omega, by decide⟩)
  have r1 := N.on.2 (x := 2783) (t := _) (hbk ▸ line3487.2.1)
  have r2 := N.on.2 (x := 9) (t := _) (hbk ▸ line3487.2.2)
  rw [hz]
  generalize Term.eval (W.ρ t j) _ = n at r1
  change _ = some 2359296 at r2
  refine ⟨?_, ?_, ?_⟩ <;> simp [iter, runBody, TState.val, TState.set, r1, r2, AluOp.arity, AluOp.unspec, AluOp.apply, guard]
end World

theorem joins3488' : domOk 3488 [(3489, 5189), (6492, 6497)] = true ∧ predT 3488 = [3484, 3487] ∧ (144800, some (Term.lit 378477312)) ∈ edge 3484 3488 ∧ (144801, some (Term.lit 138240)) ∈ edge 3484 3488 ∧ (144802, some (Term.lit 4718592)) ∈ edge 3484 3488 ∧
    (144800, some (Term.var (ans 3487 2))) ∈ edge 3487 3488 ∧ (144801, some (Term.var (ans 3487 3))) ∈ edge 3487 3488 ∧ (144802, some (Term.var (ans 3487 4))) ∈ edge 3487 3488 ∧
    ([144800, 144801, 144802].all fun v => (List.range len).all fun p => !ownBy p v || Nat.beq p 3488) = true ∧ (Instr.dsts (line 3487).2)[2]? = some 2779 ∧ (Instr.dsts (line 3487).2)[3]? = some 2780 ∧ (Instr.dsts (line 3487).2)[4]? = some 2781 := by decide +kernel

/-- **Which tensors a tile's first product goes to**: the shared expert's, or the experts'; with its scales and its map. -/
theorem tile_base {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 3489 ≤ W.pc t i ∧ W.pc t i < 5189) :
    W.ρ t i 144800 = 378477312 ∧ W.ρ t i 144801 = 138240 ∧ W.ρ t i 144802 = 4718592 ∨ W.ρ t i 144800 = 1870732032 ∧ W.ρ t i 144801 = 983040 ∧ W.ρ t i 144802 = 2359296 := by
  have T := W.way t
  obtain ⟨dom, p, a1, a2, a3, b1, b2, b3, own, d1, d2, d3⟩ := joins3488'
  have wi : ∀ p, within [(3489, 5189), (6492, 6497)] p = true ↔ (3489 ≤ p ∧ p < 5189) ∨ (6492 ≤ p ∧ p < 6497) := fun p => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom dom hi ((wi _).2 (.inl h)) (by change W.pc t i < tlen; unfold tlen; omega)
  have hK : W.pc t j = 3488 := hK
  have keepv : ∀ v ∈ [144800, 144801, 144802], W.ρ t i v = W.ρ t j v := fun v hv => T.hold (H := 3488) (fun q hq ho => by
      have := List.all_eq_true.1 (List.all_eq_true.1 own v hv) q (List.mem_range.2 hq); rw [ho] at this; simpa using this)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) hj.le hi fun m h1 h2 h3 => by have := (wi _).1 (hs m h1 h2); omega
  rw [keepv _ (by simp), keepv _ (by simp), keepv _ (by simp)]
  refine head_inv W (R := fun j => j ≤ i → W.ρ t j 144800 = 378477312 ∧ W.ρ t j 144801 = 138240 ∧ W.ρ t j 144802 = 4718592 ∨ W.ρ t j 144800 = 1870732032 ∧ W.ρ t j 144801 = 983040 ∧ W.ρ t j 144802 = 2359296) (by decide) (by decide) (by decide +kernel) (fun m hml hK hpr _ hmi => ?_) (hj.le.trans hi) hK hj.le
  rw [p] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · rw [edge_far W hml h hK rfl a1 rfl, edge_far W hml h hK rfl a2 rfl, edge_far W hml h hK rfl a3 rfl]; exact .inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨r1, r2, r3⟩ := left3487 hml (hp.mono (by omega)) h
    rw [T.enters' hml h hK rfl b1, T.enters' hml h hK rfl b2, T.enters' hml h hK rfl b3]
    right
    refine ⟨?_, ?_, ?_⟩
    · change (((Instr.dsts (line 3487).2)[2]?).bind (W.st t (m + 1)).regs).getD 0 = _
      rw [d1, Option.bind_some, r1]; rfl
    · change (((Instr.dsts (line 3487).2)[3]?).bind (W.st t (m + 1)).regs).getD 0 = _
      rw [d2, Option.bind_some, r2]; rfl
    · change (((Instr.dsts (line 3487).2)[4]?).bind (W.st t (m + 1)).regs).getD 0 = _
      rw [d3, Option.bind_some, r3]; rfl

/-! ## The numbers -/

/-- The numbers owed that no word of memory gives: the ranks' differences, and eight others. -/
theorem text_split : ∀ x ∈ owed.filter (fun x => !loads.any fun y => Nat.beq y.1 x.1), (∃ p ∈ peerLs, x.1 = ans p 0 ∧ x.2.b = 3 ∧ x.2.lo = 0 ∧ x.2.r = 0) ∨ (x.2.b = 0 ∧ x.2.lo = 0 ∧ x.2.r = 0 ∧
    ((x.1 = ans 286 0 ∨ x.1 = ans 5800 0) ∧ x.2.hi = 2048 ∧ x.2.m = 1 ∨ (x.1 = ans 323 0 ∨ x.1 = ans 444 0 ∨ x.1 = ans 5790 0) ∧ x.2.hi = 7 ∧ x.2.m = 1 ∨ x.1 = ans 860 0 ∨ x.1 = ans 3487 2 ∧ x.2.hi = 1870732032 ∧ x.2.m = 1870732032 ∨ x.1 = ans 3487 3 ∧ x.2.hi = 983040 ∧ x.2.m = 983040)) := by decide +kernel

namespace World
/-- **What a thread knows of itself** is in its range. -/
theorem owed_text {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : Given W (owed.filter fun x => !loads.any fun y => Nat.beq y.1 x.1) t i := by
  intro j hj x hx hne
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t j := hp.mono hj.le
  have hd : W.Done t j := hp j hj
  have T := W.way t
  have low : x.1 < 100000 := (by decide +kernel : ∀ x ∈ owed.filter (fun x => !loads.any fun y => Nat.beq y.1 x.1), x.1 < 100000) x hx
  obtain ⟨c1, c2, c3⟩ := ans_change W hjl low hne
  have at_ : ∀ {p n}, x.1 = ans p n → n < 8 → W.pc t j = p ∧ W.ρ t (j + 1) x.1 = (((Instr.dsts (line p).2)[n]?).bind (W.st t (j + 1)).regs).getD 0 := fun {p n} h hn => by
    have hpc : W.pc t j = p := by rw [h] at c1 c2; unfold ans at c1 c2; omega
    refine ⟨hpc, ?_⟩
    rw [c3, hpc, h, show ans p n - ans p 0 = n by unfold ans; omega]
  have num : ∀ {v : Nat}, x.2.b = 0 → x.2.lo = 0 → x.2.r = 0 → v ≤ x.2.hi → v % x.2.m = 0 → InIv (starts k C t) v x.2 := fun {v} b0 l0 r0 h m0 =>
    ⟨0, v, by rw [b0]; rfl, by rw [Nat.zero_add], by omega, h, by rw [r0]; exact (Nat.modEq_zero_iff_dvd).2 (Nat.dvd_of_mod_eq_zero m0)⟩
  have small : ∀ a n w : Nat, a.field n w ≤ a := fun a n w => (Nat.mod_le ..).trans (Nat.div_le_self ..)
  have par : ∀ {p n o w d}, ParLd p n o w d → x.1 = ans p 0 → W.ρ t (j + 1) x.1 = (k.ℓ.arg n).field o w := fun {p n o w d} P h => by
    obtain ⟨hpc, e⟩ := at_ h (by decide)
    obtain ⟨⟨a, hl, -⟩, -⟩ := id P
    rw [e, hl]; change ((W.st t (j + 1)).regs d).getD 0 = _
    rw [World.param P hjl hd hpj hpc]; rfl
  obtain ⟨q0, qs, q584⟩ := W.set.host.peers
  rcases text_split x hx with ⟨p, h1, h2, h3, h4, h5⟩ | ⟨b0, l0, r0, h⟩
  · obtain ⟨hpc, e⟩ := at_ h2 (by decide)
    obtain ⟨d, a, q, g1, g2, g3⟩ := peer_at hjl hpj (hpc ▸ h1)
    have g4 := World.param_at (v := _) hjl hd rfl g1 g3 (by decide) (by omega) (show pars[3]? = some _ from rfl) (by change _ ≤ (592 : Nat); omega) rfl
    rw [e, ← hpc, g1]
    change InIv _ (((W.st t (j + 1)).regs d).getD 0) _
    rw [g4, Option.getD_some, qs q g2]
    have hq : ∃ q' < 8, (if q < 8 then (C.buffer k.r q + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 else 0) = (C.buffer k.r q' + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 := by
      split
      · exact ⟨q, ‹_›, rfl⟩
      · exact ⟨k.r, W.set.gpu, by rw [Nat.add_sub_cancel_left, Nat.mod_self]⟩
    refine ⟨_, 0, by rw [h3]; exact hq, Nat.ModEq.rfl, by omega, Nat.zero_le _, by rw [h5]⟩
  · rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | h | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
    · have hr := (out_room W).2.2.2.2
      have e : W.ρ t (j + 1) x.1 = (k.ℓ.arg 2).field 0 4 := by rcases h with h | h <;> [exact par p286 h; exact par p5800 h]
      rw [e]; exact num b0 l0 r0 (by rw [h1]; exact (small _ _ _).trans hr) (by rw [h2]; exact Nat.mod_one _)
    · have e : W.ρ t (j + 1) x.1 = (k.ℓ.arg 3).field 584 4 := by rcases h with h | h | h <;> [exact par p323 h; exact par p444 h; exact par p5790 h]
      have hr := W.set.gpu
      rw [e, q584]; exact num b0 l0 r0 (by omega) (by rw [h2]; exact Nat.mod_one _)
    · rw [par p860 h, W.set.host.statistics]; exact num b0 l0 r0 (Nat.zero_le _) (Nat.zero_mod _)
    · obtain ⟨hpc, e⟩ := at_ h (by decide)
      rw [e, joins3488'.2.2.2.2.2.2.2.2.2.1, Option.bind_some, (left3487 hjl hpj hpc).1, Option.getD_some]
      exact num b0 l0 r0 h1.ge (by rw [h2])
    · obtain ⟨hpc, e⟩ := at_ h (by decide)
      rw [e, joins3488'.2.2.2.2.2.2.2.2.2.2.1, Option.bind_some, (left3487 hjl hpj hpc).2.1, Option.getD_some]
      exact num b0 l0 r0 h1.ge (by rw [h2])
end World
end Lachesis.MegaMoeEightGpus
