import Kernels.MegaMhc.Loads

/-! # The coefficients and the sums that are loaded -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-! ## The coefficients, in Post's first leg -/

private theorem mix4 : ∀ z < 4, ∀ e < 2, ∀ j < 4, z ^^^ (4 * e + j) = 4 * e + (z ^^^ j) := by decide
theorem comb_put {o R j m : Nat} (ho : o % 512 = 0) (hj : j < 4) (hm : m < 16) : put .comb o (64 * R + 16 * j + m) = o + 64 * R + 16 * (R / 2 % 4 ^^^ j) + m := by
  unfold put
  rw [show Buf.comb.mix = 4 from rfl, show (o + (64 * R + 16 * j + m)) / 128 % 4 = R / 2 % 4 by omega, xor_low (by omega), show (64 * R + 16 * j + m) / 128 * 128 = 128 * (R / 2) by omega, show (64 * R + 16 * j + m) % 128 = 16 * (4 * (R % 2) + j) + m by omega,
    swiz _ (by omega) _ (by omega) m hm, mix4 _ (by omega) _ (by omega) _ hj]
  omega
theorem flat_put {b : Buf} (h : b.mix = 1) {o u : Nat} : put b o u = o + u := by unfold put; rw [h, Nat.mod_one, Nat.zero_mul, Nat.xor_zero]

/-- A leg's loads of the coefficients, for each of the lane's two rows: pre, post, and the combination's of the four inputs. -/
noncomputable def coefsOk (P : Log) (q : Nat) : Bool := (List.range 2).all fun b => P.loadsAt (2 * 0 + b) (212992 + 1024 * (q % 2) + 128 * b) .coef 2 8 && P.loadsAt (2 * 1 + b) (215040 + 1024 * (q % 2) + 128 * b) .coef 2 8 &&
  (List.range 4).all fun j => P.loadsAt (2 * (j + 2) + b) (217088 + 4096 * (q % 2) + 512 * b) (.comb j) 2 8
set_option maxRecDepth 100000 in
private theorem coefs_ok : (Tag.all.all fun t => match t with | .postP _ _ q => coefsOk t.log q | _ => true) = true := by decide +kernel

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item}

theorem coef_loads (B : W.Begun) (hx : W.tag u j = some x) {g q : Nat} {el : Bool} (ht : x.1 = .postP g el q) (hl : W.base u j + x.1.log.len ≤ (X.all u).length) (hh : X.Here u (W.base u j + x.1.log.len))
    {n o k : Nat} {ρ : Rel} (hit : x.1.log.loadsAt n o ρ 2 8 = true) (hk : k < 2) {b : Buf} (hb : b = .pre ∨ b = .post ∨ b = .comb) (h16 : (o + ρ.at (W.who u).w (W.who u).l) % 16 = 0)
    {v : Nat → Nat} (hv : ∀ z < 8, put b (b.slots + b.box * (q % 2)) (v z) = o + ρ.at (W.who u).w (W.who u).l + k * 8 + z ∧ v z < b.box) {z : Nat} (hz : z < 8) :
    W.val u j (x.1.log.got n k) / 256 ^ z % 256 = ((b.at (Job.rows ⟨S, u.1⟩) [0, 64 * (x.2.d / 20)] (v z)).map (Job.byteAt ⟨S, u.1⟩ b)).getD 0 := by
  obtain ⟨it, hi, hon, hp, ⟨ds, a, hln, hlen, hd⟩, hgot⟩ := Log.loads_item hit
  have hio := Tag.item_lt (W.tag_ok u hx) hi
  rw [hgot]
  refine (W.loads hx hi hon hp hln hd (by omega) (by omega) (by rw [hlen]; exact h16) (by rw [hlen]) (by omega) (hh.mono (by omega)) (k := k) (by omega) (q := z) (w := 8)
    (f := fun z => ((b.at (Job.rows ⟨S, u.1⟩) [0, 64 * (x.2.d / 20)] (v z)).map (Job.byteAt ⟨S, u.1⟩ b)).getD 0) (fun e a z hz U hrf => ?_) hz).2
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨-, -, -, -, s, -, hj, hq, hs⟩ := hw
  obtain ⟨h1, h2⟩ := hv z hz
  have h3 := put_in (b := b) (o := b.slots + b.box * (q % 2)) h2
  generalize hA : o + ρ.at (W.who u).w (W.who u).l + k * 8 + z = A at *
  rw [h1] at h3
  have hr : rankOf (j + (W.who u).skip) x.1 (.sm false (8 * 2) o ρ) - 1 = 2 * (s / 2) := by rw [ht]; simp only [rankOf]; omega
  have hB : A < 225280 ∧ (b.slots + b.box * (q % 2)) % 128 = 0 ∧ ¬A < 131072 ∧ ¬A < 163840 ∧ ¬A < 212992 ∧ (if A < 215040 then Buf.pre else if A < 217088 then .post else .comb) = b ∧ (A - b.slots) / b.box = q % 2 := by
    rcases hb with rfl | rfl | rfl <;> simp only [Buf.slots, Buf.box] at h3 ⊢ <;> refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
  have F := filled_byte B U nofun b1 hrf (i := 6 + s) (w := 3) (b := b) (o' := b.slots + b.box * (q % 2)) (q := 226528 + 8 * (q % 2)) (y := if s = 0 then .first else .next) (by
    rw [hr]; unfold copyAt; rw [ite_eq_right b3, ite_eq_right b4, ite_eq_right b5]; dsimp only; rw [b6, b7, show 6 + 2 * (s / 2) + q % 2 = 6 + s by omega]
    by_cases h0 : s = 0
    · rw [ite_eq_left h0, ite_eq_left (by omega)]
    · rw [ite_eq_right h0, ite_eq_right (by omega)]) (by rcases hb with rfl | rfl | rfl <;> simp [inputs]) b2 h1 (by omega)
  have hd : x.2.d = u.2.1.val + 148 * s := by rw [hs, ← W.isB u]; rfl
  have hc : (if s = 0 then Box.first else .next).coords u.2.1.val (u.2.1.val + 148 * (6 + s - 7)) = [0, 64 * (x.2.d / 20)] := by
    rw [hd]
    split
    · next h => subst h; rfl
    · next h => simp only [Box.coords]; rw [show u.2.1.val + 148 * (6 + s - 7) + 148 = u.2.1.val + 148 * s by omega]
  rwa [hc] at F

theorem half_word (v b : Nat) : bits v (32 * b) 32 < 256 ^ 4 := lt_of_lt_of_eq (Nat.mod_lt _ (Nat.two_pow_pos 32)) (by norm_num)
theorem word_of {v b q : Nat} (hq : q < 4) : bits v (32 * b) 32 / 256 ^ q % 256 = v / 256 ^ (4 * b + q) % 256 := by
  rw [show bits v (32 * b) 32 = v / 256 ^ (4 * b) % 256 ^ 4 by unfold bits; rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, show 8 * (4 * b) = 32 * b by ring]]
  exact part_byte hq

/-- **The coefficients that Post loads are its rows'.** -/
theorem coefs_loaded (B : W.Begun) (hx : W.tag u j = some x) {g q : Nat} {el : Bool} (ht : x.1 = .postP g el q) (hl : W.base u j + x.1.log.len ≤ (X.all u).length) (hh : X.Here u (W.base u j + x.1.log.len))
    {b r : Nat} (hb : b < 2) (hr : r < 4) :
    let a := Job.row ⟨S, u.1⟩ (64 * (x.2.d / 20) + (16 * ((W.who u).w % 4) + (W.who u).l / 4 + 8 * b))
    bits (W.val u j (x.1.log.got (2 * 0 + b) (r / 2))) (32 * (r % 2)) 32 = a.pre r ∧ bits (W.val u j (x.1.log.got (2 * 1 + b) (r / 2))) (32 * (r % 2)) 32 = a.post r ∧
    ∀ i < 4, bits (W.val u j (x.1.log.got (2 * (i + 2) + b) (r / 2))) (32 * (r % 2)) 32 = a.comb i r := by
  have H := List.all_eq_true.1 coefs_ok _ (Tag.mem_all _ (W.tag_ok u hx))
  rw [ht] at H; dsimp only at H
  unfold coefsOk at H
  have H := List.all_eq_true.1 H b (List.mem_range.2 hb)
  rw [← ht] at H
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨i1, i2⟩, i3⟩ := H
  have i3 := fun j (hj : j < 4) => List.all_eq_true.1 i3 j (List.mem_range.2 hj)
  have hL := (W.fits u).l
  obtain ⟨R, hR, hR1⟩ : ∃ R, R = 16 * ((W.who u).w % 4) + (W.who u).l / 4 + 8 * b ∧ R < 64 := ⟨_, rfl, by omega⟩
  intro a
  have ha : a = Job.row ⟨S, u.1⟩ (64 * (x.2.d / 20) + R) := by rw [hR]
  clear_value a; subst ha
  have hq := Nat.mod_lt q (show 2 > 0 by omega)
  have L1 := fun z (hz : z < 4) => coef_loads B hx ht hl hh i1 (k := r / 2) (by omega) (b := .pre) (.inl rfl) (by simp only [Rel.at, laneRow]; omega) (v := fun z => 16 * R + 8 * (r / 2) + z) (fun z hz => ⟨by rw [flat_put rfl]; simp only [Buf.slots, Buf.box, Rel.at, laneRow]; omega, by simp only [Buf.box]; omega⟩) (z := 4 * (r % 2) + z) (by omega)
  have L2 := fun z (hz : z < 4) => coef_loads B hx ht hl hh i2 (k := r / 2) (by omega) (b := .post) (.inr (.inl rfl)) (by simp only [Rel.at, laneRow]; omega) (v := fun z => 16 * R + 8 * (r / 2) + z) (fun z hz => ⟨by rw [flat_put rfl]; simp only [Buf.slots, Buf.box, Rel.at, laneRow]; omega, by simp only [Buf.box]; omega⟩) (z := 4 * (r % 2) + z) (by omega)
  have L3 := fun i (hi : i < 4) z (hz : z < 4) => coef_loads B hx ht hl hh (i3 i hi) (k := r / 2) (by omega) (b := .comb) (.inr (.inr rfl)) (by simp only [Rel.at, laneRow]; omega) (v := fun z => 64 * R + 16 * i + (8 * (r / 2) + z)) (fun z hz => ⟨by
    rw [comb_put (by simp only [Buf.slots, Buf.box]; omega) hi (by omega), show R / 2 % 4 = (W.who u).l / 8 by omega]; simp only [Buf.slots, Buf.box, Rel.at, laneRow]; omega, by simp only [Buf.box]; omega⟩) (z := 4 * (r % 2) + z) (by omega)
  simp only [at_pre, at_post, at_comb] at L1 L2 L3
  unfold Job.row
  split
  · next h =>
    refine ⟨Job.word_bytes ⟨S, u.1⟩ .pre _ (half_word _ _) fun q hq => ?_, Job.word_bytes ⟨S, u.1⟩ .post _ (half_word _ _) fun q hq => ?_, fun i hi => Job.word_bytes ⟨S, u.1⟩ .comb _ (half_word _ _) fun q hq => ?_⟩
    · rw [word_of hq, L1 q hq, ite_eq_left (by omega), Option.map_some, Option.getD_some]; congr 1; omega
    · rw [word_of hq, L2 q hq, ite_eq_left (by omega), Option.map_some, Option.getD_some]; congr 1; omega
    · rw [word_of hq, L3 i hi q hq, ite_eq_left (by omega), Option.map_some, Option.getD_some]; congr 1; omega
  · next h =>
    have z4 : ∀ {m : Nat}, m < 256 ^ 4 → (∀ q < 4, m / 256 ^ q % 256 = 0) → m = 0 := fun hm h => bytes_ext hm (Nat.pow_pos (by omega)) fun q hq => by rw [h q hq, Nat.zero_div]
    refine ⟨z4 (half_word _ _) fun q hq => ?_, z4 (half_word _ _) fun q hq => ?_, fun i hi => z4 (half_word _ _) fun q hq => ?_⟩
    · rw [word_of hq, L1 q hq, ite_eq_right (by omega)]; rfl
    · rw [word_of hq, L2 q hq, ite_eq_right (by omega)]; rfl
    · rw [word_of hq, L3 i hi q hq, ite_eq_right (by omega)]; rfl
end Ways
end Lachesis.MegaMhc
