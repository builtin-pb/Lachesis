import Kernels.TopK.X7

/-! # The three exact rounds, one after another -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem ha_any (K : Nat) : (∃ x < 2048, ha1 K = 4 * x) ∧ (∃ x < 2048, ha2 K = 4 * x) ∧ ∃ x < 2048, ha3 K = 4 * x := by
  have key (X : Nat) : ∃ x < 2048, AluOp.apply (.and 32) [X, 8188] = 4 * x := ⟨X / 2 ^ 2 % 2 ^ 11, by omega, by rw [a_and, show 8188 = (2 ^ 11 - 1) * 2 ^ 2 from rfl, and_mid]; omega⟩
  exact ⟨key _, key _, ⟨AluOp.apply (.shl 32) [K, 2] / 2 ^ 2 % 2 ^ 10, by omega, by rw [ha3, a_and, show 4092 = (2 ^ 10 - 1) * 2 ^ 2 from rfl, and_mid]; omega⟩⟩

set_option maxRecDepth 100000 in
theorem z20580 {t : Thread k} (F n L mm tl e f a i : Nat) : T20580 (t := t) F (n + 1) L L mm tl e f 1023 1 1 1 0 a i = .tau (.act (.st (.sp .shared) 4 (dis 32 a 0) [0]) fun _ => br (AluOp.apply (.setp .lt 32 false) [i, 1024])
    (.act (.bar 535) fun _ => .act (.ld (.sp .shared) 4 1 (win k t + 9600)) fun a => runT t (cntT (fun _ => neU (a.getD 0 0) 0) fun K => adr0 (win k t + 1280) (ha1 K)) ⟨F, L, mm, tl, e, f⟩ (r20650 t ⟨F, L, mm, tl, e, f⟩ (a.getD 0 0) F) (r20748 t ⟨F, L, mm, tl, e, f⟩ (a.getD 0 0)))
    (T20580 (t := t) F n L L mm tl e f 1023 1 1 1 0 (ad a 4096) (ad i 1024))) := r20580 ⟨F, L, mm, tl, e, f⟩ n a i

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem ob43 {q : Nat} (hs0 : 0 < stride k) : v43 k (th h (blk h hρ 0) q) = sbase k ρ := by
  have e := (s43 h (th h (blk h hρ 0) q) hs0).1
  rwa [show rw_ k (th h (blk h hρ 0) q).1 = ρ from blk_row h hρ 0] at e
theorem two_z {q : Nat} (hq : q < 1024) : dis 32 (z4 (th h (blk h hρ 0) q)) 0 = 1280 + 4 * q ∧ dis 32 (ad (z4 (th h (blk h hρ 0) q)) 4096) 0 = 1280 + (4 * q + 4096) ∧ AluOp.apply (.setp .lt 32 false) [q, 1024] ≠ 0 ∧ AluOp.apply (.setp .lt 32 false) [ad q 1024, 1024] = 0 := by
  obtain ⟨-, r2, -⟩ := regs7 h hρ hq
  refine ⟨by rw [r2]; exact dis0 (by omega), by rw [r2, ad_eq (by omega)]; exact (dis0 (by omega)).trans (by omega), ?_, ?_⟩
  · rw [a_ltu, ind_ne]; omega
  · rw [ad_eq (by omega), a_ltu, ind_eq]; omega

set_option maxRecDepth 100000 in
/-- **The first exact round**: by the keys' top 11 bits. -/
theorem round1 {n F B b L : Nat} {M : Mem} {Ts : Nat → Tree} (hF : 2 ≤ F) (hL : L = len k ρ) (hL2 : 2048 < L ∧ L ≤ 16384) (hs0 : 0 < stride k) (hbd : sbase k ρ + 2 * stride k ≤ 2 ^ 64) (hM : Mid k d ρ (blk h hρ 0) M) (hMp : Holds4 M (blk h hρ 0) 8320 0) (hMr : Holds4 M (blk h hρ 0) 8324 2048)
    (hT : ∀ q < 1024, Ts q = (T20559 (t := th h (blk h hρ 0) q) F L L).next [])
    (next : ∀ M Ts x, Mid k d ρ (blk h hρ 0) M → x < 2048 → IsBin (csum L (fun _ => True) fun i => ske k d ρ i / 2 ^ 21) 2048 x → Holds4 M (blk h hρ 0) 8320 (x * 2 ^ 21) → Holds4 M (blk h hρ 0) 8324 (2048 - (num L (fun _ => True) - csum L (fun _ => True) (fun i => ske k d ρ i / 2 ^ 21) (x + 1))) →
      (∀ q < 1024, Ts q = (r21052 (th h (blk h hρ 0) q) (ck F L q)).next []) → Solo h hρ (B + 46) n (b + 4) M Ts) :
    Solo h hρ (B + 46) (n + 4) b M Ts := by
  have hst := (len_le h hρ).1
  have hK (i : Nat) := tk_lt (sco k d ρ i * 65536)
  have hnum : num L (fun _ => True) = L := by unfold num; simp
  refine xround h hρ (n := n) (F := F) (Iq := fun _ => True) (dg := fun i => ske k d ρ i / 2 ^ 21) (p := 0) (rem := 2048) (co := fun p _ => neU p 0) (ha := ha1) (R := fun q p => r20650 (th h (blk h hρ 0) q) (ck F L q) p) (Tl := fun q p => r20748 (th h (blk h hρ 0) q) (ck F L q) p)
    (E1 := fun q p => r20995 (th h (blk h hρ 0) q) (ck F L q) p) (N1 := fun q a0 a1 r x5 => T21025 (t := th h (blk h hρ 0) q) F L L (ck F L q).mm (ck F L q).tl (ck F L q).e (ck F L q).f 1023 1 1 1 0 0 a0 a1 r x5) (En := fun q => r21052 (th h (blk h hρ 0) q) (ck F L q))
    (sZ := 535) (sH := 949) (sS := 974) (sF := 1000) (s1 := 956) (s2 := 959) (s3 := 962) (s4 := 965) (s5 := 968) (c1 := 977) (c2 := 978) (pv := fun x => x * 2 ^ 21) (v1 := fun q => v393 k (th h (blk h hρ 0) q)) (v2 := fun q => v398 k (th h (blk h hρ 0) q)) (v3 := fun q => v403 k (th h (blk h hρ 0) q)) (v4 := fun q => v408 k (th h (blk h hρ 0) q)) (v5 := fun q => v413 k (th h (blk h hρ 0) q)) (v6 := fun q => v416 k (th h (blk h hρ 0) q)) (v7 := fun q => v70898 k (th h (blk h hρ 0) q))
    hF hL hL2.2 hM (by decide) hMp hMr (by decide) (by rw [hnum]; omega) (fun i _ _ => by have := hK i; unfold ske; omega) hs0 (c := fun q => ck F L q) (fun q hq => ck_ok hL2.2 hq) (fun q hq => ?_) (fun _ _ _ _ => rfl) (fun q hq p m i b => ?_) (fun q hq p => ?_) (fun q p => ⟨_, rfl⟩) (fun K => (ha_any K).1) (fun i _ => ?_) (fun i _ _ => ?_) (fun q hq => ?_) (fun q hq => (vs7 h hρ hq).1) (fun q a b c e => ⟨_, rfl⟩) (fun q hq a0 a1 r x5 => ?_) (fun x hx => by beta_reduce; omega) (fun q hq => (vs7 h hρ hq).2) (fun q => ⟨_, rfl⟩) next
  · obtain ⟨z1, z2, z3, z5⟩ := two_z h hρ hq
    have r1 := (regs7 h hρ hq).1
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
    refine (hT q hq).trans ((T20559_next h hρ hq hL2).trans ((z20580 _ _ _ _ _ _ _ _ _).trans ?_))
    rw [z1, br_pos z3]
    refine congrArg Tree.tau (congrArg _ (funext fun _ => ?_))
    refine (z20580 _ _ _ _ _ _ _ _ _).trans ?_
    rw [z2, br_zero z5]; rfl
  · exact r20650_step (ck F L q) p m i b
  · exact r20748_eq (ck F L q) p _ (ob43 h hρ hs0) (by simp only [ck]; omega) (by simp only [ck]; omega) (by simp only [ck]; omega)
  · change AluOp.apply (.setp .ne 32 false) [0, 0] = _; decide
  · exact (dig3 (hK i)).1
  · exact r20995_next (ck F L q) 0
  · refine (T21025_next (ck F L q) 0 a0 a1 r x5).trans ?_
    have e1 : v70911 k (th h (blk h hρ 0) q) = q * 2 ^ 22 := by
      rw [v70911, (regs7 h hρ hq).1, a_shl, show Nat.min (22 % 2 ^ 32) 32 = 22 from rfl]; omega
    have e2 : AluOp.apply (.or 32) [q * 2 ^ 22, 0] = 2 * q * 2 ^ 21 := by rw [a_or, Nat.or_zero]; omega
    have e3 : AluOp.apply (.or 32) [2 * q * 2 ^ 21, 2097152] = (2 * q + 1) * 2 ^ 21 := by
      rw [a_or, show 2 * q * 2 ^ 21 = q * 2 ^ 22 by omega, or_add (by decide)]; omega
    rw [e1, e2, e3]

set_option maxRecDepth 100000 in
/-- **The second**: by the next 11 bits of the keys with the pivot's top 11. -/
theorem round2 {n F B b L x1 rem : Nat} {M : Mem} {Ts : Nat → Tree} (hF : 2 ≤ F) (hL : L = len k ρ) (hL2 : 2048 < L ∧ L ≤ 16384) (hs0 : 0 < stride k) (hbd : sbase k ρ + 2 * stride k ≤ 2 ^ 64) (hx1 : x1 < 2048) (hM : Mid k d ρ (blk h hρ 0) M) (hMp : Holds4 M (blk h hρ 0) 8320 (x1 * 2 ^ 21)) (hMr : Holds4 M (blk h hρ 0) 8324 rem)
    (hr1 : 0 < rem) (hr2 : rem ≤ num L fun i => ske k d ρ i / 2 ^ 21 = x1) (hT : ∀ q < 1024, Ts q = (r21052 (th h (blk h hρ 0) q) (ck F L q)).next [])
    (next : ∀ M Ts x, Mid k d ρ (blk h hρ 0) M → x < 2048 → IsBin (csum L (fun i => ske k d ρ i / 2 ^ 21 = x1) fun i => ske k d ρ i / 2 ^ 10 % 2048) rem x → Holds4 M (blk h hρ 0) 8320 (x1 * 2 ^ 21 + x * 2 ^ 10) → Holds4 M (blk h hρ 0) 8324 (rem - ((num L fun i => ske k d ρ i / 2 ^ 21 = x1) - csum L (fun i => ske k d ρ i / 2 ^ 21 = x1) (fun i => ske k d ρ i / 2 ^ 10 % 2048) (x + 1))) →
      (∀ q < 1024, Ts q = (r21567 (th h (blk h hρ 0) q) (ck F L q)).next []) → Solo h hρ (B + 46) n (b + 4) M Ts) :
    Solo h hρ (B + 46) (n + 4) b M Ts := by
  have hst := (len_le h hρ).1
  have hK (i : Nat) : ske k d ρ i < 2 ^ 32 := tk_lt (sco k d ρ i * 65536)
  refine xround h hρ (n := n) (F := F) (Iq := fun i => ske k d ρ i / 2 ^ 21 = x1) (dg := fun i => ske k d ρ i / 2 ^ 10 % 2048) (p := x1 * 2 ^ 21) (rem := rem) (co := fun p K => neU (AluOp.apply (.and 32) [K, 4292870144]) p) (ha := ha2) (R := fun q p => r21133 (th h (blk h hρ 0) q) (ck F L q) p) (Tl := fun q p => r21251 (th h (blk h hρ 0) q) (ck F L q) p)
    (E1 := fun q p => r21513 (th h (blk h hρ 0) q) (ck F L q) p) (N1 := fun q a0 a1 r x5 => T21540 (t := th h (blk h hρ 0) q) F L L (ck F L q).mm (ck F L q).tl (ck F L q).e (ck F L q).f 1023 1 1 1 0 (x1 * 2 ^ 21) a0 a1 r x5) (En := fun q => r21567 (th h (blk h hρ 0) q) (ck F L q))
    (sZ := 1010) (sH := 1467) (sS := 1489) (sF := 1515) (s1 := 1471) (s2 := 1474) (s3 := 1477) (s4 := 1480) (s5 := 1483) (c1 := 1492) (c2 := 1493) (pv := fun x => x1 * 2 ^ 21 + x * 2 ^ 10) (v1 := fun q => v393 k (th h (blk h hρ 0) q)) (v2 := fun q => v398 k (th h (blk h hρ 0) q)) (v3 := fun q => v403 k (th h (blk h hρ 0) q)) (v4 := fun q => v408 k (th h (blk h hρ 0) q)) (v5 := fun q => v413 k (th h (blk h hρ 0) q)) (v6 := fun q => v416 k (th h (blk h hρ 0) q)) (v7 := fun q => v70898 k (th h (blk h hρ 0) q))
    hF hL hL2.2 hM (by omega) hMp hMr hr1 hr2 (fun i _ _ => Nat.mod_lt _ (by decide)) hs0 (c := fun q => ck F L q) (fun q hq => ck_ok hL2.2 hq) (fun q hq => ?_) (fun _ _ _ _ => rfl) (fun q hq p m i b => ?_) (fun q hq p => ?_) (fun q p => ⟨_, rfl⟩) (fun K => (ha_any K).2.1) (fun i _ => ?_) (fun i _ _ => ?_) (fun q hq => ?_) (fun q hq => (vs7 h hρ hq).1) (fun q a b c e => ⟨_, rfl⟩) (fun q hq a0 a1 r x5 => ?_) (fun x hx => by beta_reduce; omega) (fun q hq => (vs7 h hρ hq).2) (fun q => ⟨_, rfl⟩) next
  · obtain ⟨z1, z2, z3, z5⟩ := two_z h hρ hq
    have r1 := (regs7 h hρ hq).1
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
    refine (hT q hq).trans ((r21052_next _).trans ((r21055 (ck (F + 1 + 1) L q) (F + 1) _ _).trans ?_))
    rw [r1, z1, br_pos z3]
    refine congrArg Tree.tau (congrArg _ (funext fun _ => ?_))
    refine (r21055 (ck (F + 1 + 1) L q) F _ _).trans ?_
    rw [z2, br_zero z5]; rfl
  · exact r21133_step (ck F L q) p m i b
  · exact r21251_eq (ck F L q) p _ (ob43 h hρ hs0) (by simp only [ck]; omega) (by simp only [ck]; omega) (by simp only [ck]; omega)
  · beta_reduce
    have := hK i
    rw [(mask3 (x := 0) this).1, neU, a_ne]; exact ind_iff (by omega)
  · exact (dig3 (hK i)).2.1
  · exact r21513_next (ck F L q) _
  · refine (T21540_next (ck F L q) _ a0 a1 r x5).trans ?_
    have e1 : v71374 k (th h (blk h hρ 0) q) = q * 2 ^ 11 := by
      rw [v71374, (regs7 h hρ hq).1, a_shl, show Nat.min (11 % 2 ^ 32) 32 = 11 from rfl]; omega
    have e2 : AluOp.apply (.or 32) [q * 2 ^ 11, x1 * 2 ^ 21] = x1 * 2 ^ 21 + 2 * q * 2 ^ 10 := by rw [a_or, Nat.or_comm, or_add (by omega)]; omega
    have e3 : AluOp.apply (.or 32) [x1 * 2 ^ 21 + 2 * q * 2 ^ 10, 1024] = x1 * 2 ^ 21 + (2 * q + 1) * 2 ^ 10 := by
      rw [a_or, show x1 * 2 ^ 21 + 2 * q * 2 ^ 10 = (x1 * 2 ^ 10 + q) * 2 ^ 11 by omega, or_add (by decide)]; omega
    rw [e1, e2, e3]

set_option maxRecDepth 100000 in
/-- **The third**: by the last 10 bits of the keys with the pivot's top 22. -/
theorem round3 {n F B b L x2 rem : Nat} {M : Mem} {Ts : Nat → Tree} (hF : 2 ≤ F) (hL : L = len k ρ) (hL2 : 2048 < L ∧ L ≤ 16384) (hs0 : 0 < stride k) (hbd : sbase k ρ + 2 * stride k ≤ 2 ^ 64) (hx2 : x2 < 2 ^ 22) (hM : Mid k d ρ (blk h hρ 0) M) (hMp : Holds4 M (blk h hρ 0) 8320 (x2 * 2 ^ 10)) (hMr : Holds4 M (blk h hρ 0) 8324 rem)
    (hr1 : 0 < rem) (hr2 : rem ≤ num L fun i => ske k d ρ i / 2 ^ 10 = x2) (hT : ∀ q < 1024, Ts q = (r21567 (th h (blk h hρ 0) q) (ck F L q)).next [])
    (next : ∀ M Ts x, Mid k d ρ (blk h hρ 0) M → x < 1024 → IsBin (csum L (fun i => ske k d ρ i / 2 ^ 10 = x2) fun i => ske k d ρ i % 1024) rem x → Holds4 M (blk h hρ 0) 8320 (x2 * 2 ^ 10 + x) → Holds4 M (blk h hρ 0) 8324 (rem - ((num L fun i => ske k d ρ i / 2 ^ 10 = x2) - csum L (fun i => ske k d ρ i / 2 ^ 10 = x2) (fun i => ske k d ρ i % 1024) (x + 1))) →
      (∀ q < 1024, Ts q = (r22079 (th h (blk h hρ 0) q) (ck F L q)).next []) → Solo h hρ (B + 46) n (b + 4) M Ts) :
    Solo h hρ (B + 46) (n + 4) b M Ts := by
  have hst := (len_le h hρ).1
  have hK (i : Nat) : ske k d ρ i < 2 ^ 32 := tk_lt (sco k d ρ i * 65536)
  refine xround h hρ (n := n) (F := F) (Iq := fun i => ske k d ρ i / 2 ^ 10 = x2) (dg := fun i => ske k d ρ i % 1024) (p := x2 * 2 ^ 10) (rem := rem) (co := fun p K => neU (AluOp.apply (.and 32) [K, 4294966272]) p) (ha := ha3) (R := fun q p => r21647 (th h (blk h hρ 0) q) (ck F L q) p) (Tl := fun q p => r21765 (th h (blk h hρ 0) q) (ck F L q) p)
    (E1 := fun q p => r22027 (th h (blk h hρ 0) q) (ck F L q) p) (N1 := fun q a0 a1 r x5 => T22054 (t := th h (blk h hρ 0) q) F L L (ck F L q).mm (ck F L q).tl 1023 1 (x2 * 2 ^ 10) a0 a1 r x5) (En := fun q => r22079 (th h (blk h hρ 0) q) (ck F L q))
    (sZ := 1524) (sH := 1981) (sS := 2003) (sF := 2028) (s1 := 1985) (s2 := 1988) (s3 := 1991) (s4 := 1994) (s5 := 1997) (c1 := 2006) (c2 := 2007) (pv := fun x => AluOp.apply (.or 32) [x, x2 * 2 ^ 10]) (v1 := fun q => v393 k (th h (blk h hρ 0) q)) (v2 := fun q => v398 k (th h (blk h hρ 0) q)) (v3 := fun q => v403 k (th h (blk h hρ 0) q)) (v4 := fun q => v408 k (th h (blk h hρ 0) q)) (v5 := fun q => v413 k (th h (blk h hρ 0) q)) (v6 := fun q => v416 k (th h (blk h hρ 0) q)) (v7 := fun q => v70898 k (th h (blk h hρ 0) q))
    hF hL hL2.2 hM (by omega) hMp hMr hr1 hr2 (fun i _ _ => (Nat.mod_lt _ (by decide)).trans (show 1024 < 2048 by decide)) hs0 (c := fun q => ck F L q) (fun q hq => ck_ok hL2.2 hq) (fun q hq => ?_) (fun _ _ _ _ => rfl) (fun q hq p m i b => ?_) (fun q hq p => ?_) (fun q p => ⟨_, rfl⟩) (fun K => (ha_any K).2.2) (fun i _ => ?_) (fun i _ _ => ?_) (fun q hq => ?_) (fun q hq => (vs7 h hρ hq).1) (fun q a b c e => ⟨_, rfl⟩) (fun q hq a0 a1 r x5 => ?_) (fun x hx => or_lt) (fun q hq => (vs7 h hρ hq).2) (fun q => ⟨_, rfl⟩) fun M' T' x hM' hx hbin hp hr hT' => ?_
  · obtain ⟨z1, z2, z3, z5⟩ := two_z h hρ hq
    have r1 := (regs7 h hρ hq).1
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
    refine (hT q hq).trans ((r21567_next _).trans ((r21569 (ck (F + 1 + 1) L q) (F + 1) _ _).trans ?_))
    rw [r1, z1, br_pos z3]
    refine congrArg Tree.tau (congrArg _ (funext fun _ => ?_))
    refine (r21569 (ck (F + 1 + 1) L q) F _ _).trans ?_
    rw [z2, br_zero z5]; rfl
  · exact r21647_step (ck F L q) p m i b
  · exact r21765_eq (ck F L q) p _ (ob43 h hρ hs0) (by simp only [ck]; omega) (by simp only [ck]; omega) (by simp only [ck]; omega)
  · beta_reduce
    have := hK i
    rw [(mask3 (x := 0) this).2, neU, a_ne]; exact ind_iff (by omega)
  · exact (dig3 (hK i)).2.2
  · exact r22027_next (ck F L q) _
  · refine (T22054_next (ck F L q) _ a0 a1 r x5).trans ?_
    have e1 : v3587 k (th h (blk h hρ 0) q) = 2 * q + 1 := by rw [v3587, (regs7 h hρ hq).2.2.2.2]; exact ad_eq (by omega)
    rw [e1, (regs7 h hρ hq).2.2.2.2]
  · have hx3 : x < 1024 := by
      by_contra hn
      have e : ∀ y, 1024 ≤ y → csum L (fun i => ske k d ρ i / 2 ^ 10 = x2) (fun i => ske k d ρ i % 1024) y = num L fun i => ske k d ρ i / 2 ^ 10 = x2 := fun y hy => num_congr fun i _ => ⟨fun h => h.1, fun h' => ⟨h', by change ske k d ρ i % 1024 < y; omega⟩⟩
      have := hbin.2; rw [e 2048 (by omega), e x (by omega)] at this; omega
    refine next M' T' x hM' hx3 hbin ?_ hr hT'
    have : AluOp.apply (.or 32) [x, x2 * 2 ^ 10] = x2 * 2 ^ 10 + x := by rw [a_or, Nat.or_comm, or_add (by omega)]; omega
    rwa [this] at hp
end
end Lachesis.TopK
