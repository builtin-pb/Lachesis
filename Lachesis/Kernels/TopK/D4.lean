import Kernels.TopK.D3

/-! # The first step -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem Stay.br' {e : Env Reg Loc} {M0 : Mem} {Inp R : Loc → Prop} {G : Nat → Option (List Nat)} {L : List Nat} {w : Nat} {T0 T1 : Tree} (h0 : w = 0 → Stay e M0 Inp R G L T0) (h1 : w ≠ 0 → Stay e M0 Inp R G L T1) : Stay e M0 Inp R G L (br w T0 T1) := by
  unfold br; split
  · exact h0 ‹_›
  · exact h1 ‹_›

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

/-- What a thread may be told, the tail's stores stay. -/
theorem Stay.tl {R : Loc → Prop} {G : Nat → Option (List Nat)} {Ls : List Nat} {z o g b m : Nat} {X : Tree} (hz : z = win k (tb h hρ r q) + (1280 + o)) (ho : o + 16 ≤ 156416) (ho2 : o % 2 = 0) (hR : ∀ j < 8, ∀ l ∈ hw (blk h hρ r) (o + 2 * j), R l)
    (hX : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls X) : ∀ (n' j v : Nat), n' + j = 7 → Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (tlT z g b m X n' j v)
  | 0, j, v, hj => (⟨half_into h hρ (o := o + 2 * j) (by omega) (by omega) (by omega) (hR j (by omega)), fun _ _ => hX⟩)
  | n' + 1, j, v, hj => (⟨half_into h hρ (o := o + 2 * j) (by omega) (by omega) (by omega) (hR j (by omega)), fun _ _ =>
      Stay.br' (fun _ => (⟨trivial, fun _ _ => Stay.tl hz ho ho2 hR hX n' (j + 1) _ (by omega)⟩)) fun _ => Stay.tl hz ho ho2 hR hX n' (j + 1) _ (by omega)⟩)

theorem Stay.lp {R : Loc → Prop} {G : Nat → Option (List Nat)} {Ls : List Nat} {L F : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hR : ∀ i < sg L r, ∀ e ∈ lgS k d ρ (blk h hρ r) L r i, ∀ l ∈ e.locs, R l)
    (hX : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r))) :
    ∀ (F' i : Nat), i < sg L r → Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (TopK.lp k d h hρ r q F F' L i)
  | 0, i, hi => trivial
  | F' + 1, i, hi => by
    have h4 := sg_le (r := r) hL2.2
    rw [lp_eq h hρ hr hL hL2 hi]
    have hX' : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp k d h hρ r q F F' L (i + 1)) := by
      split
      · exact hX
      · exact Stay.lp hr hL hL2 hR hX F' (i + 1) (by omega)
    generalize (if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp k d h hρ r q F F' L (i + 1)) = X at *
    have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
    have hm := hR i hi
    have hE : ∀ l ∈ mbp (blk h hρ r) i, R l := fun l hl => by
      by_cases hc : lm L r i / 8 = 0
      · exact hm _ (lgS_mem.2 (.inr (.inl ⟨hc, rfl⟩))) l hl
      · exact hm _ (lgS_mem.2 (.inr (.inr ⟨hc, .inr rfl⟩))) l hl
    have hexp (tx : Nat) : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (.act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 tx) fun _ => X) := by
      refine (⟨fun fp he l hl => ?_, fun _ _ => hX'⟩)
      have : (eb h hρ r q).mbar (.sp .shared) _ = some fp := he
      rw [mbar_at h hρ rfl (by omega)] at this
      cases this; exact hE l hl
    have hY : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (br (ind (lm L r i / 8 = 0)) (.act (.copy (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i))) (sbase k ρ + 2 * (st L r + 16384 * i)) (16 * (lm L r i / 8)) (win k (tb h hρ r q) + (1280 + 8 * i))) fun _ => .act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 (16 * (lm L r i / 8))) fun _ => X) (.act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 0) fun _ => X)) := by
      refine Stay.br' (fun hc => ?_) fun _ => hexp _
      have hc := ind_eq.1 hc
      refine (⟨⟨fun fp he l hl => ?_, fun fp he l hl => ?_⟩, fun _ _ => hexp _⟩)
      · rw [Nat.mod_eq_of_lt (by omega)] at he
        rw [h.bytes_sr _ (o := 17024 + 32768 * i) rfl (by omega) rfl (by omega) (by omega)] at he
        cases he
        exact hm _ (lgS_mem.2 (.inr (.inr ⟨hc, .inl rfl⟩))) l (List.mem_append_left _ hl)
      · have : (eb h hρ r q).mbar (.sp .shared) _ = some fp := he
        rw [mbar_at h hρ rfl (by omega)] at this
        cases this; exact hE l hl
    refine Stay.br' (fun hc => (⟨trivial, fun _ _ => ?_⟩)) fun _ => hY
    have hc := ind_eq.1 hc
    exact Stay.tl h hρ (o := 17024 + 32768 * i + 16 * (lm L r i / 8)) (by omega) (by omega) (by omega) (fun j hj l hl => hm _ (lgS_mem.2 (.inl ⟨hc, j, hj, rfl⟩)) l hl) hY 7 0 _ rfl

/-- The value-free side of the loop. -/
theorem Stay.lp3 {R : Loc → Prop} {G : Nat → Option (List Nat)} {Ls : List Nat} {F L : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hR : ∀ i < 4, ∀ l ∈ lw (blk h hρ r) q i, R l) (hA : ∀ b < 1024, ∀ l ∈ wd (blk h hρ r) (528 + 4 * b), R l)
    (hX : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r))) :
    ∀ (F' i : Nat), i < sg L r → Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (TopK.lp3 k d h hρ r q F F' L i)
  | 0, _, _ => trivial
  | F' + 1, i, hi => by
    have h4 := sg_le (r := r) hL2.2
    have hu : ((tb h hρ r q).2 : Nat) = q := th_val h hq
    rw [lp3_eq h hρ hr hq hL2 hi]
    refine (⟨trivial, fun a _ => (⟨trivial, fun _ _ => (⟨fun fps he fp hf l hl => ?_, fun _ _ => ?_⟩)⟩)⟩)
    · rw [show ([AluOp.apply (.add 32) [a.getD 0 0, 1]] : List Nat).length = 1 from rfl, elems_lo h (tb h hρ r q) (j := i) rfl (by omega) (.inl rfl)] at he
      cases he
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hf
      have : i' = 0 := by simpa using hi'
      subst this
      rw [hu] at hl; exact hR i (by omega) l hl
    have hX : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (if i + 1 = sg L r then T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp3 k d h hρ r q F F' L (i + 1)) := by
      split
      · exact hX
      · exact Stay.lp3 hr hq hL2 hR hA hX F' (i + 1) (by omega)
    generalize (if i + 1 = sg L r then T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp3 k d h hρ r q F F' L (i + 1)) = X at *
    have hT {e K : Nat} {X : Tree} (hK : K < 2 ^ 32) (hX : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls X) {j u : Nat} : Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (hT (win k (tb h hρ r q) + 1280) e j u K X) := by
      have := cb_lt (e := e) hK
      exact (⟨atom_intoR h hρ (o := 528 + 4 * cb e K) (by omega) (by omega) (by omega) fun l hl => hA _ this l hl, fun _ _ => hX⟩)
    have hv : ∀ n j, Stay (eb h hρ r q) (mem0 k d) (Given k) R G Ls (v8T (win k (tb h hρ r q) + 1280) (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) q (lm L r i) X n j) := by
      intro n
      induction n with
      | zero => exact fun _ => hX
      | succ n ih => exact fun j => Stay.br' (fun _ => (⟨trivial, fun u _ => (⟨trivial, fun x _ => hT (ky_lt _) (Stay.br' (fun _ => hT (ky_lt _) (ih _)) fun _ => ih _)⟩)⟩)) fun _ => hX
    exact hv 8 0


/-- Where the lines of a warp's meetings are fixed: after the block's second barrier the cluster's comes. -/
def G1 (s : Nat) : Option (List Nat) := if s = 3399 then some [] else if s = 3503 then some [3735] else none

theorem shr_apart {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : Shr (blk h hρ r) l) (h2 : Shr (blk h hρ r') l) : False := by
  obtain ⟨v, u, o, rfl⟩ := h1; obtain ⟨v', u', o', e⟩ := h2
  simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e
  exact hne (blk_inj h hρ hr hr' e.2.1.1).symm

set_option maxRecDepth 100000 in
/-- What a thread may be told in the first step, it stays in its block's memory. -/
theorem stay1 {F L : Nat} (hF : 1 ≤ F) (hr : r < 8) (hq : q < 1024) (hL : L = length k ρ) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) : Stay (eb h hρ r q) (mem0 k d) (Given k) (Shr (blk h hρ r)) G1 [] (T0 (k := k) (t := tb h hρ r q) F) := by
  have hrw : rw_ k (tb h hρ r q).1 = ρ := blk_row h hρ r
  have hu : ((tb h hρ r q).2 : Nat) = q := th_val h hq
  have h4 := sg_le (r := r) hL2.2
  have hN : (vL L + 16383) / 16384 ≤ 4 := by unfold vL; omega
  have hp := (sg_pos hr hL2.1).1
  have hw {o : Nat} : ∀ l ∈ wd (blk h hρ r) o, Shr (blk h hρ r) l := fun l hl => by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨_, _, _, rfl⟩
  -- the third phase
  have p3 : Stay (eb h hρ r q) (mem0 k d) (Given k) (Shr (blk h hρ r)) G1 [3735] ((T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []) := by
    have : (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next [] = TopK.lp3 k d h hρ r q F F L 0 := by
      change br (AluOp.apply (.setp .eq 32 false) [sg L r, 0]) _ _ = _
      rw [a_eq, br_not (by omega)]; rfl
    rw [this]
    refine Stay.lp3 h hρ hr hq hL2 (fun i hi l hl => by obtain ⟨_, _, rfl⟩ := lw_mem.1 hl; exact ⟨_, _, _, rfl⟩) (fun b hb => hw) ?_ F 0 hp
    obtain ⟨K, K', e, e'⟩ := T2083_arr (t := tb h hρ r q) (F := F) (L := L) (s := st L r) (n := ln L r) (g := sg L r); rw [e]; exact ⟨rfl, rfl, K', e'⟩
  have p2 : Stay (eb h hρ r q) (mem0 k d) (Given k) (Shr (blk h hρ r)) G1 [] (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) := ⟨rfl, _, rfl, p3⟩
  have p1 : Stay (eb h hρ r q) (mem0 k d) (Given k) (Shr (blk h hρ r)) G1 [] (T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L) := by
    refine ⟨rfl, _, rfl, ?_⟩
    change Stay _ _ _ _ _ _ ((T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L).next [])
    rw [T1698_next h hρ hr hq hL3 hL2]
    refine ⟨fun fps he fp hf l hl => ?_, fun _ _ => ⟨st_intoR h hρ (o := 528 + 4 * q) rfl (by simp; omega) (by simp) (by simp) fun i hi => hw, fun _ _ => Stay.br' (fun _ => ⟨st_intoR h hρ (o := 128) rfl (by simp) (by simp) (by simp) fun i hi => hw, fun _ _ => ⟨st_intoR h hρ (o := 256) rfl (by simp) (by simp) (by simp) fun i hi => hw, fun _ _ => ?_⟩⟩) fun _ => p2⟩⟩
    · rw [show ([0, 0, 0, 0] : List Nat).length = 4 from rfl, elems_lo h (tb h hρ r q) (j := 0) (by omega) (by omega) (.inr ⟨rfl, rfl⟩)] at he
      cases he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      obtain ⟨_, _, rfl⟩ := lw_mem.1 hl; exact ⟨_, _, _, rfl⟩
    · exact Stay.lp h hρ hr hL3 hL2 (fun i hi e he l hl => by obtain ⟨_, rfl⟩ := lgS_own he l hl; exact ⟨_, _, _, rfl⟩) p2 F 0 hp
  obtain ⟨K, h1, h2⟩ := long0 h hρ (F := F) hr hq hL hL2
  rw [h1]
  refine ⟨trivial, fun as ha => ?_⟩
  rw [told_len h _ ha, hrw, ← hL, h2]
  refine Stay.br' (fun hc => ⟨fun fp he l hl => ?_, fun _ _ => p1⟩) fun _ => p1
  have hc := ind_eq.1 hc
  have : (eb h hρ r q).mbar (.sp .shared) _ = some fp := he
  rw [mbar_at h hρ rfl (by omega)] at this
  cases this
  obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl; exact ⟨_, _, _, rfl⟩

/-- **The first step** of a long row. -/
theorem step1 {F L N B n : Nat} (hF : 4 ≤ F) (hL : L = length k ρ) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19)
    (next : ∀ M Ts, Grp k d h hρ L M → (∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (hb k d ρ L R b)) → (∀ r < 8, ∀ q < 1024, Ts r q = ((T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) → Row h hρ (N + 3) (B + 162) false n M Ts) :
    Row h hρ (N + 3) (B + 162) true (n + 1) (mem0 k d) (fun r q => T0 (t := tb h hρ r q) F) := by
  refine ⟨fun r => Shr (blk h hρ r), fun r => Shr (blk h hρ r), fun _ _ => G1, fun _ _ => [], false, fun r M' Ts' => Cnt k d ρ (blk h hρ r) L r M' ∧ ∀ q < 1024, Ts' q = T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r), ?_⟩
  constructor
  · exact ⟨_, fun r hr q hq => stay1 h hρ (by omega) hr hq hL hL3 hL2, .inl fun _ _ _ h => h⟩
  · exact .inr fun r hr l hl => ((rdF_own h hρ hr hl).2.2).resolve_left (by simp)
  · intro r hr
    exact long1 h hρ (B := B + 158) (n := N + 2) hr hL hL2 fun M1 T1 hM1 hT1 => long2 h hρ (B := B + 76) (n := N + 1) hF hr hL hL3 hL2 hM1 hT1 fun M2 T2 hM2 hT2 => long3 h hρ (B := B) (n := N) hF hr hL hL2 hM2 hT2 fun M3 T3 hM3 hT3 => ⟨hM3, hT3⟩
  · exact fun r hr r' hr' hne l h1 h2 => shr_apart h hρ hr hr' hne l h1 h2
  · intro Ms Ts' hFn
    refine .inr ⟨(fun h => by cases h), fun r hr => ⟨3735, fun q hq => by rw [(hFn r hr).2 q hq]; exact T2083_arr⟩, ?_⟩
    obtain ⟨M', k1, k2, k3⟩ := glue (O := fun r => Shr (blk h hρ r)) (fun r hr r' hr' hne l h1 h2 => shr_apart h hρ hr hr' hne l h1 h2) Ms (mem0 k d)
    refine ⟨M', k1, fun Ts'' hT'' => next M' Ts'' ⟨fun l hl => ?_, fun R hR l hl ho => ?_, fun R hR p hp j hj => ?_, fun l hl => ?_⟩ (fun R hR b hb => ?_) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2 q hq]⟩
    · exact k3 l (fun r _ hl' => not_given h (ρ := ρ) (.inl hl') hl) (by obtain ⟨_, hb⟩ := mem0_known h hl; rw [hb]; trivial)
    · have := (hFn R hR).1.plain l hl ho
      rw [k2 R hR l hl this]; exact this
    · have := (hFn R hR).1.score p hp j hj
      exact (k2 R hR (sr (blk h hρ R) (17024 + 2 * p + j)) ⟨_, _, _, rfl⟩ (by rw [this]; trivial)).trans this
    · have h1 : (mem0 k d l).plain := by
        have hB : IsB l := by obtain ⟨_, _, e⟩ := mine_heap h hl; rw [e]; trivial
        unfold mem0; rw [ite_eq_left hB]
        split
        · split <;> trivial
        · trivial
      rw [k3 l (fun r _ hl' => ?_) h1]
      · exact h1
      · obtain ⟨_, _, _, rfl⟩ := hl'; obtain ⟨_, _, e⟩ := mine_heap h hl; cases e
    · exact ((hFn R hR).1.hist b hb).eq_of fun l hl hp => k2 R hR l (by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨_, _, _, rfl⟩) hp
end
end Lachesis.TopK
#print axioms Lachesis.TopK.step1
