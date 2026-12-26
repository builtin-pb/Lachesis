import Kernels.TopK.X10

/-! # The rescan whole -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

set_option maxRecDepth 100000 in
theorem T20559_bar {t : Thread k} {F L : Nat} : ∃ K, T20559 (t := t) F L L = .act (.bar 507) K := ⟨_, rfl⟩

/-- One round's step: of the scores `I` that tie so far, those of a higher digit join the `G` above, and those of digit `x` tie. -/
theorem next_bin {L rem x T : Nat} {G I : Nat → Prop} [DecidablePred G] [DecidablePred I] {dg : Nat → Nat} (hd : ∀ i < L, I i → dg i < 2048) (h0 : num L G + rem = T) (hG : ∀ i, ¬(G i ∧ I i)) (hb : IsBin (csum L I dg) rem x) :
    0 < rem - (num L I - csum L I dg (x + 1)) ∧ rem - (num L I - csum L I dg (x + 1)) ≤ num L (fun i => I i ∧ dg i = x) ∧ num L (fun i => G i ∨ I i ∧ x < dg i) + (rem - (num L I - csum L I dg (x + 1))) = T := by
  obtain ⟨h1, h2⟩ := hb
  rw [csum_all hd] at h1 h2
  have e1 := csum_succ (L := L) (Iq := I) (dg := dg) x
  have e2 : num L I = csum L I dg (x + 1) + num L fun i => I i ∧ x < dg i := num_add (fun i => show _ ↔ (I i ∧ dg i < x + 1) ∨ I i ∧ x < dg i from ⟨fun hI => (Nat.lt_or_ge x (dg i)).elim (fun h => .inr ⟨hI, h⟩) fun h => .inl ⟨hI, by omega⟩, fun h => h.elim And.left And.left⟩) fun i h => by have : dg i < x + 1 := h.1.2; have := h.2.2; omega
  have e3 : num L (fun i => G i ∨ I i ∧ x < dg i) = num L G + num L fun i => I i ∧ x < dg i := num_add (fun i => Iff.rfl) fun i h => hG i ⟨h.1, h.2.1⟩
  omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **The rescan**: three rounds find the pivot, and the scores above it are written, and as many equal to it as there is room for. -/
theorem exact_done {n F B b L : Nat} {M : Mem} {Ts : Nat → Tree} (hF : 4 ≤ F) (hL : L = len k ρ) (hL2 : 2048 < L ∧ L ≤ 16384) (hs0 : 0 < stride k) (hbd : sbase k ρ + 2 * stride k ≤ 2 ^ 64) (hM : Mid k d ρ (blk h hρ 0) M) (hMp : Holds4 M (blk h hρ 0) 8320 0) (hMr : Holds4 M (blk h hρ 0) 8324 2048)
    (hT : ∀ q < 1024, Ts q = (T20559 (t := th h (blk h hρ 0) q) F L L).next []) : Solo h hρ (B + 46) (n + 15) b M Ts := by
  refine round1 h hρ (n := n + 11) (by omega) hL hL2 hs0 hbd hM hMp hMr hT fun M1 T1 x1 hM1 hx1 hb1 hp1 hr1 hT1 => ?_
  have hK (i : Nat) : ske k d ρ i < 2 ^ 32 := tk_lt _
  obtain ⟨a1, b1, c1⟩ := next_bin (G := fun _ => False) (fun i _ _ => by have := hK i; omega) (T := 2048) (by rw [show (num L fun _ => False) = 0 by unfold num; simp]) (fun i h => h.1) hb1
  generalize 2048 - (num L (fun _ => True) - csum L (fun _ => True) (fun i => ske k d ρ i / 2 ^ 21) (x1 + 1)) = rem1 at *
  refine round2 h hρ (n := n + 7) (by omega) hL hL2 hs0 hbd hx1 hM1 hp1 hr1 a1 (b1.trans_eq (num_congr fun i _ => by simp)) hT1 fun M2 T2 x2 hM2 hx2 hb2 hp2 hr2 hT2 => ?_
  obtain ⟨a2, b2, c2⟩ := next_bin (fun i _ _ => Nat.mod_lt _ (by decide)) c1 (fun i h => by have h1 := h.1.resolve_left id; have := h.2; omega) hb2
  generalize rem1 - _ = rem2 at *
  refine round3 h hρ (n := n + 3) (x2 := x1 * 2 ^ 11 + x2) (by omega) hL hL2 hs0 hbd (by omega) hM2 (by rwa [show (x1 * 2 ^ 11 + x2) * 2 ^ 10 = x1 * 2 ^ 21 + x2 * 2 ^ 10 by omega]) hr2 a2 (b2.trans_eq (num_congr fun i _ => by omega)) hT2 fun M3 T3 x3 hM3 hx3 hb3 hp3 hr3 hT3 => ?_
  obtain ⟨a3, b3, c3⟩ := next_bin (fun i _ _ => (Nat.mod_lt _ (by decide)).trans (show 1024 < 2048 by decide)) c2 (fun i h => by have h2 := h.2; rcases h.1 with h1 | h1 <;> [have h1 := h1.resolve_left id; skip] <;> omega) hb3
  generalize rem2 - _ = rem3 at *
  refine emit1 h hρ (n := n + 2) (P := (x1 * 2 ^ 11 + x2) * 2 ^ 10 + x3) hM3 (by omega) hp3 hr3 hT3 fun M4 T4 hM4 h1 h0 hr hT4 => ?_
  exact emit2 h hρ (n := n) (by omega) hL hL2 hs0 hbd hM4 (by omega) (by omega) ((num_congr fun i _ => by simp only [false_or, true_and]; omega).trans (show num L _ = _ from Nat.eq_sub_of_add_eq c3)) (b3.trans_eq (num_congr fun i _ => by omega)) h1 h0 hr hT4

theorem cold_eq {q F L : Nat} (hq : q < 1024) : cold (t := th h (blk h hρ 0) q) F L =
    br (ind (¬q = 0)) (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) q) + 9600) [0, 2048]) fun _ => T20559 (t := th h (blk h hρ 0) q) F L L) (T20559 (t := th h (blk h hρ 0) q) F L L) := by
  have h72 : v52 k (th h (blk h hρ 0) q) = ind (¬q = 0) := by rw [v52, (regs7 h hρ hq).1, a_ne]; exact ind_iff (by omega)
  unfold cold
  rw [h72]

/-- **The scatter's phase, too full a bin**: the pivot's place is cleared for the rescan. -/
theorem mid5_cold {n F B L b : Nat} {M : Mem} {Ts : Nat → Tree} {R : Nat → Nat → Nat} (hL : L ≤ 16384) (hM : Found k d ρ (blk h hρ 0) L R b M) (hb : 2048 < hst R L b)
    (hT : ∀ q < 1024, Ts q = (T534' (t := th h (blk h hρ 0) q) ⟨F, L, R q⟩).next [])
    (next : ∀ M Ts, Mid k d ρ (blk h hρ 0) M → Holds4 M (blk h hρ 0) 8320 0 → Holds4 M (blk h hρ 0) 8324 2048 → (∀ q < 1024, Ts q = (T20559 (t := th h (blk h hρ 0) q) F L L).next []) → Solo h hρ (B + 46) n 5 M Ts) :
    Solo h hρ (B + 46) (n + 1) 4 M Ts := by
  obtain ⟨hb4, hthr⟩ := hM.thr
  have hle : cum R L (b + 1) = cum R L b + hst R L b ∧ cum R L (b + 1) ≤ L := ⟨cum_succ b, cum_le hL _⟩
  have e1 : ad (hst R L b) (L - cum R L (b + 1)) = hst R L b + (L - cum R L (b + 1)) := ad_eq (by omega)
  have way (X Y : Tree) (a : List Nat) (ha : a = [b, L - cum R L (b + 1), hst R L b, 0]) : br (gtU (AluOp.apply (.min 32 false) [a.getD 2 0, ad (a.getD 2 0) (a.getD 1 0)]) 2048) X Y = Y := by
    subst ha
    simp only [List.getD_cons_zero, List.getD_cons_succ, e1]
    rw [min_eq h hρ (by omega) (by omega), br_pos (w := gtU (min _ _) 2048) (by rw [gtU, a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ind_ne]; omega)]
  let Te (q : Nat) : Tree := T20559 (t := th h (blk h hρ 0) q) F L L
  have hbar (q : Nat) : ∃ K, Te q = .act (.bar 507) K := T20559_bar
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wd (blk h hρ 0) 8320) 0, .put (wd (blk h hρ 0) 8324) 2048] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : ∃ o v, (o = 8320 ∧ v = 0 ∨ o = 8324 ∧ v = 2048) ∧ e = .put (wd (blk h hρ 0) o) v := by
    simp only [lg] at he; split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [⟨_, _, .inl ⟨rfl, rfl⟩, rfl⟩, ⟨_, _, .inr ⟨rfl, rfl⟩, rfl⟩]
    · cases he
  refine Solo.phase h hρ (R := fun _ => Sct k ρ (blk h hρ 0)) (A := Two (blk h hρ 0)) (B := B + 46)
    (fun q es T => es = lg q ∧ T = Te q) hM.toMid (fun l hl => ⟨?_, fun _ _ => ?_⟩) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rcases hl with hl | hl <;> exact wd_own hl
  · rintro (hm | ⟨o, ho, _, hl'⟩)
    · obtain ⟨_, _, e⟩ := mine_heap h hm
      rcases hl with hl | hl <;> obtain ⟨_, _, e'⟩ := wd_mem.1 hl <;> rw [e'] at e <;> cases e
    · rcases hl with hl | hl
      · exact wd_disj (by omega) l hl hl'
      · exact wd_disj (by omega) l hl hl'
  · rw [hT q hq, T534_next]
    refine .inr (.inl ⟨trivial, fun a _ => Free.br' (fun _ => Free.br' (fun _ => Free.scat h hρ) fun _ => Free.scat h hρ) fun _ => Free.br' (fun _ => Free.st' (st_into h hρ (o := 8320) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => .inr ⟨_, by omega, by have : i < 2 := hi; omega, hl⟩) fun _ => id20559 _ _ _ _ _ _ _ _ _ _) fun _ => id20559 _ _ _ _ _ _ _ _ _ _⟩)
  · refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 45) (fun q hq => ?_) fun q es T hP => by rw [hP.2]; obtain ⟨K, e⟩ := hbar q; rw [e]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, T534_next]
    refine Lw.ldS h hρ (n := B + 44) (o := 144) (x := fun i => [b, L - cum R L (b + 1), hst R L b, 0].getD i 0) (by rw [win0 h _ (rk0 h hρ)]) (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, ?_, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) ?_
    · interval_cases i
      · exact ⟨by simpa using hM.w0, by simp; omega⟩
      · exact ⟨by simpa using hM.w1, by simp; omega⟩
      · exact ⟨by simpa using hM.w2, by simp; omega⟩
      · exact ⟨by simpa using hM.w3, by simp⟩
    · rintro (hl' | hl')
      · exact wd_disj (by omega) l hl hl'
      · exact wd_disj (by omega) l hl hl'
    · rcases hr with hm | ⟨o, ho, _, hl'⟩
      · obtain ⟨_, _, e⟩ := mine_heap h hm
        obtain ⟨_, _, e'⟩ := wd_mem.1 hl; rw [e'] at e; cases e
      · exact wd_disj (by omega) l hl hl'
    · rw [way _ _ ((List.range 4).map fun i => [b, L - cum R L (b + 1), hst R L b, 0].getD i 0) (by simp [show List.range 4 = [0, 1, 2, 3] from rfl])]
      change Lw _ _ _ _ _ _ _ (cold (t := th h (blk h hρ 0) q') F L)
      rw [cold_eq h hρ hq1]
      have hr : (Te q').rests := by obtain ⟨K, e⟩ := hbar q'; rw [e]; exact rfl
      refine Lw.br' (fun hc => ?_) fun hc => ?_
      · have hc := not_not.1 (ind_eq.1 hc)
        exact Lw.stS h hρ (n := B + 43) (o := 8320) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (.stop ⟨by simp only [lg]; rw [ite_eq_left hc]; simp [show List.range 2 = [0, 1] from rfl], rfl⟩ hr)
      · have hc := ind_ne.1 hc
        exact .stop ⟨by simp only [lg]; rw [ite_eq_right hc], rfl⟩ hr
  · rw [hP.1]; intro e he
    obtain ⟨_, _, _, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨o, v, h1, rfl⟩ := mem hx; obtain ⟨o', v', h2, rfl⟩ := mem hy
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr ⟨rfl, rfl⟩, .inl (wd_disj (by omega)), .inl (wd_disj (by omega)), .inr ⟨rfl, rfl⟩]
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have e0 : es 0 = [.put (wd (blk h hρ 0) 8320) 0, .put (wd (blk h hρ 0) 8324) 2048] := by rw [(hP 0 (by omega)).1]; rfl
    refine ⟨⟨507, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' hM' (fun j hj => hput 0 (by omega) _ _ (by rw [e0]; exact .head _) j _ (by simp [wd, hj])) (fun j hj => hput 0 (by omega) (wd (blk h hρ 0) 8324) 2048 (by rw [e0]; exact .tail _ (.head _)) j _ (by simp [wd, hj])) fun q hq => ?_⟩
    · rw [(hP q hq).2]; exact hbar q
    · rw [hT'' q hq, (hP q hq).2]
end
end Lachesis.TopK
#print axioms Lachesis.TopK.exact_done
