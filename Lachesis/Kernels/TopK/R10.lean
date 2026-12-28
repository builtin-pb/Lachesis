import Kernels.TopK.R9

/-! # The listed way's steps: the flags', and the one in which each block goes over its back list and sends its counts -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- How many of the block's scores are in the 2,048 keys from `lo` on, and above them; and its two lists of them. -/
noncomputable def eN (k : KLaunch) (d : KDecoded) (ρ L lo r : Nat) : Nat := num (ln L r) fun p => lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047
noncomputable def aN (k : KLaunch) (d : KDecoded) (ρ L lo r : Nat) : Nat := num (ln L r) fun p => lo + 2047 < kp k d ρ L r p
/-- The front list `I` and the back list `J` of a block, whole. -/
structure Bk (k : KLaunch) (d : KDecoded) (c ρ L lo r : Nat) (I J : Nat → Nat) (M : Mem) : Prop where
  front : ∀ i < aN k d ρ L lo r, I i < ln L r ∧ Holds4 M c (148096 + 4 * i) (I i)
  fkey : ∀ i < aN k d ρ L lo r, lo + 2047 < kp k d ρ L r (I i)
  finj : ∀ i < aN k d ρ L lo r, ∀ j < aN k d ρ L lo r, I i = I j → i = j
  back : ∀ i < eN k d ρ L lo r, J i < ln L r ∧ Holds4 M c (156284 - 4 * i) (J i)
  mem : ∀ i < eN k d ρ L lo r, lo ≤ kp k d ρ L r (J i) ∧ kp k d ρ L r (J i) ≤ lo + 2047
  inj : ∀ i < eN k d ρ L lo r, ∀ j < eN k d ρ L lo r, J i = J j → i = j
theorem Bk.keep {c ρ L lo r : Nat} {I J : Nat → Nat} {M M' : Mem} (h : Bk k d c ρ L lo r I J M) (hn : aN k d ρ L lo r + eN k d ρ L lo r ≤ 2048) (hk : ∀ o v, 148096 ≤ o → o + 4 ≤ 156288 → Holds4 M c o v → Holds4 M' c o v) : Bk k d c ρ L lo r I J M' :=
  ⟨fun i hi => ⟨(h.front i hi).1, hk _ _ (by omega) (by omega) (h.front i hi).2⟩, h.fkey, h.finj, fun i hi => ⟨(h.back i hi).1, hk _ _ (by omega) (by omega) (h.back i hi).2⟩, h.mem, h.inj⟩

/-- The back list has every one of its scores once, so what is counted over it is counted over the block. -/
theorem Bk.num {c ρ L lo r : Nat} {I J : Nat → Nat} {M : Mem} (h : Bk k d c ρ L lo r I J M) (P : Nat → Prop) [DecidablePred P] :
    num (eN k d ρ L lo r) (fun i => P (J i)) = num (ln L r) fun p => (lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047) ∧ P p := by
  let S := (List.range (ln L r)).filter fun p => lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047
  have hS : S.length = eN k d ρ L lo r := rfl
  have hnd : ((List.range (eN k d ρ L lo r)).map J).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb e => h.inj a (List.mem_range.1 ha) b (List.mem_range.1 hb) e) List.nodup_range
  have hp : ((List.range (eN k d ρ L lo r)).map J).Perm S := by
    refine (List.subperm_of_subset hnd fun p hp => ?_).perm_of_length_le (by rw [hS]; simp)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have hi := List.mem_range.1 hi
    exact List.mem_filter.2 ⟨List.mem_range.2 (h.back i hi).1, by simpa using h.mem i hi⟩
  have := (hp.filter fun p => P p).length_eq
  unfold TopK.num
  rw [List.filter_map, List.length_map, List.filter_filter] at this
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · refine congrArg List.length (List.filter_congr fun p _ => ?_)
    by_cases h1 : P p <;> simp [h1]
/-- **The counts sent are the block's**: above the pivot, all of the front list and the greater of the back list. -/
theorem Bk.cnt {c ρ L lo pv r : Nat} {I J : Nat → Nat} {M : Mem} (h : Bk k d c ρ L lo r I J M) (hpv : lo ≤ pv ∧ pv ≤ lo + 2047) :
    nA k d ρ L pv r = (TopK.num (eN k d ρ L lo r) fun i => pv < kp k d ρ L r (J i)) + aN k d ρ L lo r ∧ (TopK.num (ln L r) fun p => kp k d ρ L r p = pv) = TopK.num (eN k d ρ L lo r) fun i => kp k d ρ L r (J i) = pv := by
  rw [h.num fun p => pv < kp k d ρ L r p, h.num fun p => kp k d ρ L r p = pv]
  refine ⟨?_, num_congr fun p _ => by omega⟩
  exact num_add (fun p => by change pv < kp k d ρ L r p ↔ _; omega) fun p => by omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

omit h hρ [Behind] in
theorem nmR_ne : nmR ≠ srVar.name ∧ nmR ≠ nmO ∧ nmK ≠ srVar.name ∧ nmK ≠ nmO ∧ nmR ≠ nmK := by
  have nn := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  exact ⟨nn.2.2.2.1.2.2.2.2.2.1, nn.2.2.2.1.1, nn.1.2.2.2.2.2.2.2.2.1, nn.1.2.2.2.1, fun e => nn.1.2.2.1 e.symm⟩

/-- **The step of the last round on the listed way**: the sums, the finder, the flags sent round. -/
theorem flags_row {F m L N B n b0 bz p rm x lo pv rm' : Nat} {H : Nat → Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hL1 : 131072 ≤ L)
    (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hx : x < 2048) (hbin : IsBin (cuH H) rm x) (hpv : (AluOp.add 32).apply [(AluOp.or 32).apply [(AluOp.shl 32).apply [x, shT 1 1], p], AluOp.selp.apply [bz, 0, 1]] = pv) (hrm' : rm' = rm - (cuH H 2048 - cuH H (x + 1)))
    (hM : Grp k d h hρ L M) (hH : ∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (528 + 4 * t) (H t)) (hE : ∀ R < 8, Ex2 (blk h hρ R) (ln L R) (kp k d ρ L R) lo M)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Yn h hρ nmR r l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((rsS (tb h hρ r q) F m (rsc r q (st L r) (ln L r) b0 bz 1 (sg L r) (bsA (tb h hρ r q) (st L r)) (nlP L)) 1 p rm (eN k d ρ L lo r) (aN k d ρ L lo r)).next []).next [])
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ r < 8, ∀ R < 8, HoldsV M' (blk h hρ R) nmR (4 * r) (fl1 (eN k d ρ L lo r) (aN k d ρ L lo r))) → (∀ r < 8, aN k d ρ L lo r + eN k d ρ L lo r ≤ 2048 → ∃ I J, Bk k d (blk h hρ r) ρ L lo r I J M') →
      (∀ r < 8, ∀ q < 1024, Ts' r q = ((ls0 (tb h hρ r q) F (ln L r) (sg L r) ⟨st L r, obase k (tb h hρ r q), sbase k ρ, rm', eN k d ρ L lo r, aN k d ρ L lo r, pv⟩).next []).next []) → Row h hρ (N + 4) (B + 9) false n M' Ts') :
    Row h hρ (N + 4) (B + 9) false (n + 1) M Ts := by
  have hle (r : Nat) : eN k d ρ L lo r ≤ 65536 ∧ aN k d ρ L lo r ≤ 65536 := by have := ln_le (r := r) hL2.2; exact ⟨(num_le _ _).trans this, (num_le _ _).trans this⟩
  refine on_row h hρ nmR_ne.1 nmR_ne.2.1 (fun r M' T' => (∀ l, (∀ i, 384 ≤ i → i < 528 → l ≠ sr (blk h hρ r) i) → (∀ R < 8, l ∉ wv (blk h hρ R) nmR (4 * r)) → M' l = M l) ∧ (∀ R < 8, HoldsV M' (blk h hρ R) nmR (4 * r) (fl1 (eN k d ρ L lo r) (aN k d ρ L lo r))) ∧
      ∀ q < 1024, T' q = ls0 (tb h hρ r q) F (ln L r) (sg L r) ⟨st L r, obase k (tb h hρ r q), sbase k ρ, rm', eN k d ρ L lo r, aN k d ρ L lo r, pv⟩) hst (fun r hr => ?_) (fun r hr M' T' hF => ⟨7903, fun q hq => by rw [hF.2.2 q hq]; exact ls0_arr _ _ _ _⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · have rs (o : Nat) : Rdn (d := d) h hρ nmR r (sr (blk h hρ r) o) := rdn_own h hρ hr (Ne.symm nmR_ne.1) o
    refine rnd2 h hρ (B := B) (m := N + 1) (x := x) (cf := fun q => rsc r q (st L r) (ln L r) b0 bz 1 (sg L r) (bsA (tb h hρ r q) (st L r)) (nlP L)) hr ⟨fun i h1 _ => ⟨.inl ⟨i, by omega, rfl⟩, rs i⟩, fun t _ l hl => by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact rs _, by omega, by omega, by omega⟩ (hM.on h hρ nmR_ne.1 hr) hs hrm hx hbin (hH r hr) (hT r hr) fun M1 T1 hp1 hs1 hG hT1 => ?_
    refine Cta.flags h hρ (B := B + 3) (x := x) (cf := fun q => rsc r q (st L r) (ln L r) b0 bz 1 (sg L r) (bsA (tb h hρ r q) (st L r)) (nlP L)) (ob := fun q => obase k (tb h hρ r q)) (sb := fun _ => sbase k ρ) hr rfl (fun _ _ => ⟨rfl, (nlP_eq (by omega)).trans (ind_eq.2 (by omega))⟩) (by have := hle r; omega) hx hs hrm hbin hG hp1 (fun R hR l hl => .inr (.inr ⟨R, hR, hl⟩)) (fun o _ => rs o) hT1 fun M' T' hp hs' hf hT' => ⟨hp, fun l g1 g2 => (hs' l g2).trans (hs1 l g1), hf, fun q hq => ?_⟩
    rw [hT' q hq, ← hpv, hrm']; rfl
  · have own {r o v : Nat} (hr : r < 8) (ho : 528 ≤ o) (hv : Holds4 M (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := fun j hj => by
      rw [(h1 r hr _ (.inl ⟨_, by omega, rfl⟩)).2, (hFn r hr).1 _ (fun i _ _ e => by have := sr_inj e; omega) fun R _ => yn_sr h hρ nmR_ne.1]; exact hv j hj
    refine next M' Ts'' (hM.on_own h hρ hL2.2 (fun r hr p hp j hj => ?_) h1 h2) (fun r hr R hR j hj => ?_) (fun r hr hn => ?_) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2.2 q hq]
    · rw [(hFn r hr).1 _ (fun i _ _ e => by have := sr_inj e; omega) fun R _ => yn_sr h hρ nmR_ne.1]; exact hM.score r hr p hp j hj
    · rw [(h1 r hr _ (.inr (.inr ⟨R, hR, wv_mem.2 ⟨j, hj, rfl⟩⟩))).2]; exact (hFn r hr).2.1 R hR j hj
    · obtain ⟨I, hI, hfi⟩ := (hE r hr).front hn
      obtain ⟨J, hJ, hinj⟩ := (hE r hr).back hn
      exact ⟨I, J, fun i hi => ⟨(hI i hi).1, own hr (by omega) (hI i hi).2.2⟩, fun i hi => (hI i hi).2.1, hfi, fun i hi => ⟨(hJ i hi).1, own hr (by change i < eN k d ρ L lo r at hi; omega) (hJ i hi).2.2⟩, fun i hi => (hJ i hi).2.1, hinj⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.flags_row
#print axioms Lachesis.TopK.Bk.cnt
