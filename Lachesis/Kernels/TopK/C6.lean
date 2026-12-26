import Kernels.TopK.C5

/-! # The count over the stages -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The word at place `a` of a block's part, two scores; the coarse bin of the score at place `p`. -/
noncomputable def pw (k : KLaunch) (d : KDecoded) (ρ L r a : Nat) : Nat := val k d ρ L (st L r + 2 * a) + 65536 * val k d ρ L (st L r + 2 * a + 1)
noncomputable def kb (k : KLaunch) (d : KDecoded) (ρ L r p : Nat) : Nat := cb (p % 2) (key (pw k d ρ L r (p / 2)))
theorem cb_lt {e K : Nat} (hK : K < 2 ^ 32) : cb e K < 1024 := by unfold cb cl ch; split <;> omega
theorem kb_lt {ρ L r p : Nat} : kb k d ρ L r p < 1024 := cb_lt (key_lt _)

theorem st3_step {n i q j : Nat} (hj : j < 8) : st3 n i q j = pos3 n i q j ++ st3 n i q (j + 1) := by
  unfold st3
  obtain ⟨m, hm⟩ : ∃ m, 8 - j = m + 1 := ⟨7 - j, by omega⟩
  rw [hm, show 8 - (j + 1) = m by omega, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1
  exact List.flatMap_congr fun e _ => by rw [show j + e.succ = j + 1 + e by omega]
theorem st3_end {n i q j : Nat} (h : ¬16384 * i + 2048 * j + 2 * q < n) : st3 n i q j = [] := by
  unfold st3
  refine List.flatMap_eq_nil_iff.2 fun e _ => ?_
  unfold pos3; rw [ite_eq_right (by omega)]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q : Nat}
include h hρ

/-- The visits of a stage from its `j`-th vector on. -/
theorem Lw.v8 {E : Nat → Nat → Nat → Nat → Tree → Tree} {g : Nat → Nat → List Eff} {Pd : List Eff → Prop} {L n i m a0 c0 n0 : Nat} {X : Tree} (hq : q < 1024) (hi : i < 4) (ha : a0 = win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) (hm : m = min (n - 16384 * i) 16384)
    (hPd : ∀ es p x, p < n → Pd es → Pd (es ++ g p x))
    (hld : ∀ es, Pd es → ∀ j < 8, 2 * q + 2048 * j < m → M.word (polled es) (wd (blk h hρ r) (17024 + 32768 * i + 4096 * j + 4 * q)) = some (pw k d ρ L r (8192 * i + 1024 * j + q)) ∧ ∀ l ∈ wd (blk h hρ r) (17024 + 32768 * i + 4096 * j + 4 * q), rd q l ∧ ∀ x ∈ es, l ∉ x.locs)
    (hE : ∀ e < 2, ∀ j < 8, 16384 * i + 2048 * j + 2 * q + e < n → ∀ n' es X, Pd es → (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n' (es ++ g (16384 * i + 2048 * j + 2 * q + e) x) X) → Lw (eb h hρ r) M rd q Q (n' + c0) es (E e j (pw k d ρ L r (8192 * i + 1024 * j + q)) (key (pw k d ρ L r (8192 * i + 1024 * j + q))) X)) :
    ∀ (n' j : Nat) (l : List Nat) (es : List Eff), n' + j = 8 → Pd es → Vs g l es → (∀ p ∈ l, p ∉ st3 n i q j) → (∀ es, Pd es → Vs g (l ++ st3 n i q j) es → Lw (eb h hρ r) M rd q Q n0 es X) →
      Lw (eb h hρ r) M rd q Q (n0 + (2 * c0 + 2) * n') es (v8G E a0 q m X n' j)
  | 0, j, l, es, hj, hP, hs, hl, hX => by
    rw [show j = 8 by omega, show st3 n i q 8 = [] from rfl, List.append_nil] at hX
    exact (hX es hP hs).mono (by omega)
  | n' + 1, j, l, es, hj, hP, hs, hl, hX => by
    unfold v8G
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      obtain ⟨g1, g2⟩ := hld es hP j (by omega) (by omega)
      rw [show n0 + (2 * c0 + 2) * (n' + 1) = n0 + (2 * c0 + 2) * n' + c0 + c0 + 1 + 1 by ring]
      refine .ld (elems_r h hρ (m := 1) (o := 17024 + 32768 * i + 4096 * j + 4 * q) ?_ (by omega) (by omega) (by omega)) (vs := [pw k d ρ L r (8192 * i + 1024 * j + q)]) ?_ (fun fp hf l' hl' => ?_) ?_
      · omega
      · simp [show List.range 1 = [0] from rfl, g1]
      · have : fp = wd (blk h hρ r) (17024 + 32768 * i + 4096 * j + 4 * q) := by simpa [show List.range 1 = [0] from rfl] using hf
        subst this; exact g2 l' hl'
      refine .pick (cv_some _) fun x hx => ?_
      have hk := key_eq hx
      rw [List.getD_cons_zero] at hk ⊢
      rw [List.getD_cons_zero, hk]
      have hp1 : 16384 * i + 2048 * j + 2 * q < n := by omega
      rw [st3_step (by omega)] at hl hX
      have h0 : 16384 * i + 2048 * j + 2 * q ∈ pos3 n i q j := pos3_mem.2 ⟨hp1, 0, by omega, rfl⟩
      refine hE 0 (by omega) j (by omega) (by omega) _ es _ hP fun x0 hx0 => ?_
      have s1 := hs.step (i := 16384 * i + 2048 * j + 2 * q) (fun hm => hl _ hm (List.mem_append_left _ h0)) hx0
      have p1 := hPd es (16384 * i + 2048 * j + 2 * q) x0 hp1 hP
      refine Lw.br' (fun hc' => ?_) fun hc' => ?_
      · have hc' := ind_eq.1 hc'
        have hp2 : 16384 * i + 2048 * j + 2 * q + 1 < n := by omega
        have e : pos3 n i q j = [16384 * i + 2048 * j + 2 * q, 16384 * i + 2048 * j + 2 * q + 1] := by unfold pos3; rw [ite_eq_left hp1, ite_eq_left hp2]
        have h1 : 16384 * i + 2048 * j + 2 * q + 1 ∈ pos3 n i q j := pos3_mem.2 ⟨hp2, 1, by omega, rfl⟩
        refine hE 1 (by omega) j (by omega) (by omega) _ _ _ p1 fun x1 hx1 => ?_
        have s2 := s1.step (i := 16384 * i + 2048 * j + 2 * q + 1) (fun hm => ?_) hx1
        · refine Lw.v8 hq hi ha hm hPd hld hE n' (j + 1) _ _ (by omega) (hPd _ _ _ hp2 p1) s2 (fun p hp h3 => ?_) fun es' hP' hs' => hX es' hP' ?_
          · obtain ⟨_, a, _, b, _, h3⟩ := st3_mem.1 h3
            rcases List.mem_append.1 hp with hp | hp
            · rcases List.mem_append.1 hp with hp | hp
              · exact hl p hp (List.mem_append_right _ (st3_mem.2 ⟨by omega, a, by omega, b, by omega, h3⟩))
              · have := List.mem_singleton.1 hp; omega
            · have := List.mem_singleton.1 hp; omega
          · rw [e]; simpa using hs'
        · rcases List.mem_append.1 hm with hm | hm
          · exact hl _ hm (List.mem_append_left _ h1)
          · have := List.mem_singleton.1 hm; omega
      · have hc' := ind_ne.1 hc'
        have hp2 : ¬16384 * i + 2048 * j + 2 * q + 1 < n := by omega
        have e : pos3 n i q j = [16384 * i + 2048 * j + 2 * q] := by unfold pos3; rw [ite_eq_left hp1, ite_eq_right hp2]
        refine (Lw.v8 hq hi ha hm hPd hld hE n' (j + 1) _ _ (by omega) p1 s1 (fun p hp h3 => ?_) fun es' hP' hs' => hX es' hP' ?_).mono (by omega)
        · obtain ⟨_, a, _, b, _, h3⟩ := st3_mem.1 h3
          omega
        · rw [e]; simpa using hs'
    · have hc := ind_ne.1 hc
      rw [st3_end (by omega), List.append_nil] at hX
      exact (hX es hP hs).mono (by omega)

/-- The loop over the stages, at stage `i`. -/
noncomputable def lp3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q F m L i : Nat) : Tree := T1816 (t := tb h hρ r q) F m L (st L r) (ln L r) (sg L r) i

set_option maxRecDepth 100000 in
omit M rd Q in
theorem lp3_eq {F m L i : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) :
    lp3 k d h hρ r q F (m + 1) L i = .tau (.act (.ld (.sp .local) 4 1 (524304 + 4 * i)) fun a => .act (.poll (win k (tb h hρ r q) + (1280 + 8 * i)) (AluOp.apply (.and 32) [a.getD 0 0, 1])) fun _ => .act (.st (.sp .local) 4 (524304 + 4 * i) [AluOp.apply (.add 32) [a.getD 0 0, 1]]) fun _ =>
      v8T (win k (tb h hρ r q) + 1280) (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) q (lm L r i) (if i + 1 = sg L r then T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else lp3 k d h hρ r q F m L (i + 1)) 8 0) := by
  have hw := win_r h hρ (q := q) hr
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  have hn := ln_le (r := r) hL2.2
  have h4 := sg_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
  have e1 : dis 64 (AluOp.apply (.add 64) [v11 k (tb h hρ r q), AluOp.apply (.mulWide 32 false) [i, 4]]) 0 = 524304 + 4 * i := by
    rw [show v11 k (tb h hρ r q) = 524304 from rfl, a_mulWide, a_add64]; exact (dis0 (by omega)).trans (by omega)
  have e2 : AluOp.apply (.add 32) [v50 k (tb h hρ r q), AluOp.apply (.shl 32) [i, 3]] = win k (tb h hρ r q) + (1280 + 8 * i) := by
    rw [show v50 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 from rfl, a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, a_add]; omega
  have e3 : dis 32 (win k (tb h hρ r q) + (1280 + 8 * i)) 0 = win k (tb h hρ r q) + (1280 + 8 * i) := dis0 (by omega)
  have e4 : AluOp.apply (.min 32 false) [AluOp.apply (.sub 32) [ln L r, AluOp.apply (.shl 32) [i, 14]], 16384] = lm L r i := by
    rw [a_shl, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl, show AluOp.apply (.sub 32) [ln L r, i * 2 ^ 14 % 2 ^ 32] = ln L r - 16384 * i from (sb_eq (by omega) (by omega)).trans (by omega), min_eq h hρ (by omega) (by omega)]; rfl
  have e5 : AluOp.apply (.add 32) [AluOp.apply (.madLo 32) [i, 32760, win k (tb h hρ r q) + (1280 + 8 * i)], v54 k (tb h hρ r q)] = win k (tb h hρ r q) + (1280 + 32768 * i) + 4 * q := by
    rw [v54, h19, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_mad, a_add]; omega
  have hm : 0 < lm L r i ∧ lm L r i ≤ 16384 := by omega
  have e6 : AluOp.apply (.add 32) [lm L r i, 4294967295] = lm L r i - 1 := by rw [a_add]; omega
  have h42 : v1342 k (tb h hρ r q) = 2 * q + 2048 * 0 := by rw [v1342, h19, a_shl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl]; omega
  unfold lp3
  rw [T1816_eq]
  simp only [e1, e2, e3, e4, e5, e6]
  refine congrArg Tree.tau (congrArg _ (funext fun a => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
  have hY : T2080 (t := tb h hρ r q) F (T1816 (t := tb h hρ r q) F m) L (st L r) (ln L r) (sg L r) i = if i + 1 = sg L r then T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else T1816 (t := tb h hρ r q) F m L (st L r) (ln L r) (sg L r) (i + 1) := by
    rw [T2080_eq, show AluOp.apply (.add 32) [i, 1] = i + 1 from ad_eq (by omega), a_ne, show ind (¬(i + 1) % 2 ^ 32 = sg L r % 2 ^ 32) = ind (¬i + 1 = sg L r) from ind_iff (by omega)]
    split
    · exact br_not (not_not.2 ‹_›) _ _
    · exact br_yes ‹_› _ _
  have hv := vecs3_eq (rc := T1816 (t := tb h hρ r q) F m) (F := F) (L := L) (s := st L r) (n := ln L r) (g := sg L r) (i := i) (a := win k (tb h hρ r q) + (1280 + 32768 * i) + 4 * q) (a0 := win k (tb h hρ r q) + (1280 + (17024 + 32768 * i + 4 * q))) hq h19 hm rfl (by omega) (by omega) (by omega)
  rw [hY] at hv ⊢
  exact vS_eq (z := win k (tb h hρ r q) + 1280) h42 hq (by omega) hm rfl (by omega) ((disp (j := 17024) (by omega)).trans (by omega)) hv

/-- The turn of a visit: at a stage's mark the wait and the phase's number, at a score the count of its bin. -/
noncomputable def gh (k : KLaunch) (d : KDecoded) (ρ c L r q p x : Nat) : List Eff := if 65536 ≤ p then [.pol (mbp c (p - 65536)), .put (lw c q (p - 65536)) 1] else [.tick (wd c (528 + 4 * kb k d ρ L r p)) (.alu (.add 32)) 1 x]
omit h hρ in
theorem polled_append (a b : List Eff) : polled (a ++ b) = polled a ++ polled b := by unfold polled; exact List.filterMap_append
omit h hρ in
theorem polled_mem {fp : Fp} {es : List Eff} (h : .pol fp ∈ es) : fp ∈ polled es := List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- What a thread's log may touch while the stages before `i` are done. -/
def Pd3 (c q i : Nat) (es : List Eff) : Prop := ∀ x ∈ es, ∀ l ∈ x.locs, (∃ b < 1024, l ∈ wd c (528 + 4 * b)) ∨ ∃ i' < i, l ∈ lw c q i'

omit h hρ in
theorem word_get {M : Mem} {ps : List Fp} {f : Nat → Loc} {v : Nat → Nat} (hv : ∀ j < 4, (M (f j)).get ps = some (v j)) : M.word ps ((List.range 4).map f) = some (v 0 + 256 * (v 1 + 256 * (v 2 + 256 * v 3))) := by
  unfold Mem.word
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]

/-- The staged word at place `a`, once the stage's wait is over. -/
theorem staged_word {L i a : Nat} {ps : List Fp} (hM : Stg k d ρ (blk h hρ r) L r M) (ha : 2 * a < 8 * ((ln L r + 7) / 8)) (hi : a / 8192 = i) (hp : mbp (blk h hρ r) i ∈ ps) : M.word ps (wd (blk h hρ r) (17024 + 4 * a)) = some (pw k d ρ L r a) := by
  have h1 (p : Nat) (hp1 : p < 8 * ((ln L r + 7) / 8)) (hp2 : p / 16384 = i) (j : Nat) (hj : j < 2) : (M (sr (blk h hρ r) (17024 + 2 * p + j))).get ps = some (val k d ρ L (st L r + p) / 256 ^ j % 256) := by
    rcases hM.score p hp1 j hj with e | e
    · rw [e]; rfl
    · rw [e, hp2]; simp only [Cell.get]; rw [ite_eq_left hp]
  unfold wd
  have := word_get (M := M) (ps := ps) (f := fun j => sr (blk h hρ r) (17024 + 4 * a + j)) (v := fun j => val k d ρ L (st L r + (2 * a + j / 2)) / 256 ^ (j % 2) % 256) fun j hj => by
    have := h1 (2 * a + j / 2) (by omega) (by omega) (j % 2) (by omega)
    rwa [show 17024 + 2 * (2 * a + j / 2) + j % 2 = 17024 + 4 * a + j by omega] at this
  rw [this]
  have v0 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + 2 * a); have v1 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + 2 * a + 1)
  unfold pw
  simp only [Nat.zero_div, Nat.reduceDiv, Nat.reduceMod, pow_zero, pow_one, Nat.div_one, Nat.add_zero, ← Nat.add_assoc]
  congr 1; omega

/-- A thread's whole count. -/
theorem Lw.long3 {L F : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : Stg k d ρ (blk h hρ r) L r M)
    (hrd : ∀ l, Shr (blk h hρ r) l → (¬∃ b < 1024, l ∈ wd (blk h hρ r) (528 + 4 * b)) → (∀ q' < 1024, q' ≠ q → ∀ j < 4, l ∉ lw (blk h hρ r) q' j) → rd q l) {n0 : Nat} :
    ∀ (m i : Nat) (l : List Nat) (es : List Eff) (F' : Nat), i + (m + 1) = sg L r → m + 1 ≤ F' → Pd3 (blk h hρ r) q i es → Vs (gh k d ρ (blk h hρ r) L r q) l es → l = vh i (ln L r) q →
      (∀ es, Vs (gh k d ρ (blk h hρ r) L r q) (vh (sg L r) (ln L r) q) es → Lw (eb h hρ r) M rd q Q n0 es (T2083 (t := tb h hρ r q) F L (TopK.st L r) (ln L r) (sg L r))) →
        Lw (eb h hρ r) M rd q Q (n0 + 40 * (m + 1)) es (lp3 k d h hρ r q F F' L i) := by
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro i l es F' hm hF hP hs hl hX
    have h4 := sg_le (r := r) hL2.2
    have hn := ln_le (r := r) hL2.2
    have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
    obtain ⟨F', rfl⟩ : ∃ F'', F' = F'' + 1 := ⟨F' - 1, by omega⟩
    rw [lp3_eq h hρ hr hq hL2 (by omega)]
    have hu : ((tb h hρ r q).2 : Nat) = q := th_val h hq
    have hb1 : (tb h hρ r q).1 = blk h hρ r := rfl
    have hlwS {j : Nat} {l' : Loc} (h1 : l' ∈ lw (blk h hρ r) q j) : Shr (blk h hρ r) l' := by obtain ⟨_, _, rfl⟩ := lw_mem.1 h1; exact ⟨_, _, _, rfl⟩
    have hlwW {j b : Nat} {l' : Loc} (h1 : l' ∈ lw (blk h hρ r) q j) (h2 : l' ∈ wd (blk h hρ r) b) : False := by
      obtain ⟨_, _, rfl⟩ := lw_mem.1 h1; obtain ⟨_, _, e⟩ := wd_mem.1 h2; simp [sr] at e
    have hlwL {j j' q' : Nat} {l' : Loc} (h1 : l' ∈ lw (blk h hρ r) q j) (h2 : l' ∈ lw (blk h hρ r) q' j') : q = q' ∧ j = j' := by
      obtain ⟨_, _, rfl⟩ := lw_mem.1 h1; obtain ⟨_, _, e⟩ := lw_mem.1 h2
      simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; omega
    have hsrL {o j q' : Nat} (h2 : sr (blk h hρ r) o ∈ lw (blk h hρ r) q' j) : False := by obtain ⟨_, _, e⟩ := lw_mem.1 h2; simp [sr] at e
    have hsrW {o b : Nat} (h2 : sr (blk h hρ r) o ∈ wd (blk h hρ r) (528 + 4 * b)) (hb : b < 1024) (ho : o < 32 ∨ 17024 ≤ o) : False := by obtain ⟨_, _, e⟩ := wd_mem.1 h2; have := sr_inj e; omega
    have hn1 : 65536 + i ∉ l := by rw [hl]; intro hh; obtain ⟨_, _, hh | ⟨hh, _⟩⟩ := vh_mem.1 hh <;> omega
    have hg0 : gh k d ρ (blk h hρ r) L r q (65536 + i) 0 = [.pol (mbp (blk h hρ r) i), .put (lw (blk h hρ r) q i) 1] := by unfold gh; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    have s1 := hs.step (x := 0) hn1 (by decide)
    have hP' : Pd3 (blk h hρ r) q (i + 1) (es ++ gh k d ρ (blk h hρ r) L r q (65536 + i) 0) ∧ mbp (blk h hρ r) i ∈ polled (es ++ gh k d ρ (blk h hρ r) L r q (65536 + i) 0) := by
      rw [hg0]
      refine ⟨fun x hx l' hl' => ?_, polled_mem (List.mem_append_right _ (.head _))⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact (hP x hx l' hl').imp id fun ⟨i', h1, h2⟩ => ⟨i', by omega, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · cases hl'
        · exact .inr ⟨i, by omega, hl'⟩
    obtain ⟨MM, hMM⟩ : ∃ MM, sg L r = i + MM + 1 := ⟨sg L r - i - 1, by omega⟩
    refine Lw.mono (n := n0 + 40 * MM + 36 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine .tau (.ld (elems_lo h (tb h hρ r q) (j := i) (m := 1) rfl (by omega) (.inl rfl)) (vs := [0]) ?_ (fun fp hf l' hl' => ?_) (.poll (mbar_at h hρ rfl (by omega)) (fun l' hl' => hM.mb i (by omega) l' hl') (fun l' hl' => ?_) (.st (vs := [1]) (elems_lo h (tb h hρ r q) (j := i) (m := 1) rfl (by omega) (.inl rfl)) (List.pairwise_singleton _ _) ?_)))
    · have := word_get (M := M) (ps := polled es) (f := fun j => .byte depot.name (some (blk h hρ r, some q)) (16 + 4 * i + j)) (v := fun _ => 0) fun j hj => by rw [hM.loc q hq i (by omega) j hj]; rfl
      simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, hu, hb1, Nat.add_zero]
      unfold lw
      rw [this]; rfl
    · have : fp = lw (blk h hρ r) q i := by simpa [show List.range 1 = [0] from rfl, hu, hb1] using hf
      subst this
      refine ⟨hrd l' (hlwS hl') (fun ⟨b, _, h2⟩ => hlwW hl' h2) fun q' _ hne j _ h2 => hne (hlwL hl' h2).1.symm, fun x hx h2 => ?_⟩
      rcases hP x hx l' h2 with ⟨b, _, h2⟩ | ⟨i', hi', h2⟩
      · exact hlwW hl' h2
      · have := (hlwL hl' h2).2; omega
    · obtain ⟨j, hj, rfl⟩ := mbp_mem.1 hl'
      refine ⟨hrd _ ⟨_, _, _, rfl⟩ (fun ⟨b, hb, h2⟩ => hsrW h2 hb (by omega)) fun q' _ hne j _ h2 => hsrL h2, fun x hx h2 => ?_⟩
      rcases hP x hx _ h2 with ⟨b, hb, h2⟩ | ⟨i', hi', h2⟩
      · exact hsrW h2 hb (by omega)
      · exact hsrL h2
    have hes : es ++ [Eff.pol (mbp (blk h hρ r) i)] ++ ((List.map (fun i' => lw (tb h hρ r q).1 (tb h hρ r q).2 (i + i')) (List.range 1)).zip [1]).map (fun (fp, v) => Eff.put fp (v % 2 ^ (8 * 4))) = es ++ gh k d ρ (blk h hρ r) L r q (65536 + i) 0 := by
      rw [hg0]; simp [show List.range 1 = [0] from rfl, hu, hb1]
    rw [hes]
    have hvh : vh (i + 1) (ln L r) q = l ++ [65536 + i] ++ st3 (ln L r) i q 0 := by rw [hl]; unfold vh; rw [List.range_succ, List.flatMap_append]; simp
    have a1 : ∀ es p x, p < ln L r → (Pd3 (blk h hρ r) q (i + 1) es ∧ mbp (blk h hρ r) i ∈ polled es) → Pd3 (blk h hρ r) q (i + 1) (es ++ gh k d ρ (blk h hρ r) L r q p x) ∧ mbp (blk h hρ r) i ∈ polled (es ++ gh k d ρ (blk h hρ r) L r q p x) := fun es p x hp hP => by
      refine ⟨fun y hy l' hl' => ?_, by rw [polled_append]; exact List.mem_append_left _ hP.2⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hP.1 y hy l' hl'
      · unfold gh at hy
        rw [ite_eq_right (by omega)] at hy
        rw [List.mem_singleton.1 hy] at hl'; exact .inl ⟨_, kb_lt, hl'⟩
    have a2 : ∀ es, (Pd3 (blk h hρ r) q (i + 1) es ∧ mbp (blk h hρ r) i ∈ polled es) → ∀ j < 8, 2 * q + 2048 * j < lm L r i → M.word (polled es) (wd (blk h hρ r) (17024 + 32768 * i + 4096 * j + 4 * q)) = some (pw k d ρ L r (8192 * i + 1024 * j + q)) ∧ ∀ l ∈ wd (blk h hρ r) (17024 + 32768 * i + 4096 * j + 4 * q), rd q l ∧ ∀ x ∈ es, l ∉ x.locs := fun es hP j hj hjm => by
      refine ⟨?_, fun l' hl' => ?_⟩
      · have := staged_word h hρ hM (i := i) (a := 8192 * i + 1024 * j + q) (by unfold lm at hjm; omega) (by omega) hP.2
        rwa [show 17024 + 4 * (8192 * i + 1024 * j + q) = 17024 + 32768 * i + 4096 * j + 4 * q by omega] at this
      · obtain ⟨j', hj', rfl⟩ := wd_mem.1 hl'
        refine ⟨hrd _ ⟨_, _, _, rfl⟩ (fun ⟨b, hb, h2⟩ => hsrW h2 hb (by omega)) fun q' _ hne j _ h2 => hsrL h2, fun x hx h2 => ?_⟩
        rcases hP.1 x hx _ h2 with ⟨b, hb, h2⟩ | ⟨i', hi', h2⟩
        · exact hsrW h2 hb (by omega)
        · exact hsrL h2
    have a3 : ∀ e < 2, ∀ j < 8, 16384 * i + 2048 * j + 2 * q + e < ln L r → ∀ n' es X, (Pd3 (blk h hρ r) q (i + 1) es ∧ mbp (blk h hρ r) i ∈ polled es) → (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n' (es ++ gh k d ρ (blk h hρ r) L r q (16384 * i + 2048 * j + 2 * q + e) x) X) → Lw (eb h hρ r) M rd q Q (n' + 1) es (hT (win k (tb h hρ r q) + 1280) e j (pw k d ρ L r (8192 * i + 1024 * j + q)) (key (pw k d ρ L r (8192 * i + 1024 * j + q))) X) := fun e he j hj hp n' es X hP hX => by
      have hk : kb k d ρ L r (16384 * i + 2048 * j + 2 * q + e) = cb e (key (pw k d ρ L r (8192 * i + 1024 * j + q))) := by
        unfold kb; rw [show (16384 * i + 2048 * j + 2 * q + e) % 2 = e by omega, show (16384 * i + 2048 * j + 2 * q + e) / 2 = 8192 * i + 1024 * j + q by omega]
      have hlt := cb_lt (e := e) (key_lt (pw k d ρ L r (8192 * i + 1024 * j + q)))
      refine Lw.atomR h hρ (o := 528 + 4 * cb e (key (pw k d ρ L r (8192 * i + 1024 * j + q)))) (by omega) (by omega) (by omega) ⟨0, by decide, hM.hist _ hlt⟩ fun x hx => ?_
      have := hX x hx
      unfold gh at this
      rwa [ite_eq_right (by omega), hk] at this
    have hv {X : Tree} {n0' : Nat} := Lw.v8 h hρ (X := X) (n0 := n0') (M := M) (rd := rd) (Q := Q) (r := r) (q := q) (E := hT (win k (tb h hρ r q) + 1280)) (g := gh k d ρ (blk h hρ r) L r q) (Pd := fun es => Pd3 (blk h hρ r) q (i + 1) es ∧ mbp (blk h hρ r) i ∈ polled es) (L := L) (n := ln L r) (i := i) (m := lm L r i) (c0 := 1) hq (by omega) rfl rfl a1 a2 a3
    have hnot : ∀ p ∈ l ++ [65536 + i], p ∉ st3 (ln L r) i q 0 := fun p hp h3 => by
      obtain ⟨h5, _, _, _, _, h6⟩ := st3_mem.1 h3
      rcases List.mem_append.1 hp with hp | hp
      · rw [hl] at hp
        obtain ⟨_, _, h7 | ⟨_, _, _, _, _, h7⟩⟩ := vh_mem.1 hp <;> omega
      · have := List.mem_singleton.1 hp; omega
    first
      | (refine (hv (n0' := n0) 8 0 _ _ rfl hP' s1 hnot fun es' hP'' hs' => ?_).mono (by omega)
         rw [ite_eq_left (by omega)]
         rw [← hvh, show i + 1 = sg L r by omega] at hs'
         exact hX es' hs')
      | (refine (hv (n0' := n0 + 40 * (m + 1)) 8 0 _ _ rfl hP' s1 hnot fun es' hP'' hs' => ?_).mono (by omega)
         rw [ite_eq_right (by omega)]
         rw [← hvh] at hs'
         exact ih (i + 1) _ es' F' (by omega) (by omega) hP''.1 hs' rfl hX)
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Lw.long3
