import Kernels.TopK.D9

/-! # The scatter of a long row's block, whole -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}

/-- What is left to add from stage `i` on. -/
noncomputable def rem3 (k : KLaunch) (d : KDecoded) (ρ L r b0 q i : Nat) : Nat := ((List.range (sg L r - i)).map fun e => abv k d ρ L r b0 (st3 (ln L r) (i + e) q 0)).sum
theorem rem3_step {L b0 i : Nat} (hi : i < sg L r) : rem3 k d ρ L r b0 q i = abv k d ρ L r b0 (st3 (ln L r) i q 0) + rem3 k d ρ L r b0 q (i + 1) := by
  unfold rem3
  obtain ⟨m, hm⟩ : ∃ m, sg L r - i = m + 1 := ⟨sg L r - i - 1, by omega⟩
  rw [hm, show sg L r - (i + 1) = m by omega, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  congr 2
  exact List.map_congr_left fun e _ => by simp only [Function.comp]; rw [show i + e.succ = i + 1 + e by omega]
set_option maxRecDepth 100000 in
theorem rem3_zero {L b0 : Nat} : rem3 k d ρ L r b0 q 0 = abv k d ρ L r b0 (vh (sg L r) (ln L r) q) := by
  unfold rem3 vh
  rw [Nat.sub_zero]
  induction sg L r with
  | zero => rfl
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.flatMap_append, abv_append]
    congr 1
    have e (l : List Nat) : abv k d ρ L r b0 ((65536 + s) :: l) = abv k d ρ L r b0 l := by
      unfold abv; exact congrArg List.length (List.filter_cons_of_neg (by simp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, List.flatMap_cons, List.flatMap_nil, List.append_nil, e]
theorem rem3_sum {L b0 : Nat} (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) : ((List.range 1024).map fun q => rem3 k d ρ L r b0 q 0).sum = num (ln L r) fun p => b0 < kb k d ρ L r p := by
  have h4 := sg_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have e (q : Nat) : rem3 k d ρ L r b0 q 0 = ((vh (sg L r) (ln L r) q).filter fun p => p < 65536 ∧ b0 < kb k d ρ L r p).length := by rw [rem3_zero]; unfold abv; rfl
  simp only [e]
  exact num_vh h4 (by omega) _

include h hρ
theorem Free.lps' {M : Mem} {N F L b0 : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb : b0 < 1024) (hM : S3 k d h hρ L r M) (hN : N ≤ 65536) :
    ∀ (F' i : Nat), i < sg L r → Free (eb h hρ r q) M (Ixs k d h hρ L r) (fun _ => True) (fun _ => True) (wd (blk h hρ r) 128) N (rem3 k d ρ L r b0 q i) (TopK.lps k d h hρ r q F F' L b0 i) := by
  intro F'
  induction F' with
  | zero => intro i _; exact (show Free (eb h hρ r q) M (Ixs k d h hρ L r) (fun _ => True) (fun _ => True) (wd (blk h hρ r) 128) N (rem3 k d ρ L r b0 q i) .more from trivial)
  | succ F' ih =>
    intro i hi
    have hX : Free (eb h hρ r q) M (Ixs k d h hρ L r) (fun _ => True) (fun _ => True) (wd (blk h hρ r) 128) N (rem3 k d ρ L r b0 q (i + 1)) (if i + 1 = sg L r then T2686 (t := tb h hρ r q) F (st L r) else TopK.lps k d h hρ r q F F' L b0 (i + 1)) := by
      split
      · exact .inl rfl
      · exact ih (i + 1) (by omega)
    rw [lps_eq h hρ hr hq hL2 hb hi, rem3_step hi]
    generalize (if i + 1 = sg L r then T2686 (t := tb h hρ r q) F (st L r) else TopK.lps k d h hρ r q F F' L b0 (i + 1)) = X at *
    exact Free.tau' (Free.sv' (b0 := b0) h hρ hr hq hL2 hM hN hi hX 8 0 rfl)

/-- The turn's log: `N` bounds the first counter's tickets. -/
noncomputable def gs (k : KLaunch) (d : KDecoded) (ρ c L r b0 N p y : Nat) : List Eff :=
  if 65536 ≤ p then [] else if b0 < kb k d ρ L r p then [.tick (wd c 128) (.alu (.add 32)) 1 y, .put (wd c (148096 + 4 * ff N y)) p]
  else if kb k d ρ L r p = b0 then .tick (wd c 256) (.alu (.add 32)) 1 y :: if y < 2048 then [.put (wd c (528 + 8 * y)) p, .put (wd c (532 + 8 * y)) (sv3 (p % 2) (pw k d ρ L r (p / 2)))] else [] else []

theorem Lw.turn3 {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L b0 N p n : Nat} {es : List Eff} {Y : Tree} (hr : r < 8) (hN : N ≤ 2080) (hp : p < 65536) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0)
    (hY : ∀ y < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ gs k d ρ (blk h hρ r) L r b0 N p y) Y) :
    Lw (eb h hρ r) M rd q Q (n + 2) es (sTc k d h hρ r q N b0 (kb k d ρ L r p) p (sv3 (p % 2) (pw k d ρ L r (p / 2))) Y) := by
  have hgs (y : Nat) : gs k d ρ (blk h hρ r) L r b0 N p y = if b0 < kb k d ρ L r p then [.tick (wd (blk h hρ r) 128) (.alu (.add 32)) 1 y, .put (wd (blk h hρ r) (148096 + 4 * ff N y)) p]
      else if kb k d ρ L r p = b0 then .tick (wd (blk h hρ r) 256) (.alu (.add 32)) 1 y :: if y < 2048 then [.put (wd (blk h hρ r) (528 + 8 * y)) p, .put (wd (blk h hρ r) (532 + 8 * y)) (sv3 (p % 2) (pw k d ρ L r (p / 2)))] else [] else [] := by unfold gs; rw [ite_eq_right (by omega)]
  have hv : sv3 (p % 2) (pw k d ρ L r (p / 2)) < 2 ^ 32 := by
    unfold sv3; split
    · rw [a_shl]; exact Nat.mod_lt _ (by decide)
    · exact and_lt32 _ _
  unfold sTc
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    refine Lw.atomR h hρ (n := n + 1) (o := 128) (by omega) (by omega) (by omega) ⟨0, by decide, h1⟩ fun y hy => ?_
    have hf : (bendA (eb h hρ r q) (wd (blk h hρ r) 128) N (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1280 + 128) 1) [y]).getD 0 0 = ff N y := by
      unfold bendA ff
      by_cases hyN : y < N
      · rw [ite_eq_left hyN]; simp only
        rw [ite_eq_right fun h' => by obtain ⟨_, y', e, h'⟩ := h'; cases e; exact h' hyN]; rfl
      · rw [ite_eq_right hyN]; simp only
        rw [ite_eq_left ⟨byt h hρ (o := 128) (by omega) (by omega) (by omega), y, rfl, hyN⟩]; rfl
    have hff : ff N y < 2080 := by unfold ff; split <;> omega
    rw [hf, (sT_adr h hρ (q := q) hr (show ff N y < 65536 by omega)).1]
    refine Lw.stR h hρ (n := n) (o := 148096 + 4 * ff N y) rfl (by simp <;> omega) (by simp) (by simp <;> omega) ?_
    have := hY y hy
    rw [hgs, ite_eq_left (by omega)] at this
    simpa [show List.range 1 = [0] from rfl, Nat.mod_eq_of_lt (show p < 4294967296 by omega)] using this
  · have hc := ind_ne.1 hc
    refine Lw.br' (fun hc2 => ?_) fun hc2 => ?_
    · have hc2 := not_not.1 (ind_eq.1 hc2)
      refine Lw.atomR h hρ (n := n + 1) (o := 256) (by omega) (by omega) (by omega) ⟨0, by decide, h2⟩ fun y hy => ?_
      have := hY y hy
      rw [hgs, ite_eq_right (by omega), ite_eq_left hc2] at this
      rw [List.getD_cons_zero]
      refine Lw.br' (fun hy2 => ?_) fun hy2 => ?_
      · have hy2 := ind_eq.1 ((a_gtu y 2047).symm.trans hy2)
        have hy3 : y < 2048 := by omega
        rw [(sT_adr h hρ (q := q) hr (show y < 65536 by omega)).2]
        refine Lw.stR h hρ (n := n) (o := 528 + 8 * y) rfl (by simp <;> omega) (by simp) (by simp <;> omega) ?_
        rw [ite_eq_left hy3] at this
        have e : 528 + 8 * y + 4 = 532 + 8 * y := by omega
        simpa [show List.range 2 = [0, 1] from rfl, Nat.mod_eq_of_lt (show p < 4294967296 by omega), Nat.mod_eq_of_lt hv, e, Nat.mod_eq_of_lt (show sv3 (p % 2) (pw k d ρ L r (p / 2)) < 4294967296 from hv)] using this
      · have hy2 := ind_ne.1 (by rw [← a_gtu y 2047]; exact hy2)
        rw [ite_eq_right (by omega)] at this
        exact this.mono (by omega)
    · have hc2 := ind_ne.1 hc2
      have := hY 0 (by decide)
      rw [hgs, ite_eq_right (by omega), ite_eq_right hc2, List.append_nil] at this
      exact this.mono (by omega)

/-- The loop's run. -/
theorem Lw.lps {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L F b0 N n0 : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb : b0 < 1024) (hN : N ≤ 2080) (hM : S3 k d h hρ L r M) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0)
    (hrd : ∀ l, Ixs k d h hρ L r l → rd q l) (hX : ∀ es, Vs (gs k d ρ (blk h hρ r) L r b0 N) (vh (sg L r) (ln L r) q) es → Lw (eb h hρ r) M rd q Q n0 es (cap (eb h hρ r q) (wd (blk h hρ r) 128) N (T2686 (t := tb h hρ r q) F (TopK.st L r)))) :
    ∀ (m i : Nat) (l : List Nat) (es : List Eff) (F' : Nat), i + (m + 1) = sg L r → m + 1 ≤ F' → Vs (gs k d ρ (blk h hρ r) L r b0 N) l es → l = vh i (ln L r) q →
      Lw (eb h hρ r) M rd q Q (n0 + 73 * (m + 1)) es (cap (eb h hρ r q) (wd (blk h hρ r) 128) N (TopK.lps k d h hρ r q F F' L b0 i)) := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  -- the log keeps off the staged scores
  have hoff (p' y : Nat) : ∀ x ∈ gs k d ρ (blk h hρ r) L r b0 N p' y, ∀ l' ∈ x.locs, ¬Ixs k d h hρ L r l' := by
    intro x hx l' hl' ⟨p, hp, j, hj, e⟩
    have hff : ff N y < 2080 := by unfold ff; split <;> omega
    have no {o : Nat} (ho : o + 4 ≤ 17024 ∨ 148096 ≤ o) (hw : l' ∈ wd (blk h hρ r) o) : False := by obtain ⟨_, _, e'⟩ := wd_mem.1 hw; rw [e] at e'; have := sr_inj e'; omega
    unfold gs at hx
    split at hx
    · cases hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact no (.inl (by omega)) hl'
      · exact no (.inr (by omega)) hl'
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact no (.inl (by omega)) hl'
      split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact no (.inl (by omega)) hl'
        · exact no (.inl (by omega)) hl'
      · cases hx
    · cases hx
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro i l es F' hm hF hs hl
    obtain ⟨F', rfl⟩ : ∃ F'', F' = F'' + 1 := ⟨F' - 1, by omega⟩
    rw [lps_eq h hρ hr hq hL2 hb (by omega)]
    have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
    have hn1 : 65536 + i ∉ l := by rw [hl]; intro hh; obtain ⟨_, _, hh | ⟨hh, _⟩⟩ := vh_mem.1 hh <;> omega
    have s1 := hs.step (x := 0) hn1 (by decide)
    have hg0 : gs k d ρ (blk h hρ r) L r b0 N (65536 + i) 0 = [] := by unfold gs; rw [ite_eq_left (by omega)]
    rw [hg0, List.append_nil] at s1
    have hvh : vh (i + 1) (ln L r) q = l ++ [65536 + i] ++ st3 (ln L r) i q 0 := by rw [hl]; unfold vh; rw [List.range_succ, List.flatMap_append]; simp
    have hnot : ∀ p ∈ l ++ [65536 + i], p ∉ st3 (ln L r) i q 0 := fun p hp h3 => by
      obtain ⟨h5, _, _, _, _, h6⟩ := st3_mem.1 h3
      rcases List.mem_append.1 hp with hp | hp
      · rw [hl] at hp
        obtain ⟨_, _, h7 | ⟨_, _, _, _, _, h7⟩⟩ := vh_mem.1 hp <;> omega
      · have := List.mem_singleton.1 hp; omega
    obtain ⟨MM, hMM⟩ : ∃ MM, sg L r = i + MM + 1 := ⟨sg L r - i - 1, by omega⟩
    refine Lw.mono (n := n0 + 73 * MM + 72 + 1) ?_ (by omega)
    refine .tau ?_
    change Lw _ _ _ _ _ _ _ (cap _ _ _ (v8G _ _ _ _ _ 8 0))
    rw [cap_v8]
    have a1 : ∀ es p y', p < ln L r → (∀ x ∈ es, ∀ l' ∈ x.locs, ¬Ixs k d h hρ L r l') → ∀ x ∈ es ++ gs k d ρ (blk h hρ r) L r b0 N p y', ∀ l' ∈ x.locs, ¬Ixs k d h hρ L r l' := fun es p y' _ hP y hy => (List.mem_append.1 hy).elim (hP y) (hoff p y' y)
    have a2 : ∀ es, (∀ x ∈ es, ∀ l' ∈ x.locs, ¬Ixs k d h hρ L r l') → ∀ j < 8, 2 * q + 2048 * j < lm L r i → M.word (polled es) (wd (blk h hρ r) (17024 + 32768 * i + 4096 * j + 4 * q)) = some (pw k d ρ L r (8192 * i + 1024 * j + q)) ∧ ∀ l ∈ wd (blk h hρ r) (17024 + 32768 * i + 4096 * j + 4 * q), rd q l ∧ ∀ x ∈ es, l ∉ x.locs := fun es hP j hj hjm => by
      obtain ⟨g1, g2⟩ := staged3 h hρ (ps := polled es) hM (a := 8192 * i + 1024 * j + q) (by omega)
      rw [show 17024 + 4 * (8192 * i + 1024 * j + q) = 17024 + 32768 * i + 4096 * j + 4 * q by omega] at g1 g2
      exact ⟨g1, fun l hl => ⟨hrd l (g2 l hl), fun x hx h' => hP x hx l h' (g2 l hl)⟩⟩
    have a3 : ∀ e < 2, ∀ j < 8, 16384 * i + 2048 * j + 2 * q + e < ln L r → ∀ n' es X, (∀ x ∈ es, ∀ l' ∈ x.locs, ¬Ixs k d h hρ L r l') → (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n' (es ++ gs k d ρ (blk h hρ r) L r b0 N (16384 * i + 2048 * j + 2 * q + e) x) X) →
        Lw (eb h hρ r) M rd q Q (n' + 2) es (sEc k d h hρ r q N b0 (16384 * i) e j (pw k d ρ L r (8192 * i + 1024 * j + q)) (kyz (pw k d ρ L r (8192 * i + 1024 * j + q))) X) := fun e he j hj hp n' es X _ hX => by
      have := Lw.turn3 h hρ (p := 16384 * i + 2048 * j + 2 * q + e) hr hN (by omega) h1 h2 hX
      have e1 : (16384 * i + 2048 * j + 2 * q + e) % 2 = e := by omega
      have e2 : (16384 * i + 2048 * j + 2 * q + e) / 2 = 8192 * i + 1024 * j + q := by omega
      unfold kb at this
      rw [e1, e2] at this
      exact this
    have a4 : ∀ x ∈ es, ∀ l' ∈ x.locs, ¬Ixs k d h hρ L r l' := by
      obtain ⟨y, _, e⟩ := hs
      intro x hx
      rw [e] at hx
      obtain ⟨p', _, hx⟩ := List.mem_flatMap.1 hx
      exact hoff _ _ x hx
    have hv {X : Tree} {n0' : Nat} := Lw.v8 h hρ (X := X) (n0 := n0') (M := M) (rd := rd) (Q := Q) (r := r) (q := q) (E := sEc k d h hρ r q N b0 (16384 * i)) (g := gs k d ρ (blk h hρ r) L r b0 N) (Pd := fun es => ∀ x ∈ es, ∀ l' ∈ x.locs, ¬Ixs k d h hρ L r l') (L := L) (n := ln L r) (i := i) (m := lm L r i) (c0 := 2) hq (by omega) rfl rfl a1 a2 a3
    first
      | (refine (hv (n0' := n0) 8 0 _ _ rfl a4 s1 hnot fun es' hP' hs' => ?_).mono (by omega)
         rw [ite_eq_left (by omega)]
         rw [← hvh, show i + 1 = sg L r by omega] at hs'
         exact hX es' hs')
      | (refine (hv (n0' := n0 + 73 * (m + 1)) 8 0 _ _ rfl a4 s1 hnot fun es' hP' hs' => ?_).mono (by omega)
         rw [ite_eq_right (by omega)]
         rw [← hvh] at hs'
         exact ih (i + 1) _ es' F' (by omega) (by omega) hs' rfl)
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Lw.lps
