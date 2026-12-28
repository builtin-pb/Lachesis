import Kernels.TopK.R8

/-! # The listed way, back to the staged scores where some block's lists are not whole -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- The `and` of the eight blocks' words, as the first thread takes it. -/
def a8 (f : Nat → Nat) : Nat := AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [f 0, f 1], f 2], f 3], f 4], f 5], f 6], f 7], 1]
omit [Behind] in
theorem a8_zero {f : Nat → Nat} (h : ∃ j < 8, f j = 0) : a8 f = 0 := by
  obtain ⟨j, hj, e⟩ := h
  unfold a8
  simp only [a_and]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals simp [e]
omit [Behind] in
theorem an8_eq {w : Nat} {X : Tree} : an8 w X = (.act (.ld (.sp .shared) 4 1 (w + (1064 + 4 * 0))) fun a => .act (.ld (.sp .shared) 4 1 (w + (1064 + 4 * 1))) fun a1 => .act (.ld (.sp .shared) 4 1 (w + (1064 + 4 * 2))) fun a2 => .act (.ld (.sp .shared) 4 1 (w + (1064 + 4 * 3))) fun a3 => .act (.ld (.sp .shared) 4 1 (w + (1064 + 4 * 4))) fun a4 => .act (.ld (.sp .shared) 4 1 (w + (1064 + 4 * 5))) fun a5 => .act (.ld (.sp .shared) 4 1 (w + (1064 + 4 * 6))) fun a6 => .act (.ld (.sp .shared) 4 1 (w + (1064 + 4 * 7))) fun a7 => .act (.st (.sp .shared) 4 (w + (1096 + 0)) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [a.getD 0 0, a1.getD 0 0], a2.getD 0 0], a3.getD 0 0], a4.getD 0 0], a5.getD 0 0], a6.getD 0 0], a7.getD 0 0], 1]]) fun _ => X) := rfl
omit [Behind] in
theorem a8_lt {f : Nat → Nat} : a8 f < 2 ^ 32 := by unfold a8; rw [a_and]; exact Nat.mod_lt _ (by decide)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r : Nat}
include h hρ

/-- **The step after the cluster has learnt that some block's lists are not whole**: its two phases to the cleared counters, and on through the staged scores. -/
theorem Cta.wayback {L F B N b pv rm : Nat} {f : Nat → Nat} {cf : Nat → LsP} (hF : 4 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : S3 k d h hρ L r M) (hf : ∀ j < 8, HoldsV M (blk h hρ r) nmR (4 * j) (f j) ∧ f j < 2 ^ 32) (h0 : ∃ j < 8, f j = 0) (hpv : pv < 2 ^ 32) (hrm : rm ≤ 2048)
    (hN : num (ln L r) (fun p => pv < ek (val k d ρ L (st L r + p))) ≤ 2047) (hc : ∀ q < 1024, (cf q).s = st L r ∧ (cf q).rm = rm ∧ (cf q).pv = pv)
    {rdU O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hOw : ∀ o, 32 ≤ o → O (sr (blk h hρ r) o) ∧ rdU (sr (blk h hρ r) o)) (hOk : ∀ R < 8, ∀ l ∈ wv (blk h hρ R) nmK (4 * r), O l) (hOo : ∀ l ∈ wv (blk h hρ r) nmO 0, O l ∧ rdU l) (hrR : ∀ j < 8, ∀ l ∈ wv (blk h hρ r) nmR (4 * j), rdU l)
    (hT : ∀ q < 1024, Ts q = ((ls0 (tb h hρ r q) F (ln L r) (sg L r) (cf q)).next []).next [])
    (fin : ∀ M' Ts', (∀ l, O l → (M' l).plain) → Sn k d h hρ L r pv rm M' →
      (∀ q < 1024, Ts' q = T15759 (t := tb h hρ r q) F (st L r) rm (num (ln L r) fun p => pv < ek (val k d ρ L (st L r + p))) (min (num (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv) rm)) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 348) Fin (N + 4) b M Ts := by
  have nn := namesK
  simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  have hbr {q : Nat} : (ls1 (tb h hρ r q) F (ln L r) (sg L r) (cf q)).rests ∧ (ls1 (tb h hρ r q) F (ln L r) (sg L r) (cf q)).halts := by obtain ⟨K, e⟩ := ls1_bar (t := tb h hρ r q) F (ln L r) (sg L r) (cf q); rw [e]; exact ⟨rfl, rfl⟩
  have hne0 {q : Nat} (hq : q < 1024) : (AluOp.setp Cmp.ne 32 false).apply [q, 0] = ind (¬q = 0) := by rw [a_ne]; exact ind_iff (by omega)
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wv (blk h hρ r) nmO 0) (a8 f)] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ e = .put (wv (blk h hρ r) nmO 0) (a8 f) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  -- the first thread takes the flags' `and`
  refine Cta.fixed (Z := fun q => ls1 (tb h hρ r q) F (ln L r) (sg L r) (cf q)) (lg := lg) (B := B + 347) (fun q l => q = 0 ∧ l ∈ wv (blk h hρ r) nmO 0) hO (fun _ h => by cases h) (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hbr.2) (fun q hq => ?_) (fun q hq => ?_) fun M1 hp1 hs1 hput1 T1 hT1 => .inr ⟨⟨7923, fun q hq => by rw [hT1 q hq]; exact ls1_bar _ _ _ _⟩, fun T2 hT2 => ?_⟩
  · obtain ⟨_, rfl⟩ := mem hx; exact ⟨_, _, rfl, wv_nodup, fun l hl => (hOo l hl).1⟩
  · obtain ⟨_, rfl⟩ := mem hx; obtain ⟨_, rfl⟩ := mem hy; exact .inr ⟨rfl, rfl⟩
  · rw [hT q hq, ls0_next, show v2 k (tb h hρ r q) = q from th_val h hq, hne0 hq]
    have hX : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q = 0 ∧ l ∈ wv (blk h hρ r) nmO 0) (fun _ => False) [] (0 + 1024 * 0) 0 (ls1 (tb h hρ r q) F (ln L r) (sg L r) (cf q)) := by obtain ⟨K, e⟩ := ls1_bar (t := tb h hρ r q) F (ln L r) (sg L r) (cf q); rw [e]; exact .inl rfl
    refine Free.br' (fun hc => ?_) fun _ => hX
    have hz := not_not.1 (ind_eq.1 hc)
    unfold an8
    exact Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.ldA fun _ => Free.st' (st_v h hρ (fun h1 h2 h3 => shLoc_O h1 h2 h3) (by omega) (by omega) fun l hl => ⟨hz, hl⟩) fun _ => hX
  · rw [hT q hq, ls0_next, show v2 k (tb h hρ r q) = q from th_val h hq, hne0 hq]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hz := not_not.1 (ind_eq.1 hc)
      have rd {j : Nat} (hj : j < 8) : ∀ l ∈ wv (blk h hρ r) nmR (4 * j), (rdU l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q → ¬(t' = 0 ∧ l ∈ wv (blk h hρ r) nmO 0)) ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs := fun l hl =>
        ⟨⟨hrR j hj l hl, (fun h => by cases h), id, by simp, fun t' _ _ h' => by obtain ⟨_, _, e1⟩ := wv_mem.1 hl; obtain ⟨_, _, e2⟩ := wv_mem.1 h'.2; rw [e1] at e2; simp only [Loc.byte.injEq] at e2; exact nn.2.2.2.1.1 e2.1⟩, by simp⟩
      have ld (j : Nat) (hj : j < 8) {n : Nat} {Q : List Eff → Tree → Prop} {K : List Nat → Tree} (hK : Lw (eb h hρ r) M (fun t l => rdU l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬(t' = 0 ∧ l ∈ wv (blk h hρ r) nmO 0)) q Q n [] (K [f j])) :
          Lw (eb h hρ r) M (fun t l => rdU l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬(t' = 0 ∧ l ∈ wv (blk h hρ r) nmO 0)) q Q (n + 1) [] (.act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + (1064 + 4 * j))) K) :=
        Lw.ldV h hρ (sz := 32) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) (by omega) (by omega) (hf j hj) (rd hj) hK
      rw [an8_eq]
      refine Lw.mono (n := 9) ?_ (by omega)
      refine ld 0 (n := 8) (by omega) ?_
      refine ld 1 (n := 7) (by omega) ?_
      refine ld 2 (n := 6) (by omega) ?_
      refine ld 3 (n := 5) (by omega) ?_
      refine ld 4 (n := 4) (by omega) ?_
      refine ld 5 (n := 3) (by omega) ?_
      refine ld 6 (n := 2) (by omega) ?_
      refine ld 7 (n := 1) (by omega) ?_
      beta_reduce
      simp only [List.getD_cons_zero]
      refine Lw.stV h hρ (n := 0) (a := 1096) (o := 0) (sz := 4) (fun h1 h2 h3 => shLoc_O h1 h2 h3) (by omega) (by omega) (by omega) a8_lt (.stop ⟨?_, rfl⟩ hbr.1)
      simp only [lg]; rw [ite_eq_left hz]; rfl
    · exact .stop ⟨by simp only [lg]; rw [ite_eq_right (ind_ne.1 hc)], rfl⟩ hbr.1
  have hV : HoldsV M1 (blk h hρ r) nmO 0 0 := fun j hj => (hput1 0 (by omega) (wv (blk h hρ r) nmO 0) (a8 f) (by simp only [lg]; exact .head _) j _ (by simp [wv, hj])).trans (by rw [a8_zero h0])
  have hsr1 (o : Nat) : M1 (sr (blk h hρ r) o) = M (sr (blk h hρ r) o) := hs1 _ fun q hq x hx hl => by
    obtain ⟨_, rfl⟩ := mem hx
    obtain ⟨_, _, e⟩ := wv_mem.1 hl; simp only [sr, Loc.byte.injEq] at e; exact nn.2.2.2.2.1.2.2.2.2.1 e.1.symm
  -- the counters are cleared
  let Z (q : Nat) : Tree := T15299 (t := tb h hρ r q) F (st L r) (ln L r) rm (sg L r) pv
  have hZ {q : Nat} : ∃ K, Z q = .act (.bar 8432) K := T15299_bar
  have hZr {q : Nat} : (Z q).rests ∧ (Z q).halts := by obtain ⟨K, e⟩ := hZ (q := q); rw [e]; exact ⟨rfl, rfl⟩
  have hn2 {q : Nat} (hq : q < 1024) : T2 q = .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + (1096 + 0))) fun a => br ((AluOp.setp Cmp.eq 32 false).apply [a.getD 0 0, 0]) (TopK.cl2 (win k (tb h hρ r q)) q (ls2 (tb h hρ r q) F (cf q))) (TopK.cl2 (win k (tb h hρ r q)) q (Z q)) := by
    obtain ⟨c1, c3, c4⟩ := hc q hq
    rw [hT2 q hq, hT1 q hq, ls1_next, c1, c3, c4, T15295_z, show v2 k (tb h hρ r q) = q from th_val h hq]; rfl
  refine Cta.fixed (Z := Z) (lg := z2 (blk h hρ r)) (B := B + 347) (fun q l => q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) hp1 (fun _ h => by cases h) (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hZr.2) (fun q hq => ?_) (fun q hq => ?_) fun M3 hp3 hs3 hput3 T3 hT3 => .inr ⟨⟨8432, fun q hq => by rw [hT3 q hq]; exact hZ⟩, fun T4 hT4 => ?_⟩
  · obtain ⟨_, o, ho, rfl⟩ := z2_mem hx
    exact ⟨_, _, rfl, wd_nodup, fun l hl => by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact (hOw _ (by omega)).1⟩
  · obtain ⟨_, o, ho, rfl⟩ := z2_mem hx; obtain ⟨_, o', ho', rfl⟩ := z2_mem hy
    by_cases e : o = o'
    · rw [e]; exact .inr ⟨rfl, rfl⟩
    · exact .inl (wd_disj (by omega))
  · rw [hn2 hq]
    refine Free.ldA fun a => Free.br' (fun _ => ?_) fun _ => ?_
    · exact Free.cl2 h hρ hq (fun hz l hl => ⟨hz, hl⟩) (by obtain ⟨K, e⟩ := ls2_bar (t := tb h hρ r q) F (cf q); rw [e]; exact .inl rfl)
    · exact Free.cl2 h hρ hq (fun hz l hl => ⟨hz, hl⟩) (by obtain ⟨K, e⟩ := hZ (q := q); rw [e]; exact .inl rfl)
  · rw [hn2 hq]
    have hoff : ∀ l ∈ wv (blk h hρ r) nmO 0, ¬(l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256) := fun l hl h' => by
      obtain ⟨_, _, e1⟩ := wv_mem.1 hl
      rcases h' with h' | h' <;> (obtain ⟨_, _, e2⟩ := wd_mem.1 h'; rw [e1] at e2; simp only [sr, Loc.byte.injEq] at e2; exact nn.2.2.2.2.1.2.2.2.2.1 e2.1)
    refine Lw.mono (n := 3) (Lw.ldV h hρ (n := 2) (sz := 4) (fun h1 h2 h3 => shLoc_O h1 h2 h3) (by omega) (by omega) (by omega) ⟨hV, by omega⟩ (fun l hl => ⟨⟨(hOo l hl).2, (fun h => by cases h), id, by simp, fun t' _ _ h' => hoff l hl h'.2⟩, by simp⟩) ?_) (by omega)
    beta_reduce
    rw [List.getD_cons_zero, br_pos (by decide +kernel)]
    exact Lw.cl2 h hρ hq (n := 0) (.stop ⟨rfl, rfl⟩ hZr.1)
  have hz3 {o : Nat} (ho : o = 128 ∨ o = 256) : Holds4 M3 (blk h hρ r) o 0 := fun j hj => hput3 0 (by omega) (wd (blk h hρ r) o) 0 (by rcases ho with rfl | rfl <;> simp [z2]) j _ (by simp [wd, hj])
  have hk3 {l : Loc} (h1 : l ∉ wd (blk h hρ r) 128) (h2 : l ∉ wd (blk h hρ r) 256) : M3 l = M1 l := hs3 l fun q hq y hy hl => by
    obtain ⟨_, o, ho, rfl⟩ := z2_mem hy
    rcases ho with rfl | rfl
    · exact h1 hl
    · exact h2 hl
  have hS1 : S3 k d h hρ L r M3 := by
    have hne {l : Loc} (hl : ∀ o, l ≠ sr (blk h hρ r) o) : l ∉ wd (blk h hρ r) 128 ∧ l ∉ wd (blk h hρ r) 256 := ⟨fun h' => by obtain ⟨_, _, e⟩ := wd_mem.1 h'; exact hl _ e, fun h' => by obtain ⟨_, _, e⟩ := wd_mem.1 h'; exact hl _ e⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun p hp j hj => ?_⟩
    · obtain ⟨g1, g2⟩ := hne fun o e => not_given h (ρ := ρ) (.inl ⟨_, _, _, e⟩) hl
      rw [hk3 g1 g2, hs1 l fun q hq x hx h' => ?_]
      · exact hM.given l hl
      · obtain ⟨_, rfl⟩ := mem hx; obtain ⟨_, _, e⟩ := wv_mem.1 h'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, e⟩) hl
    · by_cases g1 : l ∈ wd (blk h hρ r) 128
      · obtain ⟨j, hj, rfl⟩ := wd_mem.1 g1; rw [hz3 (.inl rfl) j hj]; trivial
      by_cases g2 : l ∈ wd (blk h hρ r) 256
      · obtain ⟨j, hj, rfl⟩ := wd_mem.1 g2; rw [hz3 (.inr rfl) j hj]; trivial
      rw [hk3 g1 g2]
      by_cases g3 : l ∈ wv (blk h hρ r) nmO 0
      · exact hp1 l (hOo l g3).1
      · rw [hs1 l fun q hq x hx h' => by obtain ⟨_, rfl⟩ := mem hx; exact g3 h']; exact hM.plain l hl
    · rw [hk3 (fun h' => ?_) fun h' => ?_, hsr1]
      · exact hM.score p hp j hj
      · obtain ⟨_, _, e⟩ := wd_mem.1 h'; have := sr_inj e; omega
      · obtain ⟨_, _, e⟩ := wd_mem.1 h'; have := sr_inj e; omega
  exact Cta.tail409 h hρ (B := B) (N := N) hF hr hL2 hS1 (hz3 (.inl rfl)) (hz3 (.inr rfl)) hpv hrm hN hp3 hOw hOk (fun q hq => by rw [hT4 q hq, hT3 q hq]) fun M5 T5 hp5 _ hS5 hT5 => fin M5 T5 hp5 hS5 hT5
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.wayback
