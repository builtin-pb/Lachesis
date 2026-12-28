import Kernels.TopK.H3

/-! # The scatter's phase: every ticket has a place of its own -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- A block holds no more scores above the bin at the margin than the row, so fewer than 2,048. -/
theorem above_lt {ρ L r b0 : Nat} (hr : r < 8) (hL : 16384 < L) (hb : b0 < 1024) (hbin : IsBin3 k d ρ L b0) : (num (ln L r) fun p => b0 < kb k d ρ L r p) ≤ 2047 := by
  have h1 := hbin.1
  have h2 := cs3_all (k := k) (d := d) (ρ := ρ) hL
  have h3 := cs3_hb (k := k) (d := d) (ρ := ρ) (L := L) (n := 1024)
  have h4 := cs3_hb (k := k) (d := d) (ρ := ρ) (L := L) (n := b0 + 1)
  simp only [range8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h3 h4
  rw [h2] at h3
  have hs (R : Nat) : num (ln L R) (fun p => kb k d ρ L R p < 1024) = num (ln L R) (fun p => kb k d ρ L R p < b0 + 1) + num (ln L R) fun p => b0 < kb k d ρ L R p :=
    num_add (fun p => by have := kb_lt (k := k) (d := d) (ρ := ρ) (L := L) (r := R) (p := p); omega) fun p => by omega
  have a0 := hs 0; have a1 := hs 1; have a2 := hs 2; have a3 := hs 3; have a4 := hs 4; have a5 := hs 5; have a6 := hs 6; have a7 := hs 7
  interval_cases r <;> omega

theorem gs_mem {ρ c L r b0 N p y : Nat} {e : Eff} (he : e ∈ gs k d ρ c L r b0 N p y) : p < 65536 ∧ ((b0 < kb k d ρ L r p ∧ (e = .tick (wd c 128) (.alu (.add 32)) 1 y ∨ e = .put (wd c (148096 + 4 * ff N y)) p)) ∨
    (kb k d ρ L r p = b0 ∧ (e = .tick (wd c 256) (.alu (.add 32)) 1 y ∨ y < 2048 ∧ (e = .put (wd c (528 + 8 * y)) p ∨ e = .put (wd c (532 + 8 * y)) (sv3 (p % 2) (pw k d ρ L r (p / 2))))))) := by
  unfold gs at he
  split at he
  · cases he
  refine ⟨by omega, ?_⟩
  split at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact .inl ⟨‹_›, he⟩
  split at he
  · refine .inr ⟨‹_›, ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl rfl
    split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact .inr ⟨‹_›, he⟩
    · cases he
  · cases he

/-- The atomics on the first counter, and on the second. -/
theorem ticks_gs {ρ c L r b0 N : Nat} {y : Nat → Nat} : ∀ {l : List Nat}, ticksAt (wd c 128) (l.flatMap fun p => gs k d ρ c L r b0 N p (y p)) = (l.filter fun p => p < 65536 ∧ b0 < kb k d ρ L r p).map (fun p => (.alu (.add 32), 1, y p)) ∧
    ticksAt (wd c 256) (l.flatMap fun p => gs k d ρ c L r b0 N p (y p)) = (l.filter fun p => p < 65536 ∧ kb k d ρ L r p = b0).map fun p => (.alu (.add 32), 1, y p)
  | [] => ⟨rfl, rfl⟩
  | p :: l => by
    classical
    obtain ⟨i1, i2⟩ := ticks_gs (ρ := ρ) (c := c) (L := L) (r := r) (b0 := b0) (N := N) (y := y) (l := l)
    have e (o : Nat) : ticksAt (wd c o) ((p :: l).flatMap fun p => gs k d ρ c L r b0 N p (y p)) = ticksAt (wd c o) (gs k d ρ c L r b0 N p (y p)) ++ ticksAt (wd c o) (l.flatMap fun p => gs k d ρ c L r b0 N p (y p)) := by
      rw [List.flatMap_cons]; unfold ticksAt; exact List.filterMap_append
    have n1 : wd c 256 ≠ wd c 128 := fun h => by have := wd_inj h; omega
    have n2 : wd c 128 ≠ wd c 256 := fun h => by have := wd_inj h; omega
    rw [e, e, i1, i2]
    by_cases hp : 65536 ≤ p
    · have : gs k d ρ c L r b0 N p (y p) = [] := by unfold gs; rw [ite_eq_left hp]
      rw [this, List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega)]; exact ⟨rfl, rfl⟩
    by_cases h1 : b0 < kb k d ρ L r p
    · have : gs k d ρ c L r b0 N p (y p) = [.tick (wd c 128) (.alu (.add 32)) 1 (y p), .put (wd c (148096 + 4 * ff N (y p))) p] := by unfold gs; rw [ite_eq_right hp, ite_eq_left h1]
      rw [this, List.filter_cons_of_pos (by simp [h1]; omega), List.filter_cons_of_neg (by simp; omega)]
      constructor <;> simp [ticksAt, n2]
    by_cases h2 : kb k d ρ L r p = b0
    · rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_pos (by simp [h2]; omega)]
      by_cases hy : y p < 2048
      · have : gs k d ρ c L r b0 N p (y p) = [.tick (wd c 256) (.alu (.add 32)) 1 (y p), .put (wd c (528 + 8 * y p)) p, .put (wd c (532 + 8 * y p)) (sv3 (p % 2) (pw k d ρ L r (p / 2)))] := by unfold gs; rw [ite_eq_right hp, ite_eq_right h1, ite_eq_left h2, ite_eq_left hy]
        rw [this]; constructor <;> simp [ticksAt, n1]
      · have : gs k d ρ c L r b0 N p (y p) = [.tick (wd c 256) (.alu (.add 32)) 1 (y p)] := by unfold gs; rw [ite_eq_right hp, ite_eq_right h1, ite_eq_left h2, ite_eq_right hy]
        rw [this]; constructor <;> simp [ticksAt, n1]
    · have : gs k d ρ c L r b0 N p (y p) = [] := by unfold gs; rw [ite_eq_right hp, ite_eq_right h1, ite_eq_right h2]
      rw [this, List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega)]; exact ⟨rfl, rfl⟩

/-- The turns that thread by thread fall to a property of the place. -/
def cS (s n : Nat) (P : Nat → Prop) [DecidablePred P] : Finset (Nat × Nat) := (Finset.range 1024 ×ˢ Finset.range 65536).filter fun a => a.2 ∈ (vh s n a.1).filter fun p => p < 65536 ∧ P p
omit [Behind] in
theorem cS_mem {s n : Nat} {P : Nat → Prop} [DecidablePred P] {q p : Nat} : (q, p) ∈ cS s n P ↔ q < 1024 ∧ p ∈ (vh s n q).filter fun p => p < 65536 ∧ P p := by
  unfold cS
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.mem_filter, decide_eq_true_eq]
  tauto
omit [Behind] in
theorem cS_card {s n : Nat} (hs : s ≤ 4) (hn : n ≤ 16384 * s) (P : Nat → Prop) [DecidablePred P] : (cS s n P).card = num n P := by
  rw [← num_vh hs hn P]
  let ℓ := (List.range 1024).flatMap fun q => ((vh s n q).filter fun p => p < 65536 ∧ P p).map fun p => (q, p)
  have hℓ : ℓ.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun q hq => ((vh_nodup (List.mem_range.1 hq) hs (by omega)).filter _).map fun a b h => (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp fun {a b} hab p h1 h2 => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, -, h3⟩ := List.mem_map.1 h2
    exact hab (Prod.mk.inj h3).1.symm
  have : cS s n P = ℓ.toFinset := by
    ext ⟨q, p⟩
    rw [cS_mem, List.mem_toFinset]
    simp [ℓ]
  rw [this, List.toFinset_card_of_nodup hℓ, List.length_flatMap]
  simp

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r : Nat}
include h hρ

/-- What the scatter leaves: how many are chosen and how many tie, and each chosen one's place, and each tie's place and bits, at the first places; no two alike. -/
structure Sc3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L r b0 : Nat) (M : Mem) : Prop extends S3 k d h hρ L r M where
  na : Holds4 M (blk h hρ r) 128 (num (ln L r) fun p => b0 < kb k d ρ L r p)
  ne : Holds4 M (blk h hρ r) 256 (num (ln L r) fun p => kb k d ρ L r p = b0)
  chosen : ∃ I : Nat → Nat, (∀ y < num (ln L r) (fun p => b0 < kb k d ρ L r p), I y < ln L r ∧ b0 < kb k d ρ L r (I y) ∧ Holds4 M (blk h hρ r) (148096 + 4 * y) (I y)) ∧
    ∀ y < num (ln L r) (fun p => b0 < kb k d ρ L r p), ∀ y' < num (ln L r) (fun p => b0 < kb k d ρ L r p), I y = I y' → y = y'
  tied : ∃ J : Nat → Nat, (∀ y < min (num (ln L r) fun p => kb k d ρ L r p = b0) 2048, J y < ln L r ∧ kb k d ρ L r (J y) = b0 ∧ Holds4 M (blk h hρ r) (528 + 8 * y) (J y) ∧ Holds4 M (blk h hρ r) (532 + 8 * y) (sv3 (J y % 2) (pw k d ρ L r (J y / 2)))) ∧
    ∀ y < min (num (ln L r) fun p => kb k d ρ L r p = b0) 2048, ∀ y' < min (num (ln L r) fun p => kb k d ρ L r p = b0) 2048, J y = J y' → y = y'

set_option maxRecDepth 100000 in
/-- Both counters' tickets are the first numbers, each once. -/
theorem scat3_tickets {L b0 N : Nat} {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hNe : (num (ln L r) fun p => b0 < kb k d ρ L r p) = N) (hM : Fd3 k d h hρ L r b0 M) (hf : Linear M es fin)
    (hes : ∀ q < 1024, Vs (gs k d ρ (blk h hρ r) L r b0 N) (vh (sg L r) (ln L r) q) (es q)) : ∃ Y : Nat → Nat → Nat, (∀ q < 1024, es q = (vh (sg L r) (ln L r) q).flatMap fun p => gs k d ρ (blk h hρ r) L r b0 N p (Y q p)) ∧
      ((∀ a ∈ cS (sg L r) (ln L r) (fun p => b0 < kb k d ρ L r p), Y a.1 a.2 < (cS (sg L r) (ln L r) fun p => b0 < kb k d ρ L r p).card) ∧ (∀ a ∈ cS (sg L r) (ln L r) (fun p => b0 < kb k d ρ L r p), ∀ a' ∈ cS (sg L r) (ln L r) (fun p => b0 < kb k d ρ L r p), Y a.1 a.2 = Y a'.1 a'.2 → a = a') ∧
        ∀ j < (cS (sg L r) (ln L r) fun p => b0 < kb k d ρ L r p).card, ∃ a ∈ cS (sg L r) (ln L r) (fun p => b0 < kb k d ρ L r p), Y a.1 a.2 = j) ∧
      (∀ a ∈ cS (sg L r) (ln L r) (fun p => kb k d ρ L r p = b0), Y a.1 a.2 < (cS (sg L r) (ln L r) fun p => kb k d ρ L r p = b0).card) ∧ (∀ a ∈ cS (sg L r) (ln L r) (fun p => kb k d ρ L r p = b0), ∀ a' ∈ cS (sg L r) (ln L r) (fun p => kb k d ρ L r p = b0), Y a.1 a.2 = Y a'.1 a'.2 → a = a') ∧
        ∀ j < (cS (sg L r) (ln L r) fun p => kb k d ρ L r p = b0).card, ∃ a ∈ cS (sg L r) (ln L r) (fun p => kb k d ρ L r p = b0), Y a.1 a.2 = j := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have : ∀ q, ∃ y : Nat → Nat, q < 1024 → es q = (vh (sg L r) (ln L r) q).flatMap fun p => gs k d ρ (blk h hρ r) L r b0 N p (y p) := fun q => by
    by_cases hq : q < 1024
    · obtain ⟨y, _, e⟩ := hes q hq; exact ⟨y, fun _ => e⟩
    · exact ⟨fun _ => 0, fun h => absurd h hq⟩
  choose Y hY using this
  have hnd (P : Nat → Prop) [DecidablePred P] (q : Nat) : ((fun q => if q < 1024 then (vh (sg L r) (ln L r) q).filter fun p => p < 65536 ∧ P p else []) q).Nodup := by
    beta_reduce; split
    · exact (vh_nodup ‹_› h4 hn).filter _
    · exact .nil
  have hC (P : Nat → Prop) [DecidablePred P] (q p : Nat) : (q, p) ∈ cS (sg L r) (ln L r) P ↔ q < 1024 ∧ p ∈ (fun q => if q < 1024 then (vh (sg L r) (ln L r) q).filter fun p => p < 65536 ∧ P p else []) q := by
    rw [cS_mem]; beta_reduce
    refine and_congr_right fun hq => ?_
    rw [ite_eq_left hq]
  have hc (P : Nat → Prop) [DecidablePred P] : (cS (sg L r) (ln L r) P).card < 2 ^ 32 := by rw [cS_card h4 (by omega)]; have := num_le (ln L r) P; omega
  refine ⟨Y, hY, ?_, ?_⟩
  · exact tickets hf hM.above _ Y (fun q => if q < 1024 then (vh (sg L r) (ln L r) q).filter fun p => p < 65536 ∧ b0 < kb k d ρ L r p else []) (fun q hq => by rw [hY q hq, ticks_gs.1, ite_eq_left hq]) (hnd _) (hC _) (hc _)
  · exact tickets hf hM.equal _ Y (fun q => if q < 1024 then (vh (sg L r) (ln L r) q).filter fun p => p < 65536 ∧ kb k d ρ L r p = b0 else []) (fun q hq => by rw [hY q hq, ticks_gs.2, ite_eq_left hq]) (hnd _) (hC _) (hc _)

set_option maxRecDepth 100000 in
/-- **No two of the scatter's stores are at one place**, but where they are one. -/
theorem scat3_agree {L b0 N : Nat} {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hNe : (num (ln L r) fun p => b0 < kb k d ρ L r p) = N) (hM : Fd3 k d h hρ L r b0 M) (hf : Linear M es fin)
    (hes : ∀ q < 1024, Vs (gs k d ρ (blk h hρ r) L r b0 N) (vh (sg L r) (ln L r) q) (es q)) : (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  obtain ⟨Y, hY, ⟨a1, a2, _⟩, b1, b2, _⟩ := scat3_tickets h hρ hL2 hNe hM hf hes
  rw [cS_card h4 (by omega), hNe] at a1
  have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y : Eff} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
    rw [hY q hq] at hx; rw [hY q' hq'] at hy
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨p', hp', hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨l1, gx⟩ := gs_mem hx; obtain ⟨l2, gy⟩ := gs_mem hy
    have m1 (hb : b0 < kb k d ρ L r p) : (q, p) ∈ cS (sg L r) (ln L r) fun p => b0 < kb k d ρ L r p := cS_mem.2 ⟨hq, List.mem_filter.2 ⟨hp, by simp [l1, hb]⟩⟩
    have m2 (hb : b0 < kb k d ρ L r p') : (q', p') ∈ cS (sg L r) (ln L r) fun p => b0 < kb k d ρ L r p := cS_mem.2 ⟨hq', List.mem_filter.2 ⟨hp', by simp [l2, hb]⟩⟩
    have m3 (hb : kb k d ρ L r p = b0) : (q, p) ∈ cS (sg L r) (ln L r) fun p => kb k d ρ L r p = b0 := cS_mem.2 ⟨hq, List.mem_filter.2 ⟨hp, by simp [l1, hb]⟩⟩
    have m5 (hb : kb k d ρ L r p' = b0) : (q', p') ∈ cS (sg L r) (ln L r) fun p => kb k d ρ L r p = b0 := cS_mem.2 ⟨hq', List.mem_filter.2 ⟨hp', by simp [l2, hb]⟩⟩
    have f1 (hb : b0 < kb k d ρ L r p) : ff N (Y q p) = Y q p := ite_eq_left (a1 _ (m1 hb))
    have f2 (hb : b0 < kb k d ρ L r p') : ff N (Y q' p') = Y q' p' := ite_eq_left (a1 _ (m2 hb))
    rcases gx with ⟨hb, rfl | rfl⟩ | ⟨hb, rfl | ⟨hy1, rfl | rfl⟩⟩ <;> rcases gy with ⟨hb', rfl | rfl⟩ | ⟨hb', rfl | ⟨hy2, rfl | rfl⟩⟩
    · exact .inl rfl
    · exact wd_disj (by omega)
    · exact .inr (wd_disj (by omega))
    · exact wd_disj (by omega)
    · exact wd_disj (by omega)
    · exact wd_disj (by omega)
    · rw [f1 hb, f2 hb']
      by_cases he : Y q p = Y q' p'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (a2 _ (m1 hb) _ (m2 hb') he); exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    · exact wd_disj (by omega)
    · exact .inl (wd_disj (by omega))
    · exact .inl (wd_disj (by omega))
    · exact .inr (wd_disj (by omega))
    · exact wd_disj (by omega)
    · exact .inl rfl
    · exact wd_disj (by omega)
    · exact wd_disj (by omega)
    · exact wd_disj (by omega)
    · exact .inl (wd_disj (by omega))
    · exact wd_disj (by omega)
    · by_cases he : Y q p = Y q' p'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (b2 _ (m3 hb) _ (m5 hb') he); exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    · exact .inl (wd_disj (by omega))
    · exact wd_disj (by omega)
    · exact .inl (wd_disj (by omega))
    · exact wd_disj (by omega)
    · exact .inl (wd_disj (by omega))
    · by_cases he : Y q p = Y q' p'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (b2 _ (m3 hb) _ (m5 hb') he); exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
  exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩

omit h hρ in
omit [Behind] in
/-- Where each number up to `m` was one thread's ticket, for a place that it visits, the places are distinct: a thread visits no other's. -/
theorem once {s n m : Nat} {R : Nat → Nat → Prop} {Y : Nat → Nat → Nat} (hy : ∀ y < m, ∃ q < 1024, ∃ p ∈ vh s n q, p < 65536 ∧ Y q p = y ∧ p < n ∧ R y p) :
    ∃ f : Nat → Nat, (∀ y < m, f y < n ∧ R y (f y)) ∧ ∀ y < m, ∀ y' < m, f y = f y' → y = y' := by
  have : ∀ y, ∃ a : Nat × Nat, y < m → a.1 < 1024 ∧ a.2 ∈ vh s n a.1 ∧ a.2 < 65536 ∧ Y a.1 a.2 = y ∧ a.2 < n ∧ R y a.2 := fun y => by
    by_cases h : y < m
    · obtain ⟨q, h1, p, h2⟩ := hy y h; exact ⟨(q, p), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose a ha using this
  have own {y : Nat} (h : y < m) : (a y).1 = (a y).2 / 2 % 1024 := by
    obtain ⟨h1, h2, h3, -⟩ := ha y h
    obtain ⟨i, _, h | ⟨_, e, _, e', _, h⟩⟩ := vh_mem.1 h2 <;> omega
  refine ⟨fun y => (a y).2, fun y h => (ha y h).2.2.2.2, fun y h y' h' e => ?_⟩
  have e : (a y).2 = (a y').2 := e
  rw [← (ha y h).2.2.2.1, ← (ha y' h').2.2.2.1, own h, own h', e]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- **The scatter's phase**, once the block has gone that way: the store at a ticket that nothing in the text bounds is in bounds, and no other's. -/
theorem scat3p {F L B b b0 : Nat} {Fin After : Mem → (Nat → Tree) → Prop} {rd : Loc → Prop} (hrd : OwnR (blk h hρ r) rd) {M : Mem} {Ts : Nat → Tree} (hF : 4 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (hM : Fd3 k d h hρ L r b0 M) (htot : tot k d ρ L b0 ≤ 2048)
    (hT : ∀ q < 1024, Ts q = (T2172 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next [])
    (next : ∀ M Ts, Sc3 k d h hρ L r b0 M → (∀ q < 1024, Ts q = (T2686 (t := tb h hρ r q) F (st L r)).next []) → After M Ts) :
    Pw3 h hρ r rd (X3 k d h hρ r) (B + 328) b Fin After M Ts := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hp := (sg_pos hr hL2.1).1
  have hN := above_lt (k := k) (d := d) (ρ := ρ) hr hL2.1 hb0 hbin
  generalize hNe : (num (ln L r) fun p => b0 < kb k d ρ L r p) = N at hN
  have hrI {l : Loc} (hl : Ixs k d h hρ L r l) : rd l := by obtain ⟨p, hp1, j, hj, rfl⟩ := hl; exact hrd _ (.inl (by omega))
  let c : Nat := blk h hρ r
  let Te (q : Nat) : Tree := T2686 (t := tb h hρ r q) F (st L r)
  have hends (q : Nat) : cap (eb h hρ r q) (wd (blk h hρ r) 128) N (Te q) = Te q := rfl
  let P (q : Nat) (es : List Eff) (T : Tree) : Prop := (q < 1024 ∧ Vs (gs k d ρ (blk h hρ r) L r b0 N) (vh (sg L r) (ln L r) q) es) ∧ T = Te q
  have hff (y : Nat) : ff N y < 2080 := by unfold ff; split <;> omega
  have hRs {l : Loc} {o : Nat} (ho : 17024 ≤ o ∧ o + 4 ≤ 148096 ∨ o + 4 ≤ 528) (hl : l ∈ wd (blk h hρ r) o) : ¬Rs (blk h hρ r) l := fun ⟨o', ho', e⟩ => by
    obtain ⟨j, hj, e'⟩ := wd_mem.1 hl; rw [e] at e'; have := sr_inj e'; omega
  have hIR {l : Loc} (hl : Ixs k d h hρ L r l) : (¬Rs (blk h hρ r) l) ∧ X3 k d h hρ r l ∧ (∀ o, o + 4 ≤ 528 → l ∉ wd (blk h hρ r) o) ∧ ∃ y, M l = .num y := by
    obtain ⟨p, hp1, j, hj, rfl⟩ := hl
    refine ⟨fun ⟨o', ho', e⟩ => by have := sr_inj e; omega, .inl ⟨_, by omega, rfl⟩, fun o ho hl => ?_, _, hM.score p hp1 j hj⟩
    obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
  have hHR {l : Loc} (hl : Hd (blk h hρ r) l) : (¬Rs (blk h hρ r) l) ∧ X3 k d h hρ r l ∧ ∀ o, o + 4 ≤ 384 → l ∉ wd (blk h hρ r) o := by
    obtain ⟨o, h1, h2, rfl⟩ := hl
    exact ⟨fun ⟨o', ho', e⟩ => by have := sr_inj e; omega, .inl ⟨o, by omega, rfl⟩, fun o' ho => (show Hd (blk h hρ r) (sr (blk h hρ r) o) from ⟨o, h1, h2, rfl⟩).off (.inl ho)⟩
  have htz : (AluOp.setp Cmp.gt 32 false).apply [tot k d ρ L b0, 2048] = 0 := by rw [a_gtu, ind_eq]; omega
  have hsz : (AluOp.setp Cmp.eq 32 false).apply [sg L r, 0] = 0 := by rw [a_eq, ind_eq]; omega
  refine Ph.phaseX (B := B + 328) (R := fun _ l => Rs (blk h hρ r) l) (A := fun l => l ∈ wd (blk h hρ r) 256) (x := wd (blk h hρ r) 128) (v0 := 0) (r0 := 64) (bd := fun fp y => fp = wd (blk h hρ r) 128 → y < N) (cp := fun q => cap (eb h hρ r q) (wd (blk h hρ r) 128) N) P
    hM.plain (fun _ _ h => by cases h) (.inr ⟨hM.above.word (by decide), by decide⟩) (fun l hl => ?_) (shown3 h hρ hrd (by omega) hr hL2 hb0 hM hT) (fun q hq => ?_) (fun q _ => cap_bend) (.inr ⟨N, fun l => Ixs k d h hρ L r l ∨ Hd (blk h hρ r) l, fun q => rem3 k d ρ L r b0 q 0, hM.above.word (by decide), by omega, fun fp y h1 h2 => by have := h1 h2; omega, fun l hl => ?_, fun q hq => ?_, by rw [rem3_sum hL2, hNe]⟩)
    (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hpl hs hO hput htick => ?_
  · rcases hl with hl | hl
    · exact ⟨hrd.wd (by omega) hl, (fun h => by cases h), fun _ _ => hRs (.inr (by omega)) hl⟩
    · exact ⟨hrd.wd (by omega) hl, (fun h => by cases h), fun _ _ => hRs (.inr (by omega)) hl⟩
  · rw [hT q hq, T2172_next']
    refine .inr (.inl ⟨trivial, fun a ha => ?_⟩)
    rw [hd3_told h hρ hL2 hb0 hM (fun _ h => h) ha]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [htz, hsz, br_zero rfl, br_zero rfl]
    exact Free.up (by omega) (Free.lps h hρ (b0 := b0) (F := F) (R := fun l => Rs (blk h hρ r) l) (A := fun l => l ∈ wd (blk h hρ r) 256) hr hq hL2 (fun _ h => h) (fun _ h => h) F 0 hp)
  · rcases hl with hl | hl
    · obtain ⟨g1, g2, g3, g4⟩ := hIR hl
      exact ⟨hrI hl, (fun h => by cases h), g3 256 (by omega), g3 128 (by omega), fun _ _ => g1, g4⟩
    · obtain ⟨g1, g2, g3⟩ := hHR hl
      obtain ⟨o, h1, h2, rfl⟩ := hl
      have := (hd3 h hρ hL2 hb0 hM ((o - 384) / 4) (by omega)).1 ((o - 384) % 4) (by omega)
      rw [show 384 + 4 * ((o - 384) / 4) + (o - 384) % 4 = o by omega] at this
      exact ⟨hrd o (.inl (by omega)), (fun h => by cases h), g3 256 (by omega), g3 128 (by omega), fun _ _ => g1, _, this⟩
  · rw [hT q hq, Nat.zero_add, T2172_next']
    refine .inr (.inl ⟨trivial, fun a ha => ?_⟩)
    rw [hd3_told h hρ hL2 hb0 hM (fun _ => .inr) ha]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [htz, hsz, br_zero rfl, br_zero rfl]
    exact Free.known (fun _ => .inl) (Free.lps' h hρ hr hq hL2 hb0 hM.toS3 (by omega) F 0 hp)
  · refine Ww.lanes (P := P) (n := B + 327) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, T2172_next', cap_act rfl]
    obtain ⟨m, hm⟩ : ∃ m, sg L r = m + 1 := ⟨sg L r - 1, by omega⟩
    refine Lw.ldR h hρ (n := B + 326) (o := 384) (m := 4) (by omega) (by omega) (by omega) (by omega) (fun i hi => hd3 h hρ hL2 hb0 hM i hi) (fun i hi l hl => ?_) ?_
    · obtain ⟨g1, g2, g3⟩ := hHR (Hd.wd (by omega) hl)
      exact ⟨⟨hrd.wd (by omega) hl, (fun h => by cases h), g3 256 (by omega), g3 128 (by omega), fun _ _ _ => g1⟩, by simp⟩
    rw [show (List.range 4).map (fun i => if i = 0 then b0 else if i = 1 then L - cs3 k d ρ L (b0 + 1) else if i = 2 then tot k d ρ L b0 else 0) = [b0, L - cs3 k d ρ L (b0 + 1), tot k d ρ L b0, 0] from rfl]
    simp only [bendA, List.getD_cons_zero, List.getD_cons_succ]
    rw [htz, hsz, br_zero rfl, br_zero rfl]
    refine (Lw.lps h hρ (n0 := 0) hr hq1 hL2 hb0 (by omega) hM.toS3 hM.above hM.equal (fun l hl => ?_) (fun es hs => ?_) m 0 [] [] F (by omega) (by omega) Vs.nil rfl).mono (by omega)
    · obtain ⟨g1, g2, g3, g4⟩ := hIR hl
      exact ⟨hrI hl, (fun h => by cases h), g3 256 (by omega), g3 128 (by omega), fun _ _ _ => g1⟩
    · exact .stop ⟨⟨hq1, hs⟩, hends q'⟩ (by rw [show cap (eb h hρ r q') (wd (blk h hρ r) 128) N (T2686 (t := tb h hρ r q') F (st L r)) = Te q' from hends q']; exact rfl)
  · obtain ⟨y, _, rfl⟩ := hP.1.2
    intro e he
    obtain ⟨p, _, he⟩ := List.mem_flatMap.1 he
    have := hff (y p)
    rcases (gs_mem he).2 with ⟨_, rfl | rfl⟩ | ⟨_, rfl | ⟨_, rfl | rfl⟩⟩ <;> exact ⟨wd_nodup, fun l hl => wd_x3 h hρ (by omega) hl⟩
  · exact scat3_agree h hρ hL2 hNe hM hf fun q hq => (hP q hq).1.2
  · obtain ⟨Y, hY, t1, t2⟩ := scat3_tickets h hρ hL2 hNe hM hf fun q hq => (hP q hq).1.2
    have hbd (q : Nat) (hq : q < 1024) {x : Eff} (hx : x ∈ es q) : ∃ o, x.locs = wd (blk h hρ r) o ∧ (o + 4 ≤ 17024 ∨ 148096 ≤ o) := by
      rw [hY q hq] at hx
      obtain ⟨p, _, he⟩ := List.mem_flatMap.1 hx
      have := hff (Y q p)
      rcases (gs_mem he).2 with ⟨_, rfl | rfl⟩ | ⟨_, rfl | ⟨_, rfl | rfl⟩⟩ <;> exact ⟨_, rfl, by omega⟩
    -- a ticket's turn, and its stores
    have at1 {q p : Nat} (hq : q < 1024) (hp : p ∈ vh (sg L r) (ln L r) q) {e : Eff} (he : e ∈ gs k d ρ (blk h hρ r) L r b0 N p (Y q p)) : e ∈ es q := by rw [hY q hq]; exact List.mem_flatMap.2 ⟨p, hp, he⟩
    have put {q : Nat} (hq : q < 1024) {o v : Nat} (he : .put (wd (blk h hρ r) o) v ∈ es q) : Holds4 M' (blk h hρ r) o v := fun j hj => hput q hq _ _ he j _ (by simp [wd, hj])
    have hvl {q p : Nat} (hp1 : p < 65536) (hp : p ∈ vh (sg L r) (ln L r) q) : p < ln L r := by obtain ⟨_, _, h | ⟨h, _⟩⟩ := vh_mem.1 hp <;> omega
    have cnt {o : Nat} (P' : Nat → Prop) [DecidablePred P'] (h0 : Holds4 M (blk h hρ r) o 0) (ho : ∀ q < 1024, ticksAt (wd (blk h hρ r) o) (es q) = ((vh (sg L r) (ln L r) q).filter fun p => p < 65536 ∧ P' p).map fun p => (.alu (.add 32), 1, Y q p))
        (hsep : ∀ q < 1024, ∀ x ∈ es q, (∃ op a v, x = .tick (wd (blk h hρ r) o) op a v) ∨ ∀ l ∈ wd (blk h hρ r) o, l ∉ x.locs) : Holds4 M' (blk h hρ r) o (num (ln L r) P') := by
      have := settled_ones (M' := M') (n := fun q => ((vh (sg L r) (ln L r) q).filter fun p => p < 65536 ∧ P' p).length) hf h0 (fun q hq => by
        rw [ho q hq]; refine ⟨by simp, fun x hx => ?_⟩; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, rfl⟩) (by rw [num_vh h4 (by omega)]; have := num_le (ln L r) P'; omega) hsep hs htick
      rwa [num_vh h4 (by omega), Nat.zero_add] at this
    have sep {o : Nat} (ho : o = 128 ∨ o = 256) : ∀ q < 1024, ∀ x ∈ es q, (∃ op a v, x = .tick (wd (blk h hρ r) o) op a v) ∨ ∀ l ∈ wd (blk h hρ r) o, l ∉ x.locs := fun q hq x hx => by
      rw [hY q hq] at hx
      obtain ⟨p, _, he⟩ := List.mem_flatMap.1 hx
      have hne {o o' : Nat} (h' : o + 4 ≤ o' ∨ o' + 4 ≤ o) : ∀ l ∈ wd (blk h hρ r) o, l ∉ wd (blk h hρ r) o' := wd_disj h'
      rcases (gs_mem he).2 with ⟨_, rfl | rfl⟩ | ⟨_, rfl | ⟨_, rfl | rfl⟩⟩
      · rcases ho with rfl | rfl
        · exact .inl ⟨_, _, _, rfl⟩
        · exact .inr (hne (by omega))
      · exact .inr (hne (by omega))
      · rcases ho with rfl | rfl
        · exact .inr (hne (by omega))
        · exact .inl ⟨_, _, _, rfl⟩
      · exact .inr (hne (by omega))
      · exact .inr (hne (by omega))
    refine .inr ⟨⟨9486, fun q hq => by rw [(hP q hq).2]; exact ⟨_, rfl⟩⟩, fun Ts'' hT'' => next M' Ts'' ⟨hM.toS3.next h hρ hpl hO fun p hp1 j hj => hs _ fun ⟨q, hq, x, hx, hl⟩ => ?_, ?_, ?_, ?_, ?_⟩ fun q hq => by rw [hT'' q hq, (hP q hq).2]⟩
    · obtain ⟨o, e, ho⟩ := hbd q hq hx
      rw [e] at hl
      obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
    · exact cnt _ hM.above (fun q hq => by rw [hY q hq]; exact ticks_gs.1) (sep (.inl rfl))
    · exact cnt _ hM.equal (fun q hq => by rw [hY q hq]; exact ticks_gs.2) (sep (.inr rfl))
    · refine once (s := sg L r) (R := fun y p => b0 < kb k d ρ L r p ∧ Holds4 M' (blk h hρ r) (148096 + 4 * y) p) (Y := Y) fun y hy => ?_
      rw [← cS_card h4 (n := ln L r) (by omega)] at hy
      obtain ⟨⟨q, p⟩, hc, e⟩ := t1.2.2 y hy
      obtain ⟨hq, hp1⟩ := cS_mem.1 hc
      simp only [List.mem_filter, decide_eq_true_eq] at hp1
      simp only at e
      rw [cS_card h4 (by omega), hNe] at hy
      refine ⟨q, hq, p, hp1.1, hp1.2.1, e, hvl hp1.2.1 hp1.1, hp1.2.2, put hq (at1 hq hp1.1 ?_)⟩
      unfold gs ff
      rw [ite_eq_right (by omega), ite_eq_left hp1.2.2, e, ite_eq_left hy]; simp
    · refine once (s := sg L r) (R := fun y p => kb k d ρ L r p = b0 ∧ Holds4 M' (blk h hρ r) (528 + 8 * y) p ∧ Holds4 M' (blk h hρ r) (532 + 8 * y) (sv3 (p % 2) (pw k d ρ L r (p / 2)))) (Y := Y) fun y hy => ?_
      have hy1 : y < num (ln L r) fun p => kb k d ρ L r p = b0 := by omega
      rw [← cS_card h4 (n := ln L r) (by omega)] at hy1
      obtain ⟨⟨q, p⟩, hc, e⟩ := t2.2.2 y hy1
      obtain ⟨hq, hp1⟩ := cS_mem.1 hc
      simp only [List.mem_filter, decide_eq_true_eq] at hp1
      simp only at e
      have he : gs k d ρ (blk h hρ r) L r b0 N p (Y q p) = [.tick (wd (blk h hρ r) 256) (.alu (.add 32)) 1 y, .put (wd (blk h hρ r) (528 + 8 * y)) p, .put (wd (blk h hρ r) (532 + 8 * y)) (sv3 (p % 2) (pw k d ρ L r (p / 2)))] := by
        unfold gs; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp1.2.2, e, ite_eq_left (by omega)]
      exact ⟨q, hq, p, hp1.1, hp1.2.1, e, hvl hp1.2.1 hp1.1, hp1.2.2, put hq (at1 hq hp1.1 (by rw [he]; simp)), put hq (at1 hq hp1.1 (by rw [he]; simp))⟩
end
end Lachesis.TopK
