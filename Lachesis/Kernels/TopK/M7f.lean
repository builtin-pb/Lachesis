import Kernels.TopK.M7e

/-! # A radix round: its last phases -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem back_step {v i : Nat} (hv : v ≤ 2048) (hi : i ≤ 2048) : (v + i * 4294967295) % 2 ^ 32 = if i ≤ v then v - i else 2 ^ 32 + v - i := by
  split <;> omega
theorem back_place {v i : Nat} (hv : v ≤ 2048) (hi : i ≤ 2048) : sb 2048 ((v + i * 4294967295) % 2 ^ 32) = 2048 - v + i := by
  rw [back_step hv hi]
  split
  · rw [sb_eq (by omega) (by omega)]; omega
  · rename_i h
    unfold sb; rw [a_sub]
    unfold ofInt
    have : (((2048 : Nat) : Int) - ((2 ^ 32 + v - i : Nat) : Int)) % 2 ^ 32 = ((2048 - v + i : Nat) : Int) := by omega
    rw [this]; rfl

theorem ticks_ev5 {ρ c s a r dg j x : Nat} {C : Cand} :
    ticksAt (wd c 0) (ev5 k ρ c C s a r dg j x) = (if C.ac j = 1 ∧ dg < dig (C.ke j) s then [(.alu (.add 32), 1, x)] else []) ∧
      ticksAt (wd c 136) (ev5 k ρ c C s a r dg j x) = if (C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ r = 0 then [(.alu (.add 32), 4294967295, x)] else [] := by
  classical
  have h1 : wd c 136 ≠ wd c 0 := fun h => by have := wd_inj h; omega
  unfold ev5 ticksAt
  by_cases hb : C.ac j = 1 ∧ dg < dig (C.ke j) s
  · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_right (show ¬((C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ r = 0) by omega)]
    constructor <;> split <;> simp [h1.symm]
  · rw [ite_eq_right hb, ite_eq_right hb]
    by_cases hb' : (C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ r = 0
    · rw [ite_eq_left hb', ite_eq_left hb']; constructor <;> split <;> simp [h1]
    · rw [ite_eq_right hb', ite_eq_right hb']; simp

theorem filter_two {P : Nat → Prop} [DecidablePred P] {u q x y : Nat} : ((if P q then [((.alu (.add 32), u, x) : AtomOp × Nat × Nat)] else []) ++ if P (q + 1024) then [(.alu (.add 32), u, y)] else []) = ((List.range 2).filter fun i => P (q + 1024 * i)).map fun i => (.alu (.add 32), u, if i = 0 then x else y) := by
  rw [show List.range 2 = [0, 1] from rfl]
  by_cases h0 : P q <;> by_cases h1 : P (q + 1024) <;> simp [h0, h1]

/-- **Which candidates the round puts where** (`W g v`: index `v` is put in place `g`): `P 0`, `P 1`, … in the places from `a` on, first all those of a higher digit, `up` of them; in the last round then as many of the threshold's as there are places. -/
def Picks (W : Nat → Nat → Prop) (C : Cand) (s a m up r dg : Nat) : Prop := ∃ P : Nat → Nat, (∀ j < up, P j < 2048 ∧ (C.ac (P j) = 1 ∧ dg < dig (C.ke (P j)) s) ∧ W (a + j) (C.id (P j))) ∧
  (∀ i < 2048, C.ac i = 1 ∧ dg < dig (C.ke i) s → ∃ j < up, P j = i) ∧ (r = 0 → ∀ j, up ≤ j → j < m → P j < 2048 ∧ (C.ac (P j) = 1 ∧ dig (C.ke (P j)) s = dg) ∧ W (a + j) (C.id (P j))) ∧
  ∀ i j, (r = 0 ∧ i < m ∨ i < up) → (r = 0 ∧ j < m ∨ j < up) → P i = P j → i = j

attribute [local irreducible] cntD cumD allD two
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

omit h hρ in
theorem above_two {C : Cand} {s dg : Nat} : (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s).card = allD C - cumD C s (dg + 1) ∧ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg).card = cntD C s dg := by
  rw [pairs_card, pairs_card]
  constructor
  · have : allD C = cumD C s (dg + 1) + two fun j => if C.ac j = 1 ∧ dg < dig (C.ke j) s then 1 else 0 := by
      unfold allD cumD; rw [← two_add]
      congr 1; funext j; split <;> split <;> split <;> omega
    omega
  · unfold cntD; rfl

theorem picks {C : Cand} {s dg a r m U n : Nat} {x y : Nat → Nat} {es : Nat → List Eff} (hU : U < m) (ham : a + m = 2048)
    (hxy : ∀ q < 1024, es q = ev5 k ρ (blk h hρ 0) C s a r dg q (x q) ++ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024) (y q))
    (a0 : ∀ p ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s), (if p.2 = 0 then x p.1 else y p.1) < U)
    (b0 : ∀ p ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s), ∀ p' ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s), (if p.2 = 0 then x p.1 else y p.1) = (if p'.2 = 0 then x p'.1 else y p'.1) → p = p')
    (c0 : ∀ j < U, ∃ p ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s), (if p.2 = 0 then x p.1 else y p.1) = j) (hcn : m ≤ U + n)
    (ht : r = 0 → ∀ i < n, ∃ p ∈ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg), (if p.2 = 0 then x p.1 else y p.1) = (m - U + i * 4294967295) % 2 ^ 32) : Picks (fun g v => ∃ q < 1024, .put (outw k ρ g) v ∈ es q) C s a m U r dg := by
  have key {q i : Nat} (hq : q < 1024) (hi : i < 2) : ∀ e ∈ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024 * i) (if i = 0 then x q else y q), e ∈ es q := fun e he => by
    rw [hxy q hq]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ he
  have inj {p p' : Nat × Nat} (h1 : p.1 < 1024) (h2 : p'.1 < 1024) (e : p.1 + 1024 * p.2 = p'.1 + 1024 * p'.2) : p = p' := Prod.ext (by omega) (by omega)
  choose! p0 g0 g1 using c0
  have : ∀ i, ∃ p : Nat × Nat, r = 0 → i < n → p ∈ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ (if p.2 = 0 then x p.1 else y p.1) = (m - (U) + i * 4294967295) % 2 ^ 32 := fun i => by
    by_cases hc : r = 0 ∧ i < n
    · obtain ⟨p, h1, h2⟩ := ht hc.1 i hc.2; exact ⟨p, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h1 h2 => (hc ⟨h1, h2⟩).elim⟩
  choose p1 g2 using this
  have m0 {j : Nat} (hj : j < U) := mem_pairs.1 (g0 j hj)
  have m1 {j : Nat} (hr : r = 0) (h1 : ¬j < U) (h2 : j < m) := g2 (j - (U)) hr (by omega)
  refine ⟨fun j => if j < U then (p0 j).1 + 1024 * (p0 j).2 else (p1 (j - (U))).1 + 1024 * (p1 (j - (U))).2, fun j hj => ?_, fun i hi hc => ?_, fun hr j hj1 hj2 => ?_, fun i j hi hj e => ?_⟩
  · beta_reduce; rw [ite_eq_left hj]
    obtain ⟨h1, h2, h3⟩ := m0 hj
    refine ⟨by omega, h3, _, h1, key h1 h2 _ ?_⟩
    unfold ev5; rw [ite_eq_left h3, g1 j hj, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega), Nat.add_comm j]; exact .tail _ (.head _)
  · have hp : (i % 1024, i / 1024) ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s) := mem_pairs.2 ⟨by omega, by omega, by rw [show i % 1024 + 1024 * (i / 1024) = i by omega]; exact hc⟩
    refine ⟨_, a0 _ hp, ?_⟩
    beta_reduce; rw [ite_eq_left (a0 _ hp), b0 _ (g0 _ (a0 _ hp)) _ hp (g1 _ (a0 _ hp))]; simp only; omega
  · beta_reduce; rw [ite_eq_right (by omega)]
    obtain ⟨h0', h4⟩ := m1 hr (by omega) hj2
    obtain ⟨h1, h2, h3⟩ := mem_pairs.1 h0'
    refine ⟨by omega, h3, _, h1, key h1 h2 _ ?_⟩
    have hpl := back_place (v := m - (U)) (i := j - (U)) (by omega) (by omega)
    unfold ev5; rw [ite_eq_right (by omega), ite_eq_left ⟨h3, hr⟩, h4, hpl, ite_eq_left (by omega), show 2048 - (m - (U)) + (j - (U)) = a + j by omega]; exact .tail _ (.head _)
  · beta_reduce at e
    have near {i : Nat} (hi : r = 0 ∧ i < m ∨ i < U) (h1 : ¬i < U) := m1 (j := i) (by omega) h1 (by omega)
    split at e <;> split at e
    · rename_i h1 h2
      rw [← g1 i h1, ← g1 j h2, inj (m0 h1).1 (m0 h2).1 e]
    · rename_i h1 h2
      have h3 := (mem_pairs.1 (near hj h2).1); have h4 := m0 h1
      rw [e] at h4; omega
    · rename_i h1 h2
      have h3 := (mem_pairs.1 (near hi h1).1); have h4 := m0 h2
      rw [← e] at h4; omega
    · rename_i h1 h2
      obtain ⟨g3, g4⟩ := near hi h1; obtain ⟨g5, g6⟩ := near hj h2
      have e' := inj (mem_pairs.1 g3).1 (mem_pairs.1 g5).1 e
      have h4 := congrArg (sb 2048) (g4.symm.trans ((congrArg (fun p : Nat × Nat => if p.2 = 0 then x p.1 else y p.1) e').trans g6))
      have hpl := back_place (v := m - (U)) (i := i - (U)) (by omega) (by omega)
      have hpl' := back_place (v := m - (U)) (i := j - (U)) (by omega) (by omega)
      have := hpl.symm.trans (h4.trans hpl'); omega

theorem chosen {C : Cand} {s dg a r m : Nat} {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} (hf : Linear M es fin) (hdg : IsDg C s m dg) (ham : a + m = 2048) (hm : 0 < m)
    (h0 : Holds4 M (blk h hρ 0) 0 0) (h1 : Holds4 M (blk h hρ 0) 136 (m - (allD C - cumD C s (dg + 1)))) (hes : ∀ q < 1024, ∃ x < 2 ^ 32, ∃ y < 2 ^ 32, es q = ev5 k ρ (blk h hρ 0) C s a r dg q x ++ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024) y) :
    (∀ q < 1024, ∀ q' < 1024, ∀ e ∈ es q, ∀ e' ∈ es q', Agree e e') ∧ Picks (fun g v => ∃ q < 1024, .put (outw k ρ g) v ∈ es q) C s a m (allD C - cumD C s (dg + 1)) r dg ∧
      ∀ q < 1024, ∀ e ∈ es q, ∀ l ∈ e.locs, (∃ o, l ∈ wd (blk h hρ 0) o) ∨ ∃ g, a ≤ g ∧ g < 2048 ∧ l ∈ outw k ρ g := by
  classical
  have : ∀ q, ∃ x y : Nat, q < 1024 → es q = ev5 k ρ (blk h hρ 0) C s a r dg q x ++ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024) y := fun q => by
    by_cases hq : q < 1024
    · obtain ⟨x, _, y, _, h⟩ := hes q hq; exact ⟨x, y, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hq⟩
  choose x y hxy using this
  obtain ⟨hc0, hc1⟩ := above_two (C := C) (s := s) (dg := dg)
  have hal := allD_le C
  have hcnt : cntD C s dg ≤ 2048 := by have := cumD_succ C s dg; have := cumD_le C s (dg + 1); omega
  have hup := hdg.1
  let X (q i : Nat) : Nat := if i = 0 then x q else y q
  have tk {o : Nat} {q : Nat} (hq : q < 1024) : ticksAt (wd (blk h hρ 0) o) (es q) = ticksAt (wd (blk h hρ 0) o) (ev5 k ρ (blk h hρ 0) C s a r dg q (x q)) ++ ticksAt (wd (blk h hρ 0) o) (ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024) (y q)) := by
    rw [hxy q hq]; unfold ticksAt; exact List.filterMap_append ..
  obtain ⟨a0, b0, c0⟩ := tickets hf h0 (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s) X (fun q => (List.range 2).filter fun i => C.ac (q + 1024 * i) = 1 ∧ dg < dig (C.ke (q + 1024 * i)) s) (fun q hq => by
      rw [tk hq, (ticks_ev5).1, (ticks_ev5).1]; exact filter_two (P := fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s)) (fun q => List.nodup_range.filter _) (fun q i => by rw [mem_pairs]; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]) (by rw [hc0]; omega)
  have t1 (hr : r = 0) := tickets_by (u := 4294967295) hf h1 (by omega) (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg) X (fun q => (List.range 2).filter fun i => C.ac (q + 1024 * i) = 1 ∧ dig (C.ke (q + 1024 * i)) s = dg) (fun q hq => by
      rw [tk hq, (ticks_ev5).2, (ticks_ev5).2]; simp only [hr, and_true]; exact filter_two (P := fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg)) (fun q => List.nodup_range.filter _) (fun q i => by rw [mem_pairs]; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq])
      (fun i hi j hj he => by
        rw [hc1] at hi hj
        have := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := i) (by omega) (by omega)
        have := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
        rw [he] at *; omega)
  rw [hc0] at a0 c0
  -- what an effect is
  have mem {q : Nat} (hq : q < 1024) {e : Eff} (he : e ∈ es q) : ∃ i, ((q, i) ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s) ∧ (e = .tick (wd (blk h hρ 0) 0) (.alu (.add 32)) 1 (X q i) ∨ X q i + a < 2048 ∧ e = .put (outw k ρ (X q i + a)) (C.id (q + 1024 * i)))) ∨
      r = 0 ∧ (q, i) ∈ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ (e = .tick (wd (blk h hρ 0) 136) (.alu (.add 32)) 4294967295 (X q i) ∨ sb 2048 (X q i) < 2048 ∧ e = .put (outw k ρ (sb 2048 (X q i))) (C.id (q + 1024 * i))) := by
    have go {i z : Nat} (hi : i < 2) (hz : z = X q i) (he : e ∈ ev5 k ρ (blk h hρ 0) C s a r dg (q + 1024 * i) z) : ((q, i) ∈ (pairs fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s) ∧ (e = .tick (wd (blk h hρ 0) 0) (.alu (.add 32)) 1 (X q i) ∨ X q i + a < 2048 ∧ e = .put (outw k ρ (X q i + a)) (C.id (q + 1024 * i)))) ∨
        r = 0 ∧ (q, i) ∈ (pairs fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg) ∧ (e = .tick (wd (blk h hρ 0) 136) (.alu (.add 32)) 4294967295 (X q i) ∨ sb 2048 (X q i) < 2048 ∧ e = .put (outw k ρ (sb 2048 (X q i))) (C.id (q + 1024 * i))) := by
      subst hz
      unfold ev5 at he
      split at he
      · rename_i hc
        have hp := (mem_pairs (P := fun j => C.ac j = 1 ∧ dg < dig (C.ke j) s)).2 ⟨hq, hi, hc⟩
        have hxl := a0 _ hp
        simp only at hxl
        rw [Nat.mod_eq_of_lt (by omega)] at he
        refine .inl ⟨hp, ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact .inl rfl
        · split at he
          · exact .inr ⟨‹_›, List.mem_singleton.1 he⟩
          · cases he
      · split at he
        · rename_i hc
          refine .inr ⟨hc.2, (mem_pairs (P := fun j => C.ac j = 1 ∧ dig (C.ke j) s = dg)).2 ⟨hq, hi, hc.1⟩, ?_⟩
          rcases List.mem_cons.1 he with rfl | he
          · exact .inl rfl
          · split at he
            · exact .inr ⟨‹_›, List.mem_singleton.1 he⟩
            · cases he
        · cases he
    rw [hxy q hq] at he
    rcases List.mem_append.1 he with he | he
    · exact ⟨0, go (by omega) rfl he⟩
    · exact ⟨1, go (by omega) rfl he⟩
  refine ⟨?_, picks h hρ (n := cntD C s dg) (by omega) ham (fun q hq => hxy q hq) a0 b0 c0 (by have := hdg.2; have := cumD_succ C s dg; omega) fun hr i hi => (t1 hr).2.2 i (by rw [hc1]; exact hi), fun q hq e he l hl => ?_⟩
  swap
  · obtain ⟨i, ⟨hC, rfl | ⟨h2, rfl⟩⟩ | ⟨hr, hC, rfl | ⟨h2, rfl⟩⟩⟩ := mem hq he
    · exact .inl ⟨_, hl⟩
    · exact .inr ⟨_, by omega, h2, hl⟩
    · exact .inl ⟨_, hl⟩
    · obtain ⟨j, hj, hj'⟩ := (t1 hr).1 _ hC
      simp only at hj'
      rw [hc1] at hj
      have := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
      rw [← hj'] at this
      exact .inr ⟨_, by omega, h2, hl⟩
  intro q hq q' hq' e he e' he'
  have oo {g g' c c' : Nat} (hg : g < 2048) (hg' : g' < 2048) (hc : g = g' → c = c') : Agree (.put (outw k ρ g) c) (.put (outw k ρ g') c') := by
    by_cases he : g = g'
    · exact .inr ⟨by rw [he], hc he⟩
    · exact .inl (outw_disj h hρ hg hg' he)
  have ow {g o : Nat} {op a v c} (hg : g < 2048) : Agree (.put (outw k ρ g) c) (.tick (wd (blk h hρ 0) o) op a v) := outw_wd h hρ hg
  have tt {o : Nat} {op a v op' a' v'} : Agree (.tick (wd (blk h hρ 0) o) op a v) (.tick (wd (blk h hρ 0) o) op' a' v') := .inl rfl
  have tt' {o o' : Nat} {op a v op' a' v'} (ho : o + 4 ≤ o' ∨ o' + 4 ≤ o) : Agree (.tick (wd (blk h hρ 0) o) op a v) (.tick (wd (blk h hρ 0) o') op' a' v') := .inr (wd_disj ho)
  obtain ⟨i, hi⟩ := mem hq he
  obtain ⟨i', hi'⟩ := mem hq' he'
  rcases hi with ⟨hC, hi⟩ | ⟨hr, hC, hi⟩ <;> rcases hi' with ⟨hC', hi'⟩ | ⟨hr', hC', hi'⟩
  · rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
    · exact tt
    · exact (ow h2').symm
    · exact ow h2
    · exact oo h2 h2' fun e => by cases b0 _ hC _ hC' (by simp only; omega); rfl
  · have hlt := a0 _ hC
    obtain ⟨j, hj, hj'⟩ := (t1 hr').1 _ hC'
    simp only at hlt hj'
    rw [hc1] at hj
    have hpl := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
    rw [← hj'] at hpl
    rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
    · exact tt' (by omega)
    · exact (ow h2').symm
    · exact ow h2
    · exact oo h2 h2' fun e => by omega
  · have hlt := a0 _ hC'
    obtain ⟨j, hj, hj'⟩ := (t1 hr).1 _ hC
    simp only at hlt hj'
    rw [hc1] at hj
    have hpl := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
    rw [← hj'] at hpl
    rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
    · exact tt' (by omega)
    · exact (ow h2').symm
    · exact ow h2
    · exact oo h2 h2' fun e => by omega
  · obtain ⟨t2, t3, -⟩ := t1 hr
    obtain ⟨j, hj, hj1⟩ := t2 _ hC
    obtain ⟨j', hj', hj1'⟩ := t2 _ hC'
    simp only at hj1 hj1'
    rw [hc1] at hj hj'
    have hpl := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j) (by omega) (by omega)
    have hpl' := back_place (v := m - (allD C - cumD C s (dg + 1))) (i := j') (by omega) (by omega)
    rw [← hj1] at hpl
    rw [← hj1'] at hpl'
    rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
    · exact tt
    · exact (ow h2').symm
    · exact ow h2
    · refine oo h2 h2' fun e => ?_
      have : j = j' := by omega
      subst this
      cases t3 _ hC _ hC' (by simp only; rw [hj1, hj1']); rfl

theorem ev5_own {C : Cand} {s a r dg j x : Nat} {e : Eff} (he : e ∈ ev5 k ρ (blk h hρ 0) C s a r dg j x) : Wordy e ∧ ∀ l ∈ e.locs, Own0 k ρ (blk h hρ 0) l := by
  have wo {o : Nat} : (wd (blk h hρ 0) o).Nodup ∧ ∀ l ∈ wd (blk h hρ 0) o, Own0 k ρ (blk h hρ 0) l := ⟨wd_nodup, fun l hl => wd_own hl⟩
  have ou {g : Nat} (hg : g < 2048) : (outw k ρ g).Nodup ∧ ∀ l ∈ outw k ρ g, Own0 k ρ (blk h hρ 0) l := ⟨outw_nodup h hρ hg, fun l hl => .inr (outw_mine h hρ hg l hl)⟩
  unfold ev5 at he
  split at he
  · rcases List.mem_cons.1 he with rfl | he
    · exact wo
    · split at he
      · rw [List.mem_singleton.1 he]; exact ou ‹_›
      · cases he
  · split at he
    · rcases List.mem_cons.1 he with rfl | he
      · exact wo
      · split at he
        · rw [List.mem_singleton.1 he]; exact ou ‹_›
        · cases he
    · cases he

theorem radix5 {n F N B : Nat} {C : Cand} {S : Rou} {W M : Mem} {Ts : Nat → Tree} {dg : Nat} (hR : Rok C S) (hr : S.r < 2 ^ 32) (hM : DFound k d ρ (blk h hρ 0) W C (ad S.s 24) S.m dg M)
    {b : Nat} (hT : ∀ q < 1024, Ts q = (t1612 (th h (blk h hρ 0) q) F N C q S).next [])
    (next : ∀ M' Ts, Mid k d ρ (blk h hρ 0) M' → (∀ i < S.a, ∀ l ∈ outw k ρ i, M' l = M l) → Picks (fun g v => M'.Has (outw k ρ g) v) C (ad S.s 24) S.a S.m (allD C - cumD C (ad S.s 24) (dg + 1)) S.r dg →
      (∀ q < 1024, Ts q = (t1672 (th h (blk h hρ 0) q) F N C q S ((C.nx (ad S.s 24) dg).ac q) ((C.nx (ad S.s 24) dg).ac (q + 1024)) (allD C - cumD C (ad S.s 24) (dg + 1))).next []) → Solo h hρ (B + 46) n (b + 1) M' Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  generalize hs0 : ad S.s 24 = s at *
  obtain ⟨hdg, hdg'⟩ := hM.dg
  have hal := allD_le C
  have ham := hR.fill
  have hm := hR.some
  have hup := hdg'.1
  have rest (q fA fB up : Nat) : (t1672 (th h (blk h hρ 0) q) F N C q S fA fB up).halts ∧ (t1672 (th h (blk h hρ 0) q) F N C q S fA fB up).rests := by unfold t1672 T1672; exact ⟨rfl, rfl⟩
  refine Solo.phase h hρ (R := fun _ => Mine k ρ) (A := fun l => l ∈ wd (blk h hρ 0) 0 ∨ l ∈ wd (blk h hρ 0) 136) (B := B + 46)
    (fun q es T => (∃ x < 2 ^ 32, ∃ y < 2 ^ 32, es = ev5 k ρ (blk h hρ 0) C s S.a S.r dg q x ++ ev5 k ρ (blk h hρ 0) C s S.a S.r dg (q + 1024) y) ∧ T = t1672 (th h (blk h hρ 0) q) F N C q S ((C.nx s dg).ac q) ((C.nx s dg).ac (q + 1024)) (allD C - cumD C s (dg + 1)))
    hM.toMid (fun l hl => ⟨?_, fun _ _ hm => ?_⟩) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rcases hl with hl | hl <;> exact wd_own hl
  · obtain ⟨_, _, e⟩ := mine_heap h hm
    rcases hl with hl | hl <;> obtain ⟨_, _, e'⟩ := wd_mem.1 hl <;> rw [e'] at e <;> cases e
  · rw [hT q hq, t1612_next]
    refine .inr (.inl ⟨trivial, fun a _ => Free.turn h hρ rfl rfl fun fA => Free.turn h hρ rfl rfl fun fB => ?_⟩)
    unfold t1672 T1672; exact .inl rfl
  · refine Ww.lanes (P := fun q es T => (∃ x < 2 ^ 32, ∃ y < 2 ^ 32, es = ev5 k ρ (blk h hρ 0) C s S.a S.r dg q x ++ ev5 k ρ (blk h hρ 0) C s S.a S.r dg (q + 1024) y) ∧ T = t1672 (th h (blk h hρ 0) q) F N C q S ((C.nx s dg).ac q) ((C.nx s dg).ac (q + 1024)) (allD C - cumD C s (dg + 1))) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _ _ _ _).1
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1, t1612_next, hs0]
    refine Lw.ldS h hρ (n := B + 44) (o := 128) (x := fun i => [dg, allD C - cumD C s (dg + 1)].getD i 0) (by rw [win0 h _ (rk0 h hρ)]) (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, ?_, by simp, fun t' ht' _ hm => ?_⟩, by simp⟩) ?_
    · interval_cases i
      · exact ⟨by simpa using hM.w0, by simp; omega⟩
      · exact ⟨by simpa using hM.w1, by simp; omega⟩
    · rintro (hl' | hl')
      · exact wd_disj (by omega) l hl hl'
      · exact wd_disj (by omega) l hl hl'
    · obtain ⟨_, _, e⟩ := mine_heap h hm
      obtain ⟨_, _, e'⟩ := wd_mem.1 hl; rw [e'] at e; cases e
    · simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      have hz : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 0 x := ⟨0, by decide, hM.zero⟩
      have hz1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 136 x := ⟨_, by omega, hM.w2⟩
      refine Lw.turn h hρ (n := B + 42) rfl rfl (hR.mark _ (by omega)) (hR.id _ (by omega)) hr hdg hz hz1 fun x hx => ?_
      refine Lw.turn h hρ (n := B + 40) rfl rfl (hR.mark _ (by omega)) (hR.id _ (by omega)) hr hdg hz hz1 fun y hy => ?_
      exact .stop ⟨⟨x, hx, y, hy, by simp⟩, rfl⟩ (rest _ _ _ _).2
  · obtain ⟨⟨x, _, y, _, rfl⟩, _⟩ := hP
    exact fun e he => (List.mem_append.1 he).elim (ev5_own h hρ) (ev5_own h hρ)
  · have := (chosen h hρ hf hdg' ham hm hM.zero hM.w2 fun q hq => (hP q hq).1).1
    exact ⟨fun q hq q' hq' _ x hx y hy => this q hq q' hq' x hx y hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => this q hq q hq x hx y hy⟩
  · right
    obtain ⟨-, ⟨P, p1, p2, p3, p4⟩, own⟩ := chosen h hρ hf hdg' ham hm hM.zero hM.w2 fun q hq => (hP q hq).1
    have has {g v : Nat} (hv : ∃ q < 1024, .put (outw k ρ g) v ∈ es q) : M'.Has (outw k ρ g) v := by
      obtain ⟨q, hq, hx⟩ := hv; exact fun i l hl => hput q hq _ _ hx i l hl
    refine ⟨⟨3374, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' hM' (fun i hi l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) ⟨P, fun j hj => ⟨(p1 j hj).1, (p1 j hj).2.1, has (p1 j hj).2.2⟩, p2, fun hr j h1 h2 => ⟨(p3 hr j h1 h2).1, (p3 hr j h1 h2).2.1, has (p3 hr j h1 h2).2.2⟩, p4⟩ fun q hq => ?_⟩
    rotate_left
    · rcases own q hq x hx l hl' with ⟨o, ho⟩ | ⟨g, h1, h2, hg⟩
      · exact outw_wd h hρ (by omega) l hl ho
      · exact outw_disj h hρ (by omega) h2 (by omega) l hl hg
    rotate_right
    · rw [(hP q hq).2]; unfold t1672 T1672; exact ⟨_, rfl⟩
    · rw [hT'' q hq, (hP q hq).2]

/-- **A phase in which every thread stores one word, or none**, and comes to a barrier or its end. -/
theorem stores1 {n B b : Nat} {W M : Mem} {Ts Tn : Nat → Tree} {ad_ val : Nat → Nat} {on : Nat → Prop} [DecidablePred on] {site : Nat} {tau : Bool} (hM : Kept k d ρ (blk h hρ 0) W M)
    (hT : ∀ q < 1024, Ts q = (match tau with | true => Tree.tau | false => id) (if on q then .act (.st (.sp .shared) 4 (1280 + ad_ q) [val q]) fun _ => Tn q else Tn q)) (ha : ∀ q < 1024, on q → ad_ q + 4 ≤ 156416 ∧ ad_ q % 4 = 0) (hv : ∀ q < 1024, on q → val q < 2 ^ 32)
    (hdis : ∀ q < 1024, ∀ q' < 1024, on q → on q' → ad_ q = ad_ q' ∧ val q = val q' ∨ ad_ q + 4 ≤ ad_ q' ∨ ad_ q' + 4 ≤ ad_ q) (hbar : ∀ q < 1024, ∃ K, Tn q = .act (.bar site) K)
    (next : ∀ M' Ts, Kept k d ρ (blk h hρ 0) W M' → (∀ o, (∀ q < 1024, on q → ad_ q + 4 ≤ o ∨ o + 4 ≤ ad_ q) → ∀ v, Holds4 M (blk h hρ 0) o v → Holds4 M' (blk h hρ 0) o v) → (∀ q < 1024, on q → Holds4 M' (blk h hρ 0) (ad_ q) (val q)) →
      (∀ q < 1024, Ts q = (Tn q).next []) → Solo h hρ (B + 46) n (b + 1) M' Ts) : Solo h hρ (B + 46) (n + 1) b M Ts := by
  have hrest (q : Nat) (hq : q < 1024) : (Tn q).rests ∧ (Tn q).halts := by obtain ⟨K, e⟩ := hbar q hq; rw [e]; exact ⟨rfl, rfl⟩
  have mem {q : Nat} {e : Eff} (he : e ∈ if on q then [Eff.put (wd (blk h hρ 0) (ad_ q)) (val q)] else []) : on q ∧ e = .put (wd (blk h hρ 0) (ad_ q)) (val q) := by
    split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  refine Solo.phaseK h hρ (R := fun q l => on q ∧ l ∈ wd (blk h hρ 0) (ad_ q)) (A := fun _ => False) (B := B + 46) (fun q es T => q < 1024 ∧ es = (if on q then [.put (wd (blk h hρ 0) (ad_ q)) (val q)] else []) ∧ T = Tn q)
    hM (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    obtain ⟨K, e⟩ := hbar q hq
    suffices hg : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => on q ∧ l ∈ wd (blk h hρ 0) (ad_ q)) (fun _ => False) [] (0 + 1024 * 0) 0 (if on q then .act (.st (.sp .shared) 4 (1280 + ad_ q) [val q]) fun _ => Tn q else Tn q) by cases tau <;> exact hg
    split
    · refine Free.st' (st_into h hρ rfl (by have := ha q hq ‹_›; simp; omega) (by simp) (by have := ha q hq ‹_›; simp <;> omega) fun i hi l hl => ⟨‹_›, ?_⟩) fun _ => by rw [e]; exact .inl rfl
      obtain rfl : i = 0 := by simpa using hi
      exact hl
    · rw [e]; exact .inl rfl
  · refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = (if on q then [.put (wd (blk h hρ 0) (ad_ q)) (val q)] else []) ∧ T = Tn q) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2.2]; exact (hrest q hT.1).2
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1]
    suffices hg : ∀ {rd}, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q' (fun es T => q' < 1024 ∧ es = (if on q' then [.put (wd (blk h hρ 0) (ad_ q')) (val q')] else []) ∧ T = Tn q') (B + 44) [] (if on q' then .act (.st (.sp .shared) 4 (1280 + ad_ q') [val q']) fun _ => Tn q' else Tn q') by
      cases tau
      · exact hg.mono (by omega)
      · exact .tau hg
    intro rd
    by_cases ho : on q'
    · simp only [ho, ↓reduceIte]
      have := ha q' hq1 ho
      refine Lw.stS h hρ (n := B + 43) rfl (by simp; omega) (by simp) (by simp <;> omega) (.stop ⟨hq1, ?_, rfl⟩ (hrest q' hq1).1)
      simp only [List.length_cons, List.length_nil, show List.range (0 + 1) = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, List.nil_append, Nat.mod_eq_of_lt (hv q' hq1 ho)]
    · simp only [ho, ↓reduceIte]
      exact .stop ⟨hq1, rfl, rfl⟩ (hrest q' hq1).1
  · rw [hP.2.1]; intro e he
    obtain ⟨_, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => ⟨_, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).2.1] at hx; rw [(hP q' hq').2.1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      rcases hdis q hq q' hq' h1 h2 with ⟨e1, e2⟩ | e
      · exact .inr ⟨by rw [e1], e2⟩
      · exact .inl (wd_disj e)
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨site, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' hM' (fun o ho v hv => hv.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun q hq hon => ?_) fun q hq => ?_⟩
    · rw [(hP q hq).2.2]; exact hbar q hq
    · rw [(hP q hq).2.1] at hx
      obtain ⟨h1, rfl⟩ := mem hx
      exact wd_disj (o := o) (o' := ad_ q) (by have := ho q hq h1; omega) l hl hl'
    · have hx : .put (wd (blk h hρ 0) (ad_ q)) (val q) ∈ es q := by rw [(hP q hq).2.1, ite_eq_left hon]; exact .head _
      exact fun j hj => hput q hq _ _ hx j _ (by simp [wd, hj])
    · rw [hT'' q hq, (hP q hq).2.2]
end
end Lachesis.TopK
