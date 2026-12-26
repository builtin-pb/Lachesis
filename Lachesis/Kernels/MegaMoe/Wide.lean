import Kernels.MegaMoe.IvT
import Kernels.MegaMoe.Spin

/-! # The ranges of a thread's numbers, wherever it is -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec Iv World

set_option maxRecDepth 100000

/-- The conditions of the branches passed since the last head, all of them. -/
def condsW (p : Nat) : List Term := (lines p).filterMap fun q => match line q with
  | (some (c, true), .bra _) => (look (bankAt q) c).bind fun t => bif t.avoids (ans q 0) (ans p 8) then some t else none
  | _ => none

/-- The warps that come to a line. -/
def warpsAt (p : Nat) : Iv := match rolesAt p with
  | [] => Iv.upto 15
  | j :: js => ⟨0, js.foldl (fun a j => Nat.min a (j / 2)) (j / 2), js.foldl (fun a j => Nat.max a (j / 2)) (j / 2), 1, 0⟩

/-- What is known of a number at line `p`: `T` tells of those of many values. -/
def rngs (T : List (Nat × Iv)) (p v : Nat) : Option Iv :=
  bif Nat.beq v 1036 then some ⟨1, 0, 0, 0, 0⟩ else bif Nat.beq v 4 then some ⟨2, 0, 0, 0, 0⟩ else bif Nat.beq v 0 then some (Iv.upto 1) else bif Nat.beq v 1 then some (Iv.upto 511)
  else bif Nat.beq v 2 then some (Iv.upto 31) else bif Nat.beq v 284 then some (warpsAt p)
  else match T.find? fun x => Nat.beq x.1 v with
    | some x => some x.2
    | none => bif Nat.beq v 3 then some (Iv.upto 147) else (small v).map Iv.upto

/-- What the branches passed since the last head tell. -/
def consAt (T : List (Nat × Iv)) (p : Nat) : List Con := (condsW p).flatMap fun c => cons (ivT (rngs T p) 40 []) false (strip (expand [] p 40 c))
/-- What leaving line `p` for `q` tells. -/
def consTo (T : List (Nat × Iv)) (p q : Nat) : List Con := match line p with
  | (some (c, true), .bra t) => (match look (bankAt p) c with
    | some c => bif Nat.beq t q then (bif Nat.beq (p + 1) q then [] else cons (ivT (rngs T p) 40 []) true (strip (expand [] p 40 c))) else cons (ivT (rngs T p) 40 []) false (strip (expand [] p 40 c))
    | none => [])
  | _ => []
def rngAt (T : List (Nat × Iv)) (p : Nat) (cs : List Con) (t : Term) : Option Iv := ivT (rngs T p) 60 (consAt T p ++ cs) (strip (expand [] p 40 t))

/-- What is known besides at the lines of a block, by its head. -/
def factsAt (F : List (Nat × List (Nat × Iv))) (p : Nat) : List (Nat × Iv) := match F.find? fun x => Nat.beq x.1 (headOf p) with | some x => x.2 | none => []
def allAt (F : List (Nat × List (Nat × Iv))) (T : List (Nat × Iv)) (p : Nat) : List (Nat × Iv) := factsAt F p ++ T
/-- A term's range on going from `p` to `q`. -/
def goesIn (F : List (Nat × List (Nat × Iv))) (T : List (Nat × Iv)) (p q : Nat) (t : Term) (i : Iv) : Bool := (rngAt (allAt F T p) p (consTo (allAt F T p) p q) t).any (·.le i)

/-- A number's range holds: at 0, and whatever it is given. -/
def rangeOk (F : List (Nat × List (Nat × Iv))) (T : List (Nat × Iv)) (x : Nat × Iv) : Bool := Nat.beq x.2.b 0 && Nat.beq x.2.lo 0 && Nat.beq x.2.r 0 &&
  bif Nat.blt x.1 100000 then Nat.ble 100 x.1 && Nat.beq ((x.1 - 100) % 8) 0 && Nat.ble 118 ((x.1 - 100) / 8) && (match raw ((x.1 - 100) / 8) with | some t => (rngAt (allAt F T ((x.1 - 100) / 8)) ((x.1 - 100) / 8) [] t).any (·.le x.2) | none => false)
  else match headOfVar x.1 with
    | some q => (predT q).all fun p => Nat.ble 118 p && (match (edge p q).find? fun y => Nat.beq y.1 x.1 with | some (_, some t) => sameT t (.var x.1) || goesIn F T p q t x.2 | _ => false)
    | none => false
/-- What is known at a head holds on every way to it. -/
def factOk (F : List (Nat × List (Nat × Iv))) (T : List (Nat × Iv)) (f : Nat × List (Nat × Iv)) : Bool := Nat.ble 118 f.1 && f.2.all fun x => (Nat.blt x.1 1044 || Nat.ble 100000 x.1) &&
  (predT f.1).all fun p => Nat.ble 118 p && (match (edge p f.1).find? fun y => Nat.beq y.1 x.1 with | some (_, some t) => goesIn F T p f.1 t x.2 | some _ => false | none => !ownBy f.1 x.1 && goesIn F T p f.1 (.var x.1) x.2)
/-- A range that must be shown otherwise. -/
def givenOk (x : Nat × Iv) : Bool := Nat.beq x.2.b 0 && Nat.beq x.2.lo 0 && Nat.beq x.2.r 0 && Nat.ble 5 x.1

/-- Where a thread counts from. -/
def starts (k : KLaunch) (t : Thread k) : Nat → Nat
  | 1 => bufA k
  | 2 => t.1.val % 2 * 2 ^ 24
  | _ => 0

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem starts_two (t : Thread k) : starts k t 2 = t.1.val % 2 * 2 ^ 24 := by unfold starts; rfl
theorem starts_one (t : Thread k) : starts k t 1 = bufA k := by unfold starts; rfl
theorem starts_ok (W : World k d C) (t : Thread k) : Starts (starts k t) where
  zero := rfl
  room := fun {b w x} h => by
    unfold cap at h
    simp only [Bool.cond_eq_ite, beq_dec, ble_dec, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i h0; subst h0; simpa [starts] using h
    · split at h
      · rename_i h1; obtain ⟨rfl, rfl⟩ := h1
        have := (buf_room W).2.1
        change bufA k + x < _
        omega
      · split at h
        · rename_i h1; obtain ⟨rfl, h2⟩ := h1
          have : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h2
          change t.1.val % 2 * 2 ^ 24 + x < _
          omega
        · omega

/-- The ranges `G` hold of what a thread's numbers become before `i`. -/
def Given (W : World k d C) (G : List (Nat × Iv)) (t : Thread k) (i : Nat) : Prop := ∀ j < i, ∀ x ∈ G, W.ρ t (j + 1) x.1 ≠ W.ρ t j x.1 → InIv (starts k t) (W.ρ t (j + 1) x.1) x.2

theorem avoid_more {t : Term} {lo lo' hi : Nat} (ht : t.avoids lo hi = true) (hl : lo ≤ lo') : t.avoids lo' hi = true := by
  induction t with
  | lit => rfl
  | var v => simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at ht ⊢; omega
  | unary o x ih => exact ih ht
  | part x a b ih => exact ih ht
  | disp x a b ih => exact ih ht
  | binary o x y i1 i2 => simp only [Term.avoids, Bool.and_eq_true] at ht ⊢; exact ⟨i1 ht.1, i2 ht.2⟩
  | ternary o x y z i1 i2 i3 => simp only [Term.avoids, Bool.and_eq_true] at ht ⊢; exact ⟨⟨i1 ht.1.1, i2 ht.1.2⟩, i3 ht.2⟩

section
variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {i p q : Nat}
include T

theorem Way.passedW (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) : ∀ c ∈ condsW p, c.eval (ρ i) = 0 ∧ c.avoids (ans p 0) (ans p 8) = true := by
  intro c hc
  unfold condsW lines at hc
  simp only [List.mem_filterMap, List.mem_map, List.mem_range] at hc
  obtain ⟨q, ⟨j, hj, rfl⟩, hc⟩ := hc
  obtain ⟨h1, h2, h3, h4⟩ := T.at_ hi hp hl (q := headOf p + j) (by omega) (by omega)
  split at hc
  · rename_i r t hq
    obtain ⟨u, hu, hc⟩ := Option.bind_eq_some_iff.1 hc
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · rename_i hb
      cases hc
      have N := T.nx h3
      refine ⟨?_, avoid_more hb (by unfold ans; omega)⟩
      rw [T.still' hi hp hl (by omega) (by omega) hb]
      obtain ⟨v, h5, h6, -⟩ := N.branch (by rw [h2]; exact hq)
      have h7 := N.on.2 (by rw [h2]; exact hu)
      rw [h5] at h7
      rw [← Option.some.inj h7]
      by_contra hv
      rw [h4, ite_eq_left hv] at h6
      have h8 := List.all_eq_true.1 targets _ (List.mem_range.2 (by omega : headOf p + j < len))
      rw [hq] at h8
      simp only at h8
      rw [← h6] at h8
      exact absurd (no_head (p := p) (q := headOf p + j + 1) (by omega) (by omega)) (by intro hn; rw [hn] at h8; cases h8)
    · cases hc
  · cases hc
end

theorem expand_same {σ : Valuation} {ks : List Nat} {p : Nat} (h : ∀ v t, meant ks p v = some t → σ v = t.eval σ) : ∀ (n : Nat) (t : Term), (expand ks p n t).eval σ = t.eval σ
  | 0, t => by unfold expand; rfl
  | n + 1, t => by
    cases t with
    | lit => rfl
    | var v =>
      unfold expand
      cases hm : meant ks p v with
      | none => rfl
      | some u => simp only [expand_same h n u]; exact (h v u hm).symm
    | unary o x => simp only [expand, Term.eval, expand_same h n x]
    | part x a b => simp only [expand, Term.eval, expand_same h n x]
    | disp x a b => simp only [expand, Term.eval, expand_same h n x]
    | binary o x y => simp only [expand, Term.eval, expand_same h n x, expand_same h n y]
    | ternary o x y w => simp only [expand, Term.eval, expand_same h n x, expand_same h n y, expand_same h n w]

theorem meant_low {ks : List Nat} {p v : Nat} {t : Term} (h : meant ks p v = some t) : v < ans p 0 ∧ t.avoids (ans p 0) (ans p 8) = true := by
  unfold meant at h
  simp only [Bool.cond_eq_ite] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, since, ble_dec, blt_dec, beq_dec, decide_eq_true_eq] at hc
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hav
      cases h
      exact ⟨by unfold ans; omega, avoid_more hav (by unfold ans; omega)⟩
    · cases h
  · cases h

/-- What is known of a thread's numbers `σ` at line `p`. -/
structure Known (β : Nat → Nat) (T : List (Nat × Iv)) (p : Nat) (σ : Valuation) : Prop where
  rng : ∀ v i, rngs T p v = some i → InIv β (σ v) i
  mean : ∀ v t, meant [] p v = some t → σ v = t.eval σ
  past : ∀ c ∈ condsW p, c.eval σ = 0

theorem Known.cons {β : Nat → Nat} (hb : Starts β) {T : List (Nat × Iv)} {p : Nat} {σ : Valuation} (h : Known β T p σ) {pos : Bool} {c : Term} (hc : c.eval σ ≠ 0 ↔ pos = true) : ∀ z ∈ MegaMoe.cons (ivT (rngs T p) 40 []) pos (strip (expand [] p 40 c)), z.Ok σ :=
  cons_ok hb (fun t i hi => ivT_ok hb h.rng 40 (by simp) hi) (by rw [strip_eval, expand_same h.mean]; exact hc)

theorem Known.at_ {β : Nat → Nat} (hb : Starts β) {T : List (Nat × Iv)} {p : Nat} {σ : Valuation} (h : Known β T p σ) {cs : List Con} (hcs : ∀ z ∈ cs, z.Ok σ) {t : Term} {i : Iv} (hr : rngAt T p cs t = some i) : InIv β (t.eval σ) i := by
  rw [← expand_same h.mean 40 t, ← strip_eval]
  refine ivT_ok hb h.rng 60 (fun z hz => ?_) hr
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨c, h1, h2⟩ := List.mem_flatMap.1 hz
    exact h.cons hb (by simp [h.past c h1]) z h2
  · exact hcs z hz

namespace World
theorem warp_iv (W : World k d C) {t : Thread k} {p : Nat} (h : (roleAt p).testBit (2 * wp t + rk t) = true) (hw : wp t < 16) : InIv (starts k t) (wp t) (warpsAt p) := by
  have hr := rk_lt t
  have hm : 2 * wp t + rk t ∈ rolesAt p := List.mem_filter.2 ⟨List.mem_range.2 (by omega), h⟩
  have hd : wp t = (2 * wp t + rk t) / 2 := by omega
  unfold warpsAt
  split
  · exact upto_ok (starts_ok W t) (by omega)
  · rename_i j js he
    rw [he] at hm
    have key : ∀ (js : List Nat) (a b : Nat), (∀ x ∈ js, js.foldl (fun a j => Nat.min a (j / 2)) a ≤ x / 2 ∧ x / 2 ≤ js.foldl (fun a j => Nat.max a (j / 2)) b) ∧ js.foldl (fun a j => Nat.min a (j / 2)) a ≤ a ∧ b ≤ js.foldl (fun a j => Nat.max a (j / 2)) b := by
      intro js
      induction js with
      | nil => intro a b; exact ⟨by simp, le_rfl, le_rfl⟩
      | cons y js ih =>
        intro a b
        obtain ⟨h1, h2, h3⟩ := ih (Nat.min a (y / 2)) (Nat.max b (y / 2))
        simp only [List.foldl_cons]
        refine ⟨fun x hx => ?_, h2.trans (Nat.min_le_left ..), (Nat.le_max_left ..).trans h3⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨h2.trans (Nat.min_le_right ..), (Nat.le_max_right ..).trans h3⟩
        · exact h1 x hx
    obtain ⟨h1, h2, h3⟩ := key js (j / 2) (j / 2)
    rcases List.mem_cons.1 hm with h4 | h4
    · exact inIv_of (starts_ok W t) (by rw [hd, h4]; exact h2) (by rw [hd, h4]; exact h3) Nat.modEq_one
    · have := h1 _ h4; exact inIv_of (starts_ok W t) (by omega) (by omega) Nat.modEq_one

/-- What the numbers of a thread are known to be at a line, given the ranges of those of many values; also once the line has given its answers. -/
theorem known {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 118 ≤ W.pc t i) {T : List (Nat × Iv)} {σ : Valuation} (hσ : ∀ v, v < ans (W.pc t i) 0 ∨ ans (W.pc t i) 8 ≤ v → σ v = W.ρ t i v)
    (hs : ∀ v n, small v = some n → σ v ≤ n) (hT : ∀ x ∈ T, InIv (starts k t) (σ x.1) x.2) : Known (starts k t) T (W.pc t i) σ where
  rng := fun v r hv => by
    have hb := starts_ok W t
    have T' := W.way t
    have hf := (fit hi.le hp (by omega)).1
    have ho : ∀ {v}, v ≤ 1040 → σ v = W.ρ t i v := fun {v} hv => hσ v (.inl (lt_of_le_of_lt hv (by unfold ans; have : 118 ≤ W.pc t i := h; omega)))
    unfold rngs at hv
    simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at hv
    split at hv
    · rename_i h1; subst h1; cases hv
      rw [ho (by omega), buf hi.le hp h (T'.pc_lt hi)]
      exact ⟨0, by rw [Nat.add_zero, starts_one], Nat.le_refl 0, Nat.le_refl 0, rfl⟩
    split at hv
    · rename_i h1; subst h1; cases hv
      rw [ho (by omega), (W.nx (List.getElem?_eq_getElem hi)).win, W.set.window t]
      exact ⟨0, by rw [Nat.add_zero, starts_two], Nat.le_refl 0, Nat.le_refl 0, rfl⟩
    split at hv
    · rename_i h1; subst h1; cases hv
      rw [ho (by omega), hf.base 0 rfl]; exact upto_ok hb (Nat.le_of_lt_succ (rk_lt t))
    split at hv
    · rename_i h1; subst h1; cases hv
      rw [ho (by omega), hf.base 1 rfl]
      refine upto_ok hb ?_
      change 32 * wp t + ln t ≤ 511
      have := W.wp_lt t; have := ln_lt t; omega
    split at hv
    · rename_i h1; subst h1; cases hv
      rw [ho (by omega), hf.base 2 rfl]; exact upto_ok hb (Nat.le_of_lt_succ (ln_lt t))
    split at hv
    · rename_i h1; subst h1; cases hv
      rw [ho (by omega), hf.base 284 rfl]; exact warp_iv W (role hi hp (by omega)) (W.wp_lt t)
    split at hv
    · rename_i x hx; cases hv
      have h1 := List.find?_some hx
      simp only [beq_dec, decide_eq_true_eq] at h1; subst h1
      exact hT x (List.mem_of_find?_eq_some hx)
    · split at hv
      · rename_i h1; subst h1; cases hv
        rw [ho (by omega), ((W.tape t).inv hi.le).2.2 3 (by decide)]
        change InIv _ (((env k d t).start.regs 3).getD 0) _
        rw [W.set.initial t]
        exact upto_ok hb (Nat.le_of_lt_succ (W.set.cta t))
      · obtain ⟨n, h1, rfl⟩ := Option.map_eq_some_iff.1 hv
        exact upto_ok hb (hs v n h1)
  mean := fun v u hm => by
    obtain ⟨h1, h2⟩ := meant_low hm
    rw [hσ v (.inl h1), eval_avoids hσ u h2]
    exact (W.way t).meant_ok (W.set.hmap t) hi.le rfl ((W.way t).pc_lt hi) (by simp [asked]) hm
  past := fun c hc => by
    obtain ⟨h1, h2⟩ := (W.way t).passedW hi.le rfl ((W.way t).pc_lt hi) c hc
    rw [eval_avoids hσ c h2]; exact h1

/-- **The ranges hold wherever a thread is**, if the numbers given it are in theirs. -/
theorem wide {F : List (Nat × List (Nat × Iv))} {T G : List (Nat × Iv)} (hF : (F.all fun x => factOk F (T ++ G) x) = true) (hT : (T.all fun x => rangeOk F (T ++ G) x) = true) (hG : (G.all givenOk) = true) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hg : Given W G t i) :
    (∀ x ∈ T ++ G, InIv (starts k t) (W.ρ t i x.1) x.2) ∧ (W.pc t i < len → ∀ x ∈ factsAt F (W.pc t i), InIv (starts k t) (W.ρ t i x.1) x.2) := by
  have hb := starts_ok W t
  have T' := W.way t
  have zero : ∀ x ∈ T ++ G, 5 ≤ x.1 ∧ InIv (starts k t) 0 x.2 := by
    intro x hx
    have h1 : (x.2.b = 0 ∧ x.2.lo = 0 ∧ x.2.r = 0) ∧ 5 ≤ x.1 := by
      rcases List.mem_append.1 hx with hx | hx
      · have h := List.all_eq_true.1 hT x hx
        unfold rangeOk at h
        simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        refine ⟨⟨h1, h2, h3⟩, ?_⟩
        by_contra hc
        rw [blt_dec, decide_eq_true (by omega), Bool.cond_true, ble_dec, decide_eq_false (by omega)] at h4
        simp at h4
      · have h := List.all_eq_true.1 hG x hx
        unfold givenOk at h
        simp only [Bool.and_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h
        exact ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h1
    exact ⟨h4, 0, by rw [h1]; rfl, by omega, Nat.zero_le _, by rw [h3]⟩
  have fact : ∀ {p : Nat} {x : Nat × Iv}, x ∈ factsAt F p → ∃ l, factOk F (T ++ G) (headOf p, l) = true ∧ x ∈ l := fun {p x} hx => by
    unfold factsAt at hx
    split at hx
    · rename_i y hy
      have h1 := List.find?_some hy
      simp only [beq_dec, decide_eq_true_eq] at h1
      exact ⟨y.2, by have := List.all_eq_true.1 hF y (List.mem_of_find?_eq_some hy); rw [← h1]; exact this, hx⟩
    · cases hx
  have away : ∀ {p : Nat} {x : Nat × Iv}, x ∈ factsAt F p → 118 ≤ headOf p ∧ (x.1 < 1044 ∨ 100000 ≤ x.1) := fun {p x} hx => by
    obtain ⟨l, h1, h2⟩ := fact hx
    unfold factOk at h1
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
    have h3 := List.all_eq_true.1 h1.2 x h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h3
    exact ⟨h1.1, h3.1⟩
  induction i with
  | zero =>
    refine ⟨fun x hx => ?_, fun _ x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := zero x hx
      rw [T'.start.2]
      by_cases h4 : x.1 = 4
      · omega
      · simp only [first, show ¬x.1 < 4 by omega, h4, ite_false]; exact h2
    · exfalso
      have h1 := (away hx).1
      have h2 := headOf_le (W.pc t 0)
      have h3 : W.pc t 0 = 0 := T'.pc0
      omega
  | succ j ih =>
    have hj : j < (W.runs t).length := hi
    obtain ⟨ih, ihF⟩ := ih hj.le (hp.mono (Nat.le_succ j)) fun m hm => hg m (by omega)
    have N := T'.nx hj
    have ihF := ihF N.lt
    have hpj : W.Past t j := hp.mono (Nat.le_succ j)
    have unowned : ∀ v < 100000, W.ρ t (j + 1) v = bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) v := fun v hv => by
      rw [T'.move hj, enter_other fun B hB => ?_]
      rcases T'.goes hj with h1 | ⟨h1, -⟩
      · rw [h1, show cutOf len = none by decide +kernel] at hB; cases hB
      · by_contra ho
        have := T'.owned (q := W.pc t (j + 1)) (v := v) (by unfold ownBy; rw [show cutOf (W.pc t (j + 1)) = some B from hB]; exact Bool.eq_true_of_not_eq_false ho) (N.on.1.next h1).2.1
        omega
    have new : ∀ x ∈ G, InIv (starts k t) (W.ρ t (j + 1) x.1) x.2 := fun x hx => by
      by_cases he : W.ρ t (j + 1) x.1 = W.ρ t j x.1
      · rw [he]; exact ih x (List.mem_append_right _ hx)
      · exact hg j (Nat.lt_succ_self j) x hx he
    have lowA : ∀ v, v < ans (W.pc t j) 8 → v < 100000 := fun v hv => by have := N.lt; change v < ans (W.st t j).pc 8 at hv; unfold ans at hv; unfold len at this; omega
    have ihA : ∀ x ∈ allAt F (T ++ G) (W.pc t j), InIv (starts k t) (W.ρ t j x.1) x.2 := fun x hx => (List.mem_append.1 hx).elim (ihF x) (ih x)
    -- once the line has given its answers
    have given : ∀ x ∈ T ++ G, InIv (starts k t) (bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) x.1) x.2 := by
      intro x hx
      by_cases hr : ans (W.pc t j) 0 ≤ x.1 ∧ x.1 < ans (W.pc t j) 8
      · rcases List.mem_append.1 hx with hx' | hx'
        · have ok := List.all_eq_true.1 hT x hx'
          unfold rangeOk at ok
          have hvl : x.1 < 100000 := by have := N.lt; change ans (W.st t j).pc 0 ≤ x.1 ∧ x.1 < ans (W.st t j).pc 8 at hr; unfold ans at hr; unfold len at this; omega
          rw [blt_dec, decide_eq_true hvl, Bool.cond_true] at ok
          simp only [Bool.and_eq_true, ble_dec, beq_dec, decide_eq_true_eq] at ok
          obtain ⟨-, ⟨⟨o1, o2⟩, o3⟩, o4⟩ := ok
          have hp' : (x.1 - 100) / 8 = W.pc t j := by unfold ans at hr; omega
          rw [hp'] at o3 o4
          split at o4
          · rename_i tm htm
            obtain ⟨y, h1, h2⟩ := (Option.any_eq_true _ _).1 o4
            have hv : x.1 = ans (W.pc t j) 0 := by unfold ans at hr ⊢; omega
            have hx := raw_ok N htm
            simp only [bump, hr, and_self, ite_true]
            rw [hv, Nat.sub_self, hx]
            exact le_ok ((known hj hpj o3 (fun _ _ => rfl) (fit hj.le hpj (by omega)).1.small ihA).at_ hb (by simp) h1) h2
          · cases o4
        · rw [← unowned _ (lowA _ hr.2)]; exact new x hx'
      · simp only [bump, hr, ite_false]; exact ih x hx
    have still : ∀ x ∈ factsAt F (W.pc t j), bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) x.1 = W.ρ t j x.1 := fun x hx => by
      obtain ⟨h1, h2⟩ := away hx
      have h3 := headOf_le (W.pc t j)
      have h4 := N.lt
      simp only [bump]
      refine ite_eq_right ?_
      change (W.st t j).pc < len at h4
      change 118 ≤ headOf (W.st t j).pc at h1
      change headOf (W.st t j).pc ≤ (W.st t j).pc at h3
      change ¬(ans (W.st t j).pc 0 ≤ x.1 ∧ x.1 < ans (W.st t j).pc 8)
      unfold ans; unfold len at h4; omega
    have moves : ∀ {t' : Term} {i' : Iv} {q : Nat}, W.pc t (j + 1) = q → 118 ≤ W.pc t j → goesIn F (T ++ G) (W.pc t j) q t' i' = true → InIv (starts k t) (t'.eval (bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j))) i' := by
      intro t' i' q hq h5 h6
      subst hq
      have hK : Known (starts k t) (allAt F (T ++ G) (W.pc t j)) (W.pc t j) (bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j)) := by
        refine known hj hpj h5 (fun v hv => ?_) (fun v n hv => ?_) fun x hx => (List.mem_append.1 hx).elim (fun hx => by rw [still x hx]; exact ihF x hx) (given x)
        · simp only [bump, show ¬(ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8) by omega, ite_false]
        · by_cases hr : ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8
          · rw [← unowned _ (lowA _ hr.2)]
            exact (fit hi hp (T'.past23 (i := j) hj.le (le_trans (by decide) h5) (m := j + 1) (by omega) hi)).1.small v n hv
          · simp only [bump, hr, ite_false]; exact (fit hj.le hpj (le_trans (by decide) h5)).1.small v n hv
      obtain ⟨y, h8, h9⟩ := (Option.any_eq_true _ _).1 h6
      refine le_ok (hK.at_ hb (fun z hz => ?_) h8) h9
      unfold consTo at hz
      split at hz
      swap
      · cases hz
      rename_i r q0 hl
      split at hz
      swap
      · cases hz
      rename_i c hc
      obtain ⟨v, b1, b2, -⟩ := N.branch hl
      have b3 := N.on.2 hc
      rw [b1] at b3
      have b4 : c.eval (bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j)) = v := by
        rw [Option.some.inj b3]
        refine eval_avoids (lo := ans (W.pc t j) 0) (hi := ans (W.pc t j) 8) (fun u hu => ?_) c (N.on.1.fine.clear r c hc)
        simp only [bump, show ¬(ans (W.pc t j) 0 ≤ u ∧ u < ans (W.pc t j) 8) by omega, ite_false]
      simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at hz
      split at hz
      · rename_i b5
        split at hz
        · cases hz
        · rename_i b6
          refine hK.cons hb (by rw [b4]; simp only [iff_true]; intro h0; rw [h0] at b2; simp only [ne_eq, not_true, ite_false] at b2; exact b6 b2.symm) z hz
      · rename_i b5
        refine hK.cons hb (by rw [b4]; simp only [Bool.false_eq_true, iff_false, ne_eq, not_not]; by_contra h0; rw [ite_eq_left h0] at b2; exact b5 b2.symm) z hz
    refine ⟨fun x hx => ?_, fun hq x hx => ?_⟩
    · by_cases ho : ownBy (W.pc t (j + 1)) x.1 = true
      · rcases T'.goes hj with h1 | ⟨h1, -⟩
        · unfold ownBy at ho; rw [show W.pc t (j + 1) = len from h1, show cutOf len = none by decide +kernel] at ho; cases ho
        · have hq := (N.on.1.next h1).2.1
          have h2 := own_head ho hq
          have h3 := T'.owned ho hq
          rcases List.mem_append.1 hx with hx' | hx'
          swap
          · exact new x hx'
          have ok := List.all_eq_true.1 hT x hx'
          unfold rangeOk at ok
          rw [blt_dec, decide_eq_false (by omega), Bool.cond_false, h2, Bool.and_eq_true] at ok
          have ok := ok.2
          simp only at ok
          have hc' : (cutOf (W.pc t (j + 1))).isSome := by unfold ownBy at ho; split at ho <;> [(rename_i B hB; rw [hB]; rfl); cases ho]
          have h4 := List.all_eq_true.1 ok _ (predT_ok N.lt h1 hc')
          rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
          obtain ⟨h5, h6⟩ := h4
          split at h6
          · rename_i w tm hf
            have h7 := List.find?_some hf
            rw [Nat.beq_eq] at h7
            simp only at h7; subst h7
            rw [T'.enters hj (List.mem_of_find?_eq_some hf)]
            rw [Bool.or_eq_true] at h6
            rcases h6 with h6 | h6
            · obtain rfl := sameT_eq h6
              exact given x hx
            · exact moves rfl h5 h6
          · cases h6
      · have : W.ρ t (j + 1) x.1 = bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) x.1 := by
          rw [T'.move hj, enter_other fun B hB => ?_]
          have ho := Bool.eq_false_iff.2 ho
          unfold ownBy at ho; rw [show cutOf (W.pc t (j + 1)) = some B from hB] at ho; exact ho
        rw [this]; exact given x hx
    · have hq := hq
      have h9 := (T'.goes hj).resolve_left (by change W.pc t (j + 1) < len at hq; change ¬W.pc t (j + 1) = len; omega)
      cases hc : cutOf (W.pc t (j + 1)) with
      | none =>
        have h10 : W.pc t (j + 1) = W.pc t j + 1 := h9.2 hc
        have h11 : headOf (W.pc t (j + 1)) = headOf (W.pc t j) := by
          rw [h10]; rw [h10] at hc
          conv_lhs => unfold headOf
          rw [hc]
        have hx' : x ∈ factsAt F (W.pc t j) := by unfold factsAt at hx ⊢; rw [← h11]; exact hx
        rw [T'.move hj, enter_other fun B hB => by rw [show cutOf (W.pc t (j + 1)) = some B from hB] at hc; cases hc]
        exact (still x hx').symm ▸ ihF x hx'
      | some B =>
        obtain ⟨l, h1, h2⟩ := fact hx
        have h12 : headOf (W.pc t (j + 1)) = W.pc t (j + 1) := by
          generalize W.pc t (j + 1) = q at hc
          cases q with
          | zero => rfl
          | succ q => unfold headOf; rw [hc]
        rw [h12] at h1
        have hlow := (away hx).2
        unfold factOk at h1
        rw [Bool.and_eq_true] at h1
        have h3 := List.all_eq_true.1 h1.2 x h2
        rw [Bool.and_eq_true] at h3
        have h4 := List.all_eq_true.1 h3.2 _ (predT_ok N.lt h9.1 (by change (cutOf (W.pc t (j + 1))).isSome; rw [hc]; rfl))
        rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
        obtain ⟨h5, h6⟩ := h4
        have h5' : 118 ≤ W.pc t j := h5
        split at h6
        · rename_i w tm hf
          have h7 := List.find?_some hf
          rw [Nat.beq_eq] at h7
          simp only at h7; subst h7
          rw [T'.enters hj (List.mem_of_find?_eq_some hf)]
          exact moves rfl h5 h6
        · cases h6
        · rw [Bool.and_eq_true, Bool.not_eq_true'] at h6
          rw [T'.move hj, enter_other fun B hB => by have := h6.1; unfold ownBy at this; rw [show cutOf (W.pc t (j + 1)) = some B from hB] at this; exact this]
          exact moves (t' := .var x.1) rfl h5 h6.2
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.wide
