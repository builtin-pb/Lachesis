import Kernels.Llama4Routing.Sites

/-! # What is in a thread's trace -/

namespace Lachesis.Llama4Routing
open Front

variable (k : KLaunch) (c t : Nat) (A : Nat → List Nat)

/-- What the thread was told at label `σ`, a number. -/
def ans (σ : Nat) : Nat := (A σ).headD 0

/-- The expert of the thread's token `j` in iteration `it`, in block `b`, and the token's rank. -/
def got (it b j : Nat) : Nat × Nat :=
  if tok t b j < tokens k then (ident (ans A (base it + 3 + 2 * j)), if Local k (ident (ans A (base it + 3 + 2 * j))) then ans A (base it + 4 + 2 * j) else 0) else (0, 0)

/-- The place of the thread's token `j`. -/
def placed (it b j : Nat) : Nat := min (places k - 1) ((ans A (base it + 25 + 2 * j) + (got k t A it b j).2) % 2 ^ 32)

def tickE (it b j p m : Nat) : List Entry :=
  if tok t b j < tokens k then
    ⟨base it + 3 + 2 * j, p, m, .act (.ld 2 [half k (tok t b j)]) (A (base it + 3 + 2 * j))⟩ ::
      (if Local k (got k t A it b j).1 then [⟨base it + 4 + 2 * j, p, m, .act (.atom (sh countVar c (got k t A it b j).1) 1) (A (base it + 4 + 2 * j))⟩] else [])
  else []

def seekE (it b j p m : Nat) : List Entry :=
  if tok t b j < tokens k then
    if Local k (got k t A it b j).1 then [⟨base it + 25 + 2 * j, p, m, .act (.ld 4 [sh tileVar c (got k t A it b j).1]) (A (base it + 25 + 2 * j))⟩, ⟨base it + 26 + 2 * j, p, m, .free (TokenRegion k (tok t b j) (some (placed k t A it b j))) noWords⟩]
    else [⟨base it + 26 + 2 * j, p, m, .free (TokenRegion k (tok t b j) none) noWords⟩]
  else []

def tallyE (it p m : Nat) : List Entry :=
  if t < experts k then
    [⟨base it + 20, p, m, .act (.ld 4 [sh countVar c t]) (A (base it + 20))⟩, ⟨base it + 21, p, m, .act (.atom (word k .counts (experts k + t)) (ans A (base it + 20) % 2 ^ 32)) (A (base it + 21))⟩,
      ⟨base it + 22, p, m, .act (.ld 4 [sh offsetVar c t]) (A (base it + 22))⟩, ⟨base it + 23, p, m, .act (.st (sh tileVar c t) ((ans A (base it + 22) + ans A (base it + 21)) % 2 ^ 32)) (A (base it + 23))⟩]
  else []

/-- The entries of iteration `it` after its first barrier. -/
def bodyE (it b p m : Nat) : List Entry :=
  (if t < experts k then [⟨base it + 1, p, m, .act (.st (sh countVar c t) 0) (A (base it + 1))⟩] else []) ++
  [⟨base it + 2, p, m, .act (.bar PC.countsCleared) (A (base it + 2))⟩] ++ (List.range 8).flatMap (tickE k c t A it b · (p + 1) (m + 1)) ++
  [⟨base it + 19, p + 1, m + 1, .act (.bar PC.countsReady) (A (base it + 19))⟩] ++ tallyE k c t A it (p + 2) (m + 2) ++
  [⟨base it + 24, p + 2, m + 2, .act (.bar PC.placesReady) (A (base it + 24))⟩] ++ (List.range 8).flatMap (seekE k c t A it b · (p + 3) (m + 3))

variable {k c t A}

theorem tick_run {it b j p m : Nat} {K} : (tick k c t it b j K).run A p m = tickE k c t A it b j p m ++ (K (got k t A it b j)).run A p m := by
  unfold tick tickE got
  split
  · simp only [Tree.run, ans]
    split
    · rename_i h2
      simp only [Tree.run, List.cons_append, List.nil_append, Act.bars, Act.meets, Nat.add_zero, h2, ↓reduceIte]
    · rename_i h2
      simp only [List.cons_append, List.nil_append, Act.bars, Act.meets, Nat.add_zero, h2, ↓reduceIte]
  · rfl

theorem look_run {it b j p m : Nat} {K : Tree} : (look k c t it b j (got k t A it b j) K).run A p m = seekE k c t A it b j p m ++ K.run A p m := by
  unfold look seekE
  split
  · split
    · simp only [Tree.run, List.cons_append, List.nil_append, Act.bars, Act.meets, Nat.add_zero, placed, ans]
    · simp only [Tree.run, List.cons_append, List.nil_append]
  · rfl

theorem ticks_run {it b p m : Nat} {K} : (ticks k c t it b K).run A p m = (List.range 8).flatMap (tickE k c t A it b · p m) ++ (K fun j : Fin 8 => got k t A it b j.val).run A p m := by
  unfold ticks
  simp only [tick_run]
  have : (![got k t A it b 0, got k t A it b 1, got k t A it b 2, got k t A it b 3, got k t A it b 4, got k t A it b 5, got k t A it b 6, got k t A it b 7] : Eight) = fun j : Fin 8 => got k t A it b j.val := by
    funext j; fin_cases j <;> rfl
  rw [this]
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.nil_append]

theorem looks_run {it b p m : Nat} {K : Tree} : (looks k c t it b (fun j : Fin 8 => got k t A it b j.val) K).run A p m = (List.range 8).flatMap (seekE k c t A it b · p m) ++ K.run A p m := by
  unfold looks
  have e (j : Fin 8) {p m : Nat} {K : Tree} : (look k c t it b j.val (got k t A it b j.val) K).run A p m = seekE k c t A it b j.val p m ++ K.run A p m := look_run
  rw [show (look k c t it b 0 _ _).run A p m = _ from e 0, show (look k c t it b 1 _ _).run A p m = _ from e 1, show (look k c t it b 2 _ _).run A p m = _ from e 2, show (look k c t it b 3 _ _).run A p m = _ from e 3,
    show (look k c t it b 4 _ _).run A p m = _ from e 4, show (look k c t it b 5 _ _).run A p m = _ from e 5, show (look k c t it b 6 _ _).run A p m = _ from e 6, show (look k c t it b 7 _ _).run A p m = _ from e 7]
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.nil_append]
  rfl

theorem body_run {it b p m : Nat} {K : Tree} : (body k c t it b K).run A p m = bodyE k c t A it b p m ++ K.run A (p + 3) (m + 3) := by
  have h1 {p m : Nat} : (Tree.act (base it + 24) (.bar PC.placesReady) fun _ => looks k c t it b (fun j : Fin 8 => got k t A it b j.val) K).run A p m = ⟨base it + 24, p, m, .act (.bar PC.placesReady) (A (base it + 24))⟩ :: ((List.range 8).flatMap (seekE k c t A it b · (p + 1) (m + 1)) ++ K.run A (p + 1) (m + 1)) := by
    simp only [Tree.run, looks_run, Act.bars, Act.meets]
  have h2 {p m : Nat} : (tally k c t it (.act (base it + 24) (.bar PC.placesReady) fun _ => looks k c t it b (fun j : Fin 8 => got k t A it b j.val) K)).run A p m =
      tallyE k c t A it p m ++ (Tree.act (base it + 24) (.bar PC.placesReady) fun _ => looks k c t it b (fun j : Fin 8 => got k t A it b j.val) K).run A p m := by
    unfold tally tallyE
    split
    · simp only [Tree.run, List.cons_append, List.nil_append, Act.bars, Act.meets, Nat.add_zero, ans]
    · rfl
  have h3 {p m : Nat} : (clear k c t it (.act (base it + 2) (.bar PC.countsCleared) fun _ => ticks k c t it b fun x => .act (base it + 19) (.bar PC.countsReady) fun _ => tally k c t it <| .act (base it + 24) (.bar PC.placesReady) fun _ => looks k c t it b x K)).run A p m =
      (if t < experts k then [⟨base it + 1, p, m, .act (.st (sh countVar c t) 0) (A (base it + 1))⟩] else []) ++ (Tree.act (base it + 2) (.bar PC.countsCleared) fun _ => ticks k c t it b fun x => .act (base it + 19) (.bar PC.countsReady) fun _ => tally k c t it <| .act (base it + 24) (.bar PC.placesReady) fun _ => looks k c t it b x K).run A p m := by
    unfold clear
    split
    · simp only [Tree.run, List.cons_append, List.nil_append, Act.bars, Act.meets, Nat.add_zero]
    · rfl
  unfold body bodyE
  rw [h3]
  simp only [Tree.run, ticks_run, Act.bars, Act.meets, h2]
  rw [show (looks k c t it b (fun j : Fin 8 => got k t A it b j.val) K).run A (p + 1 + 1 + 1) (m + 1 + 1 + 1) = _ from looks_run]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## The iterations -/

/-- The round in which iteration `it` clears its counts. -/
def Z (c it : Nat) : Nat := 4 * it + 2 + if c = 0 then 0 else 1

/-- The block of iteration `it`. -/
def blk (k : KLaunch) (c it : Nat) : Nat := c + it * k.grid.1

def startOf (k : KLaunch) (c it : Nat) : Nat := if blk k c it = 0 then Z c it else Z c it - 1

theorem start_next (hg : 0 < k.grid.1) (it : Nat) : startOf k c (it + 1) = Z c it + 3 := by
  have : blk k c (it + 1) ≠ 0 := by
    unfold blk; rw [Nat.succ_mul]; omega
  rw [startOf, ite_eq_right this]; unfold Z; omega

theorem last_mem {it p m : Nat} {x : Entry} (hx : x ∈ (last k it).run A p m) : x.item.bars = 1 := by
  unfold last at hx
  split at hx
  · simp [Tree.run] at hx
  · simp [Tree.run] at hx; subst hx; rfl

theorem iter_run {it m : Nat} {K : Tree} : ∃ m', ∃ l : List Entry, (∀ x ∈ l, x.item.bars = 1) ∧
    (iter k c t it (blk k c it) K).run A (startOf k c it) m = l ++ bodyE k c t A it (blk k c it) (Z c it) m' ++ K.run A (Z c it + 3) (m' + 3) := by
  unfold iter startOf
  split
  · exact ⟨m, [], by simp, by rw [List.nil_append]; exact body_run⟩
  · refine ⟨m + 1, [⟨base it, Z c it - 1, m, .act (.bar PC.reuse) (A (base it))⟩], by simp [Item.bars, Act.bars], ?_⟩
    have : Z c it - 1 + 1 = Z c it := by unfold Z; omega
    generalize Z c it = z at this ⊢
    have h := body_run (k := k) (c := c) (t := t) (A := A) (it := it) (b := blk k c it) (p := z) (m := m + 1) (K := K)
    simp only [Tree.run, Act.bars, Act.meets, this, List.cons_append, List.nil_append]
    rw [h]

theorem loop_mem (hg : 0 < k.grid.1) {x : Entry} : ∀ n it m, x ∈ (loop k c t n it).run A (startOf k c it) m →
    (∃ it', ∃ m', it ≤ it' ∧ blk k c it' < blocks k ∧ x ∈ bodyE k c t A it' (blk k c it') (Z c it') m') ∨ x.item.bars = 1
  | 0, it, m, hx => .inr (last_mem hx)
  | n + 1, it, m, hx => by
    unfold loop at hx
    split at hx
    · obtain ⟨m', l, hl, e⟩ := iter_run (k := k) (c := c) (t := t) (A := A) (it := it) (m := m) (K := loop k c t n (it + 1))
      rw [show (iter k c t it (c + it * k.grid.1) _).run A (startOf k c it) m = _ from e, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact .inr (hl x hx)
      · exact .inl ⟨it, m', le_rfl, by assumption, hx⟩
      · rw [← start_next hg] at hx
        rcases loop_mem hg n (it + 1) _ hx with ⟨it', m', h1, h2⟩ | h
        · exact .inl ⟨it', m', by omega, h2⟩
        · exact .inr h
    · exact .inr (last_mem hx)

theorem loop_has (hg : 0 < k.grid.1) {it' : Nat} (hb : blk k c it' < blocks k) : ∀ n it m, it ≤ it' → it' < it + n →
    ∃ m', ∀ x ∈ bodyE k c t A it' (blk k c it') (Z c it') m', x ∈ (loop k c t n it).run A (startOf k c it) m
  | 0, it, m, h1, h2 => by omega
  | n + 1, it, m, h1, h2 => by
    have hlt : c + it * k.grid.1 < blocks k := lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _) hb
    unfold loop
    rw [ite_eq_left hlt]
    obtain ⟨m', l, hl, e⟩ := iter_run (k := k) (c := c) (t := t) (A := A) (it := it) (m := m) (K := loop k c t n (it + 1))
    rw [show (iter k c t it (c + it * k.grid.1) _).run A (startOf k c it) m = _ from e]
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨m', fun x hx => by simp [hx]⟩
    · obtain ⟨m'', h⟩ := loop_has hg hb n (it + 1) (m' + 3) (by omega) (by omega)
      rw [start_next hg] at h
      exact ⟨m'', fun x hx => List.mem_append_right _ (h x hx)⟩

/-! ## Before them -/

variable (k t A) in
/-- What the expert's thread counted. -/
def cnt : Nat := if t < experts k then ans A 1 else 0
variable (k t A) in
/-- The sum of the tiles of the lanes up to `2 ^ i - 1` below. -/
def part : Nat → Nat
  | 0 => up k (cnt k t A)
  | i + 1 => plus (t % 32) (2 ^ i) (part i) (ans A (2 + i))
variable (k t A) in
/-- The expert's first tile. -/
def off : Nat := offset t ((A 9).getD 0 0) ((A 9).getD 1 0) ((A 9).getD 2 0) (part k t A 0) (part k t A 5)

/-- The tiles in use, by the sums that the thread loaded. -/
def tot (A : Nat → List Nat) : Nat := total ((A 9).getD 0 0) ((A 9).getD 1 0) ((A 9).getD 2 0) ((A 9).getD 3 0)

variable (k c t A) in
def headE : List Entry :=
  [⟨0, 0, 0, .act (.shfl PC.warp (t / 32) 0) (A 0)⟩] ++ (if t < experts k then [⟨1, 0, 1, .act (.ld 4 [word k .counts t]) (A 1)⟩] else []) ++
  [⟨2, 0, 1, .act (.shfl PC.scan1 (part k t A 0 % 2 ^ 32) (lower (t % 32) 1)) (A 2)⟩, ⟨3, 0, 2, .act (.shfl PC.scan2 (part k t A 1 % 2 ^ 32) (lower (t % 32) 2)) (A 3)⟩,
    ⟨4, 0, 3, .act (.shfl PC.scan4 (part k t A 2 % 2 ^ 32) (lower (t % 32) 4)) (A 4)⟩, ⟨5, 0, 4, .act (.shfl PC.scan8 (part k t A 3 % 2 ^ 32) (lower (t % 32) 8)) (A 5)⟩,
    ⟨6, 0, 5, .act (.shfl PC.scan16 (part k t A 4 % 2 ^ 32) (lower (t % 32) 16)) (A 6)⟩] ++
  (if t % 32 = 31 then [⟨7, 0, 6, .act (.st (sh tempVar c (t / 32)) (part k t A 5 % 2 ^ 32)) (A 7)⟩] else []) ++
  [⟨8, 0, 6, .act (.bar PC.sumsReady) (A 8)⟩, ⟨9, 1, 7, .act (.ld 4 [sh tempVar c 0, sh tempVar c 1, sh tempVar c 2, sh tempVar c 3]) (A 9)⟩] ++
  (if t < experts k then [⟨10, 1, 7, .act (.st (sh offsetVar c t) (off k t A * tile k % 2 ^ 32)) (A 10)⟩] else []) ++
  [⟨11, 1, 7, .act (.bar PC.offsetsReady) (A 11)⟩] ++
  (if c = 0 ∧ ans A 0 % 2 ^ 32 = 3 then [⟨12, 2, 8, .act (.elect PC.leader) (A 12)⟩] ++ (if k.leader c (t / 32) full % 32 = t % 32 then [⟨13, 2, 9, .free (SizeRegion k (tot A)) noWords⟩] else []) else []) ++
  (if t < experts k then [⟨14, 2, if c = 0 ∧ ans A 0 % 2 ^ 32 = 3 then 9 else 8, .free (TileRegion k c t (cnt k t A) (off k t A)) noWords⟩] else [])

theorem trace_run : ∃ m, (thread k c t).run A 0 0 = headE k c t A ++ (loop k c t (blocks k) 0).run A 2 m := by
  refine ⟨if c = 0 ∧ ans A 0 % 2 ^ 32 = 3 then 9 else 8, ?_⟩
  have h1 {p m : Nat} : (if t < experts k then .free 14 (TileRegion k c t (cnt k t A) (off k t A)) noWords (loop k c t (blocks k) 0) else loop k c t (blocks k) 0 : Tree).run A p m =
      (if t < experts k then [⟨14, p, m, .free (TileRegion k c t (cnt k t A) (off k t A)) noWords⟩] else []) ++ (loop k c t (blocks k) 0).run A p m := by
    split <;> simp only [Tree.run, List.cons_append, List.nil_append]
  have h2 : (rest k c t (ans A 0) (cnt k t A) (tot A) (off k t A)).run A 1 7 = [⟨11, 1, 7, .act (.bar PC.offsetsReady) (A 11)⟩] ++
      (if c = 0 ∧ ans A 0 % 2 ^ 32 = 3 then [⟨12, 2, 8, .act (.elect PC.leader) (A 12)⟩] ++ (if k.leader c (t / 32) full % 32 = t % 32 then [⟨13, 2, 9, .free (SizeRegion k (tot A)) noWords⟩] else []) else []) ++
      ((if t < experts k then [⟨14, 2, if c = 0 ∧ ans A 0 % 2 ^ 32 = 3 then 9 else 8, .free (TileRegion k c t (cnt k t A) (off k t A)) noWords⟩] else []) ++ (loop k c t (blocks k) 0).run A 2 (if c = 0 ∧ ans A 0 % 2 ^ 32 = 3 then 9 else 8)) := by
    unfold rest totals
    simp only [Tree.run, Act.bars, Act.meets]
    split
    · simp only [Tree.run, Act.bars, Act.meets, Nat.add_zero]
      split
      · rename_i h; simp only [Tree.run, h1, h, ↓reduceIte, List.cons_append, List.nil_append]
      · rename_i h; simp only [h1, h, ↓reduceIte, List.cons_append, List.nil_append]
    · simp only [h1, List.cons_append, List.nil_append]
  have h3 : (middle k c t (ans A 0) (cnt k t A) (part k t A 0) (part k t A 5)).run A 0 6 = [⟨8, 0, 6, .act (.bar PC.sumsReady) (A 8)⟩, ⟨9, 1, 7, .act (.ld 4 [sh tempVar c 0, sh tempVar c 1, sh tempVar c 2, sh tempVar c 3]) (A 9)⟩] ++
      (if t < experts k then [⟨10, 1, 7, .act (.st (sh offsetVar c t) (off k t A * tile k % 2 ^ 32)) (A 10)⟩] else []) ++ (rest k c t (ans A 0) (cnt k t A) (tot A) (off k t A)).run A 1 7 := by
    unfold middle
    simp only [Tree.run, Act.bars, Act.meets, Nat.add_zero, Nat.zero_add]
    split
    · simp only [Tree.run, Act.bars, Act.meets, Nat.add_zero, List.cons_append, List.nil_append]; rfl
    · simp only [List.cons_append, List.nil_append]; rfl
  have h4 : (sums k c t (ans A 0) (cnt k t A)).run A 0 1 = [⟨2, 0, 1, .act (.shfl PC.scan1 (part k t A 0 % 2 ^ 32) (lower (t % 32) 1)) (A 2)⟩, ⟨3, 0, 2, .act (.shfl PC.scan2 (part k t A 1 % 2 ^ 32) (lower (t % 32) 2)) (A 3)⟩,
      ⟨4, 0, 3, .act (.shfl PC.scan4 (part k t A 2 % 2 ^ 32) (lower (t % 32) 4)) (A 4)⟩, ⟨5, 0, 4, .act (.shfl PC.scan8 (part k t A 3 % 2 ^ 32) (lower (t % 32) 8)) (A 5)⟩,
      ⟨6, 0, 5, .act (.shfl PC.scan16 (part k t A 4 % 2 ^ 32) (lower (t % 32) 16)) (A 6)⟩] ++ (if t % 32 = 31 then [⟨7, 0, 6, .act (.st (sh tempVar c (t / 32)) (part k t A 5 % 2 ^ 32)) (A 7)⟩] else []) ++
      (middle k c t (ans A 0) (cnt k t A) (part k t A 0) (part k t A 5)).run A 0 6 := by
    unfold sums
    simp only [Tree.run, Act.bars, Act.meets, Nat.add_zero]
    have e : plus (t % 32) 16 (plus (t % 32) 8 (plus (t % 32) 4 (plus (t % 32) 2 (plus (t % 32) 1 (up k (cnt k t A)) ((A 2).headD 0)) ((A 3).headD 0)) ((A 4).headD 0)) ((A 5).headD 0)) ((A 6).headD 0) = part k t A 5 := rfl
    rw [e]
    split
    · simp only [Tree.run, Act.bars, Act.meets, Nat.add_zero, List.cons_append, List.nil_append]; rfl
    · simp only [List.cons_append, List.nil_append]; rfl
  unfold thread headE
  simp only [Tree.run, Act.bars, Act.meets, Nat.add_zero]
  by_cases ht : t < experts k
  · have e : (A 1).headD 0 = cnt k t A := by rw [cnt, ite_eq_left ht]; rfl
    simp only [ht, ↓reduceIte, Tree.run, Act.bars, Act.meets, Nat.add_zero, e]
    rw [show (A 0).headD 0 = ans A 0 from rfl, h4, h3, h2]
    simp only [ht, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  · have e : 0 = cnt k t A := by rw [cnt, ite_eq_right ht]
    simp only [ht, ↓reduceIte]
    rw [show (A 0).headD 0 = ans A 0 from rfl, show sums k c t (ans A 0) 0 = sums k c t (ans A 0) (cnt k t A) by rw [← e], h4, h3, h2]
    simp only [ht, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]

theorem start_zero (hg : 0 < k.grid.1) : startOf k c 0 = 2 := by
  unfold startOf blk Z; rw [Nat.zero_mul]; split <;> simp_all

/-- **What a trace holds**: the entries before the iterations, those of an iteration, or a barrier. -/
theorem trace_mem (hg : 0 < k.grid.1) {x : Entry} (hx : x ∈ (thread k c t).run A 0 0) :
    x ∈ headE k c t A ∨ (∃ it m, blk k c it < blocks k ∧ x ∈ bodyE k c t A it (blk k c it) (Z c it) m) ∨ x.item.bars = 1 := by
  obtain ⟨m, e⟩ := trace_run (k := k) (c := c) (t := t) (A := A)
  rw [e, List.mem_append] at hx
  refine hx.imp_right fun hx => ?_
  rw [← start_zero (k := k) (c := c) hg] at hx
  rcases loop_mem hg _ _ _ hx with ⟨it, m', -, h⟩ | h
  · exact .inl ⟨it, m', h⟩
  · exact .inr h

theorem trace_head {x : Entry} (hx : x ∈ headE k c t A) : x ∈ (thread k c t).run A 0 0 := by
  obtain ⟨m, e⟩ := trace_run (k := k) (c := c) (t := t) (A := A)
  rw [e]; exact List.mem_append_left _ hx

theorem trace_body (hg : 0 < k.grid.1) {it : Nat} (hb : blk k c it < blocks k) : ∃ m, ∀ x ∈ bodyE k c t A it (blk k c it) (Z c it) m, x ∈ (thread k c t).run A 0 0 := by
  obtain ⟨m, e⟩ := trace_run (k := k) (c := c) (t := t) (A := A)
  have : it < blocks k := by
    refine lt_of_le_of_lt ?_ hb
    exact (Nat.le_mul_of_pos_right it hg).trans (Nat.le_add_left _ _)
  obtain ⟨m', h⟩ := loop_has (t := t) (A := A) hg hb (blocks k) 0 m (Nat.zero_le _) (by omega)
  rw [start_zero hg] at h
  exact ⟨m', fun x hx => by rw [e]; exact List.mem_append_right _ (h x hx)⟩

end Lachesis.Llama4Routing
