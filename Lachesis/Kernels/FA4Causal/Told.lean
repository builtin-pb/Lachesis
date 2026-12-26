import Kernels.FA4Causal.Told0
import Kernels.FA4Causal.Told8
import Kernels.FA4Causal.WalkStartV
import Kernels.FA4Causal.Follows

/-! # What the stores of warps 0 to 11 hold, in terms of what their loads returned

`numbers0` and `numbers8`: along a run as it should be, every record that loads or stores numbers has the words that a table names by the entry's place (`words0`, `words8`), and the table's words come about as `Reckon` says (`Half0`, `Half8`). Where a loaded word comes from is not said here.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

/-! ## Warps 0 to 7: a row's scores to its weights -/

/-- What a lane's tile holds, block of keys by block: the scores loaded and the cells stored (two weights in bf16 each), beside a `RowTale`'s. -/
structure Table0 where
  x : Nat → Nat → Nat
  cell : Nat → Nat → Nat
  top : Nat → Nat
  shift : Nat → Nat
  scale : Nat → Nat
  sum : Nat → Nat
  prob : Nat → Nat → Nat

/-- A block after the first. -/
def Table0.Next (w : Table0) (s : Nat) (mask : Nat → Nat → Nat → Nat) (j : Nat) : Prop :=
  Moves s (fun m => mask j m (w.x j m)) (w.top (j - 1)) (w.top j) (w.scale j) (w.shift j) ∧ (∀ m < 128, Weighs s (w.shift j) (mask j m (w.x j m)) (w.prob j m) (halfOf (w.cell j) m)) ∧ ∃ v, G .mul [w.sum (j - 1), w.scale j] v ∧ Summed (some v) (w.prob j) (w.sum j)
/-- **How they come about**, as in `RowTale.Row`. -/
structure Half0 (s n : Nat) (mask : Nat → Nat → Nat → Nat) (w : Table0) : Prop where
  first : Opens s (fun m => mask 0 m (w.x 0 m)) (w.top 0) (w.shift 0)
  weigh : ∀ m < 128, Weighs s (w.shift 0) (mask 0 m (w.x 0 m)) (w.prob 0 m) (halfOf (w.cell 0) m)
  sum0 : Summed none (w.prob 0) (w.sum 0)
  next : ∀ j, 0 < j → j < n → w.Next s mask j

/-- The words of the entry at part `j`, number `s`, of a tile of `n` blocks: loads of scores (3 to 6), the scale handed on (7), stores of cells (9, 10, 11, 15); at the end the sum and the maximum. -/
def words0 (n : Nat) (w : Table0) (j s : Nat) : List Nat :=
  if j = n then if s = 0 then [w.sum (n - 1)] else [w.top (n - 1)]
  else if s < 7 then (List.range 32).map fun e => w.x j (32 * (s - 3) + e) else if s = 7 then [w.scale j]
  else if s = 15 then (List.range 16).map fun e => w.cell j (48 + e) else (List.range 16).map fun e => w.cell j (16 * (s - 9) + e)

theorem block_words {n t j : Nat} {w : Table0} (hj : j ≠ n) {a : Note} (ha : a ∈ blockNotes t j (w.x j) (w.scale j) (w.cell j)) : a.t = t ∧ a.j = j ∧ a.ws = words0 n w j a.s := by
  unfold blockNotes at ha
  simp only [List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with (⟨i, hi, rfl⟩ | ha) | ha
  · refine ⟨rfl, rfl, ?_⟩
    unfold words0; rw [ite_eq_right hj, ite_eq_left (by dsimp only; omega)]; dsimp only; rw [show 3 + i - 3 = i by omega]
  · split at ha
    · cases ha
    · rw [List.mem_singleton.1 ha]; exact ⟨rfl, rfl, by unfold words0; rw [ite_eq_right hj]; rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> unfold words0 <;> rw [ite_eq_right hj] <;> first | rfl | simp

theorem later_table {t s n : Nat} {mask : Nat → Nat → Nat → Nat} {j M S : Nat} {ns : List Note} (h : Later t s n mask j M S ns) : 0 < j → j ≤ n →
    ∃ w : Table0, w.top (j - 1) = M ∧ w.sum (j - 1) = S ∧ (∀ i, j ≤ i → i < n → w.Next s mask i) ∧ ∀ a ∈ ns, a.t = t ∧ j ≤ a.j ∧ a.j ≤ n ∧ a.ws = words0 n w a.j a.s := by
  induction h with
  | @done M S =>
    refine fun h0 _ => ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ => M, fun _ => 0, fun _ => 0, fun _ => S, fun _ _ => 0⟩, rfl, rfl, fun i h1 h2 => by omega, fun a ha => ?_⟩
    simp only [endNotes, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨rfl, le_rfl, le_rfl, by unfold words0; simp⟩
  | @block j M S M' S' a c x p D ns hj h1 h2 h3 _ ih =>
    intro h0 _
    obtain ⟨w, e1, e2, h4, h5⟩ := ih (by omega) (by omega)
    rw [Nat.add_sub_cancel] at e1 e2
    let w' : Table0 := ⟨fun i => if i = j then x else w.x i, fun i => if i = j then D else w.cell i, fun i => if i = j - 1 then M else w.top i, fun i => if i = j then c else w.shift i,
      fun i => if i = j then a else w.scale i, fun i => if i = j - 1 then S else w.sum i, fun i => if i = j then p else w.prob i⟩
    have q1 : w'.top j = M' := by change (if j = j - 1 then M else w.top j) = M'; rw [ite_eq_right (by omega)]; exact e1
    have q2 : w'.sum j = S' := by change (if j = j - 1 then S else w.sum j) = S'; rw [ite_eq_right (by omega)]; exact e2
    have q3 : w'.x j = x := ite_eq_left rfl
    have q4 : w'.cell j = D := ite_eq_left rfl
    have q5 : w'.scale j = a := ite_eq_left rfl
    have q6 : w'.shift j = c := ite_eq_left rfl
    have q7 : w'.prob j = p := ite_eq_left rfl
    have q8 : w'.top (j - 1) = M := ite_eq_left rfl
    have q9 : w'.sum (j - 1) = S := ite_eq_left rfl
    have other : ∀ i, j < i → w'.x i = w.x i ∧ w'.cell i = w.cell i ∧ w'.top i = w.top i ∧ w'.shift i = w.shift i ∧ w'.scale i = w.scale i ∧ w'.sum i = w.sum i ∧ w'.prob i = w.prob i := fun i hi =>
      ⟨ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)⟩
    have same : ∀ i, j ≤ i → w'.top i = w.top i ∧ w'.sum i = w.sum i := fun i hi => ⟨ite_eq_right (by omega), ite_eq_right (by omega)⟩
    refine ⟨w', q8, q9, fun i hi hn => ?_, fun y hy => ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · unfold Table0.Next; rw [q1, q2, q3, q4, q5, q6, q7, q8, q9]; exact ⟨h1, h2, h3⟩
      · have := h4 i hi hn
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := other i hi
        obtain ⟨r8, r9⟩ := same (i - 1) (by omega)
        unfold Table0.Next at this ⊢; rw [r1, r2, r3, r4, r5, r6, r7, r8, r9]; exact this
    · rcases List.mem_append.1 hy with hy | hy
      · rw [← q3, ← q4, ← q5] at hy
        obtain ⟨g1, g2, g3⟩ := block_words (n := n) (by omega) hy
        exact ⟨g1, by omega, by omega, by rw [g3, g2]⟩
      · obtain ⟨g1, g2, g2', g3⟩ := h5 y hy
        refine ⟨g1, by omega, g2', ?_⟩
        rw [g3]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := other y.j (by omega)
        obtain ⟨r8, r9⟩ := same (n - 1) (by omega)
        unfold words0; rw [r1, r2, r5, r8, r9]

theorem told_table {t s n : Nat} {mask : Nat → Nat → Nat → Nat} {ns : List Note} (h : Told0 t s n mask ns) : ∃ w : Table0, Half0 s n mask w ∧ ∀ a ∈ ns, a.t = t ∧ a.ws = words0 n w a.j a.s := by
  obtain @⟨M, S, c, x, p, D, ns, hn, h1, h2, h3, h4⟩ := h
  obtain ⟨w, e1, e2, h5, h6⟩ := later_table h4 (by decide) hn
  let w' : Table0 := ⟨fun i => if i = 0 then x else w.x i, fun i => if i = 0 then D else w.cell i, w.top, fun i => if i = 0 then c else w.shift i, fun i => if i = 0 then 0 else w.scale i, w.sum, fun i => if i = 0 then p else w.prob i⟩
  have q : ∀ i, 0 < i → w'.x i = w.x i ∧ w'.cell i = w.cell i ∧ w'.shift i = w.shift i ∧ w'.scale i = w.scale i ∧ w'.prob i = w.prob i := fun i hi => ⟨ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)⟩
  have z1 : w'.x 0 = x := rfl
  have z2 : w'.cell 0 = D := rfl
  have z3 : w'.shift 0 = c := rfl
  have z4 : w'.scale 0 = 0 := rfl
  have z5 : w'.prob 0 = p := rfl
  have z6 : w'.top 0 = M := e1
  have z7 : w'.sum 0 = S := e2
  refine ⟨w', ⟨by rw [z1, z3, z6]; exact h1, by rw [z1, z2, z3, z5]; exact h2, by rw [z5, z7]; exact h3, fun j h0 hj => ?_⟩, fun a ha => ?_⟩
  · have := h5 j h0 hj
    obtain ⟨r1, r2, r3, r4, r5⟩ := q j h0
    unfold Table0.Next at this ⊢; rw [r1, r2, r3, r4, r5]; exact this
  · rcases List.mem_append.1 ha with ha | ha
    · rw [← z1, ← z2, ← z4] at ha
      obtain ⟨g1, g2, g3⟩ := block_words (n := n) (by omega) ha
      exact ⟨g1, by rw [g3, g2]⟩
    · obtain ⟨g1, g2, -, g3⟩ := h6 a ha
      obtain ⟨r1, r2, r3, r4, r5⟩ := q a.j g2
      exact ⟨g1, by rw [g3]; unfold words0; rw [r1, r2, r4]⟩

/-- The mask of row `r` of the tile of block `L`. -/
def maskOf (q : Call) (L r j m x : Nat) : Nat := masked q (q.row0 L + r) j m x

theorem tiles_table {k : KLaunch} {q : Call} {c w l : Nat} {W : World} {i : Nat} {ns : List Note} (h : Tiles0 k q c W w l i ns) :
    ∃ Z : Nat → Table0, (∀ a, i ≤ a → a < W.T → Half0 (sc k) (W.n k q c a) (maskOf q (W.block k c a) (rw_ w l)) (Z a)) ∧ ∀ a ∈ ns, i < a.t ∧ a.ws = words0 (W.n k q c (a.t - 1)) (Z (a.t - 1)) a.j a.s := by
  induction h with
  | done => exact ⟨fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0⟩, fun a h1 h2 => by omega, nofun⟩
  | @tile i ns ns' hi h _ ih =>
    obtain ⟨w, h1, h2⟩ := told_table h
    obtain ⟨Z, h3, h4⟩ := ih
    refine ⟨fun a => if a = i then w else Z a, fun a h5 h6 => ?_, fun a ha => ?_⟩
    · by_cases e : a = i
      · subst e; simp only [↓reduceIte]; exact h1
      · simp only [e, ↓reduceIte]; exact h3 a (by omega) h6
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨g1, g2⟩ := h2 a ha
        rw [g1, Nat.add_sub_cancel]; simp only [↓reduceIte]; exact ⟨by omega, g2⟩
      · obtain ⟨g1, g2⟩ := h4 a ha
        simp only [show ¬a.t - 1 = i by omega, ↓reduceIte]; exact ⟨by omega, g2⟩

/-! ## Warps 8 to 11: the sums scaled, and laid out; the log-sum-exp -/

/-- What a lane's tile holds; `u` is its half. Block by block the scale taken, the sums loaded and stored (where the vote says so); at the end the sum of the weights, the maximum, the sums and the words laid out, and the log-sum-exp. -/
structure Table8 where
  scale : Nat → Nat → Nat
  old : Nat → Nat → Nat → Nat
  new : Nat → Nat → Nat → Nat
  sum : Nat → Nat
  top : Nat → Nat
  out : Nat → Nat → Nat
  word : Nat → Nat → Nat
  lse : Nat → Nat
/-- **How they come about.** -/
structure Half8 (s : Nat) (w : Table8) : Prop where
  times : ∀ u j, Times (w.scale u j) (w.old u j) (w.new u j)
  quot : ∀ u < 2, Quot (w.sum u) (w.out u) (w.word u)
  log : ∀ u < 2, LogW s (w.sum u) (w.top u) (w.lse u)
/-- The words of the entry at part `j`, number `s`: of half `s / 50`; in a block the scale (1), the vote's offer (3), the sums loaded and stored (5 to 20); at the end the sum and the maximum (1, 2), the sums loaded and the words laid out (7 to 30), and the log-sum-exp (100, 101). -/
def words8 (n : Nat) (w : Table8) (j s : Nat) : List Nat :=
  let u := s / 50; let r := s % 50
  if j = n then if 100 ≤ s then [w.lse (s - 100)] else if r = 1 then [w.sum u] else if r = 2 then [w.top u] else if (r - 7) % 3 = 0 then (List.range 16).map fun e => w.out u (16 * ((r - 7) / 3) + e)
    else (List.range 4).map fun e => w.word u (8 * ((r - 7) / 3) + 4 * ((r - 7) % 3 - 1) + e)
  else if r = 1 then [w.scale u j] else if r = 3 then [if below1 (w.scale u j) then 1 else 0]
  else if r % 2 = 1 then (List.range 16).map fun e => w.old u j (16 * ((r - 5) / 2) + e) else (List.range 16).map fun e => w.new u j (16 * ((r - 5) / 2) + e)

/-- What half `u` of a block tells. -/
theorem scaled_table {t j u : Nat} {ns : List Note} (hu : u < 2) (h : Scaled t j u ns) : ∃ (a : Nat) (o w : Nat → Nat), Times a o w ∧ ∀ (n : Nat) (Z : Table8), j ≠ n → Z.scale u j = a → Z.old u j = o → Z.new u j = w → ∀ y ∈ ns, y.t = t ∧ y.j = j ∧ y.ws = words8 n Z j y.s := by
  have two : ∀ {a b : Nat} (n : Nat) (Z : Table8), b = (if below1 a then 1 else 0) → j ≠ n → Z.scale u j = a → ∀ y ∈ [(⟨t, j, 50 * u + 1, [a]⟩ : Note), ⟨t, j, 50 * u + 3, [b]⟩], y.t = t ∧ y.j = j ∧ y.ws = words8 n Z j y.s := by
    rintro a b n Z rfl hj rfl y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> rcases hy with rfl | rfl <;> exact ⟨rfl, rfl, by unfold words8; simp [hj]⟩
  cases h with
  | @no a b hb =>
    have key : ∀ c : Nat, ∃ w, G .mul [0, a] w := fun _ => AluOp.exists_gives_f32 ..
    exact ⟨a, fun _ => 0, fun c => (key c).choose, fun c _ => (key c).choose_spec, fun n Z hj h1 _ _ => two n Z hb hj h1⟩
  | @yes a b o w hb h =>
    refine ⟨a, o, w, h, fun n Z hj h1 h2 h3 y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact two n Z hb hj h1 _ (.head _)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact two n Z hb hj h1 _ (.tail _ (.head _))
    unfold againNotes at hy
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨i, hi, rfl | rfl⟩ := hy <;> refine ⟨rfl, rfl, ?_⟩ <;> unfold words8 <;> dsimp only
    · rw [show (50 * u + 5 + 2 * i) / 50 = u by omega, show (50 * u + 5 + 2 * i) % 50 = 5 + 2 * i by omega, ite_eq_right hj, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (5 + 2 * i - 5) / 2 = i by omega, h2]
    · rw [show (50 * u + 6 + 2 * i) / 50 = u by omega, show (50 * u + 6 + 2 * i) % 50 = 6 + 2 * i by omega, ite_eq_right hj, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (6 + 2 * i - 5) / 2 = i by omega, h3]
theorem laid_words {t n u : Nat} {Z : Table8} (hu : u < 2) : ∀ y ∈ laidNotes t n u (Z.sum u) (Z.top u) (Z.out u) (Z.word u), y.t = t ∧ y.j = n ∧ y.ws = words8 n Z n y.s := by
  intro y hy
  unfold laidNotes at hy
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | ⟨i, hi, rfl | rfl | rfl⟩ <;> refine ⟨rfl, rfl, ?_⟩ <;> unfold words8 <;> dsimp only <;> rw [ite_eq_left rfl, ite_eq_right (by omega)]
  · rw [show (50 * u + 1) / 50 = u by omega, show (50 * u + 1) % 50 = 1 by omega]; rfl
  · rw [show (50 * u + 2) / 50 = u by omega, show (50 * u + 2) % 50 = 2 by omega]; rfl
  · rw [show (50 * u + 7 + 3 * i) / 50 = u by omega, show (50 * u + 7 + 3 * i) % 50 = 7 + 3 * i by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (7 + 3 * i - 7) / 3 = i by omega]
  · rw [show (50 * u + 8 + 3 * i) / 50 = u by omega, show (50 * u + 8 + 3 * i) % 50 = 8 + 3 * i by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (8 + 3 * i - 7) / 3 = i by omega, show (8 + 3 * i - 7) % 3 = 1 by omega]; simp
  · rw [show (50 * u + 9 + 3 * i) / 50 = u by omega, show (50 * u + 9 + 3 * i) % 50 = 9 + 3 * i by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (9 + 3 * i - 7) / 3 = i by omega, show (9 + 3 * i - 7) % 3 = 2 by omega]

theorem later8_table {t s n : Nat} {r0 r1 : Prop} [Decidable r0] [Decidable r1] {j : Nat} {ns : List Note} (h : Later8 t s n r0 r1 j ns) : ∃ Z : Table8, Half8 s Z ∧ ∀ a ∈ ns, a.t = t ∧ j ≤ a.j ∧ a.j ≤ n ∧ a.ws = words8 n Z a.j a.s := by
  induction h with
  | @done S0 M0 S1 M1 l0 l1 o0 D0 o1 D1 h0 h1 h2 h3 =>
    let Z : Table8 := ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => (AluOp.exists_gives_f32 .mul .rn false false [0, 0]).choose, fun u => if u = 0 then S0 else S1, fun u => if u = 0 then M0 else M1, fun u => if u = 0 then o0 else o1, fun u => if u = 0 then D0 else D1, fun u => if u = 0 then l0 else l1⟩
    refine ⟨Z, ⟨fun _ _ _ _ => (AluOp.exists_gives_f32 .mul .rn false false [0, 0]).choose_spec, fun u hu => ?_, fun u hu => ?_⟩, fun a ha => ?_⟩
    · rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl; exacts [h0, h1]
    · rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl; exacts [h2, h3]
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨g1, g2, g3⟩ := laid_words (Z := Z) (u := 0) (by decide) a ha; exact ⟨g1, g2.ge, g2.le, by rw [g3, g2]⟩
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨g1, g2, g3⟩ := laid_words (Z := Z) (u := 1) (by decide) a ha; exact ⟨g1, g2.ge, g2.le, by rw [g3, g2]⟩
      rcases List.mem_append.1 ha with ha | ha
      · split at ha
        · rw [List.mem_singleton.1 ha]; exact ⟨rfl, le_rfl, le_rfl, by unfold words8; simp <;> rfl⟩
        · cases ha
      · split at ha
        · rw [List.mem_singleton.1 ha]; exact ⟨rfl, le_rfl, le_rfl, by unfold words8; simp <;> rfl⟩
        · cases ha
  | @block j ns0 ns1 ns hj h0 h1 _ ih =>
    obtain ⟨Z, ⟨g1, g2, g3⟩, h2⟩ := ih
    obtain ⟨a0, o0, w0, e0, f0⟩ := scaled_table (by decide) h0
    obtain ⟨a1, o1, w1, e1, f1⟩ := scaled_table (by decide) h1
    let Z' : Table8 := { Z with
      scale := fun u i => if i = j then if u = 0 then a0 else a1 else Z.scale u i
      old := fun u i => if i = j then if u = 0 then o0 else o1 else Z.old u i
      new := fun u i => if i = j then if u = 0 then w0 else w1 else Z.new u i }
    refine ⟨Z', ⟨fun u i => ?_, g2, g3⟩, fun a ha => ?_⟩
    · by_cases e : i = j
      · by_cases e' : u = 0
        · simp only [Z', e, e', ↓reduceIte]; exact e0
        · simp only [Z', e, e', ↓reduceIte]; exact e1
      · simp only [Z', e, ↓reduceIte]; exact g1 u i
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨p1, p2, p3⟩ := f0 n Z' (by omega) (by simp [Z']) (by simp [Z']) (by simp [Z']) a ha
        exact ⟨p1, p2.ge, by omega, by rw [p3, p2]⟩
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨p1, p2, p3⟩ := f1 n Z' (by omega) (by simp [Z']) (by simp [Z']) (by simp [Z']) a ha
        exact ⟨p1, p2.ge, by omega, by rw [p3, p2]⟩
      · obtain ⟨p1, p2, p2', p3⟩ := h2 a ha
        refine ⟨p1, by omega, p2', ?_⟩
        rw [p3]; unfold words8; simp only [Z', show ¬a.j = j by omega, ↓reduceIte]

theorem tiles8_table {k : KLaunch} {q : Call} {c w l : Nat} {W : World} {i : Nat} {ns : List Note} (h : Tiles8 k q c W w l i ns) :
    ∃ Z : Nat → Table8, (∀ a, i ≤ a → a < W.T → Half8 (sc k) (Z a)) ∧ ∀ a ∈ ns, i < a.t ∧ a.ws = words8 (W.n k q c (a.t - 1)) (Z (a.t - 1)) a.j a.s := by
  induction h with
  | done => exact ⟨fun _ => ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩, fun a h1 h2 => by omega, nofun⟩
  | @tile i ns ns' hi h _ ih =>
    obtain ⟨w, h1, h2⟩ := later8_table h
    obtain ⟨Z, h3, h4⟩ := ih
    refine ⟨fun a => if a = i then w else Z a, fun a h5 h6 => ?_, fun a ha => ?_⟩
    · by_cases e : a = i
      · subst e; simp only [↓reduceIte]; exact h1
      · simp only [e, ↓reduceIte]; exact h3 a (by omega) h6
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨g1, -, -, g2⟩ := h2 a ha
        rw [g1, Nat.add_sub_cancel]; simp only [↓reduceIte]; exact ⟨by omega, g2⟩
      · obtain ⟨g1, g2⟩ := h4 a ha
        simp only [show ¬a.t - 1 = i by omega, ↓reduceIte]; exact ⟨by omega, g2⟩

/-! ## A thread's run -/

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World}

/-- Every noted record of `rs`, its entry the tag beside it, has the words that `ws` names by the entry's tile, part and number. -/
def Named (k : KLaunch) (q : Call) (t : Thread k) (rs : List Rec) (ts : List (Option Item)) (ws : Nat → Nat → Nat → List Nat) : Prop :=
  ∀ (e : Nat) (r : Rec) (x : Item), rs[e]? = some r → ts[e]? = some (some x) → worded x.act = true → 0 < x.t ∧ Fits k q t.1 (wp t) (ln t) x.m x.act r (ws (x.t - 1) x.j x.s)

/-- **Warps 0 to 7**: a run goes as `follow` says; and where it has ended as it should, its loads and stores have the words of a table for each tile. -/
theorem numbers0 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8) {rs : List Rec} {z : State} (hr : Run (env k d t) (env k d t).start rs z) :
    ∃ pre post ts F', rs = pre ++ post ∧ Path k d q t (items 0 (prog k q t.1 W (wp t) (ln t))) pre ts F' ∧ Ends k d q t z post F' ∧
      (post = [] → Exited (env k d t) z → ∃ Z : Nat → Table0, (∀ i < W.T, Half0 (sc k) (W.n k q t.1 i) (maskOf q (W.block k t.1 i) (rw_ (wp t) (ln t))) (Z i)) ∧ Named k q t pre ts fun i j s => words0 (W.n k q t.1 i) (Z i) j s) := by
  have sim : Sim k d q t (enough q + 400) (env k d t).start (prog k q t.1 W (wp t) (ln t), Tiles0 k q t.1 W (wp t) (ln t) 0) := by
    unfold prog before
    rw [mets_append]
    simp only [List.append_assoc]
    refine walk_start h hW ?_
    generalize mets (start W (wp t) (ln t)) = m
    have := told0 (m := m) h hW hw
    have e1 : ∀ T j m, run (step k q t.1 W (wp t) (ln t)) T j m = run (step0 k q t.1 W (wp t) (ln t)) T j m := by
      intro T j m; congr 1; funext a b; unfold step; rw [ite_eq_left hw]
    rw [e1]; unfold fin entry
    simpa [hw, show ¬13 < wp t by omega, show ¬wp t = 12 by omega, show ¬wp t = 13 by omega] using this
  obtain ⟨pre, post, ts, F', h1, -, h2, h3, h4⟩ := follow sim hr
  refine ⟨pre, post, ts, F', h1, h2, h3, fun e e' => ?_⟩
  obtain ⟨ns, hk, hn⟩ := h4 e e'
  obtain ⟨Z, h5, h6⟩ := tiles_table hn
  refine ⟨Z, fun i hi => h5 i (Nat.zero_le _) hi, fun e r x a b c => ?_⟩
  obtain ⟨ws, hf, hm⟩ := hk e r x a b c
  obtain ⟨g1, g2⟩ := h6 _ hm
  exact ⟨g1, by rw [show ws = _ from g2] at hf; exact hf⟩

/-- **Warps 8 to 11.** -/
theorem numbers8 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {rs : List Rec} {z : State} (hr : Run (env k d t) (env k d t).start rs z) :
    ∃ pre post ts F', rs = pre ++ post ∧ Path k d q t (items 0 (prog k q t.1 W (wp t) (ln t))) pre ts F' ∧ Ends k d q t z post F' ∧
      (post = [] → Exited (env k d t) z → ∃ Z : Nat → Table8, (∀ i < W.T, Half8 (sc k) (Z i)) ∧ Named k q t pre ts fun i j s => words8 (W.n k q t.1 i) (Z i) j s) := by
  have sim : Sim k d q t (enough q + 400) (env k d t).start (prog k q t.1 W (wp t) (ln t), Tiles8 k q t.1 W (wp t) (ln t) 0) := by
    unfold prog before
    rw [mets_append]
    simp only [List.append_assoc]
    refine walk_start h hW ?_
    generalize mets (start W (wp t) (ln t)) = m
    have := told8 (m := m) h hW hw
    have e1 : ∀ T j m, run (step k q t.1 W (wp t) (ln t)) T j m = run (step8 k q t.1 W (wp t) (ln t)) T j m := by
      intro T j m; congr 1; funext a b; unfold step; rw [ite_eq_right (by omega), ite_eq_left hw.2]
    rw [e1]; unfold fin entry
    simpa [show ¬wp t < 8 by omega, hw.2, show ¬13 < wp t by omega, show ¬wp t = 12 by omega, show ¬wp t = 13 by omega, show ¬wp t = 0 by omega] using this
  obtain ⟨pre, post, ts, F', h1, -, h2, h3, h4⟩ := follow sim hr
  refine ⟨pre, post, ts, F', h1, h2, h3, fun e e' => ?_⟩
  obtain ⟨ns, hk, hn⟩ := h4 e e'
  obtain ⟨Z, h5, h6⟩ := tiles8_table hn
  refine ⟨Z, fun i hi => h5 i (Nat.zero_le _) hi, fun e r x a b c => ?_⟩
  obtain ⟨ws, hf, hm⟩ := hk e r x a b c
  obtain ⟨g1, g2⟩ := h6 _ hm
  exact ⟨g1, by rw [show ws = _ from g2] at hf; exact hf⟩
#print axioms numbers0
#print axioms numbers8
end Lachesis.FA4Causal.V
