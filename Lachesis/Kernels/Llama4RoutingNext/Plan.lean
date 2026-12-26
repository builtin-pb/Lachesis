import Kernels.Llama4RoutingNext.Tree
import Kernels.Llama4RoutingNext.Results
import Kernels.Llama4RoutingNext.Host

/-! # What a thread does

The kernel's one thread as a tree. Thread `t` of CTA `c` is lane `q` of warp `w`; if there is an expert `t` it is that expert's thread.
-/

namespace Lachesis.Llama4RoutingNext
open Front

variable (k : KLaunch)

/-- **How many tokens a thread takes for active**, that has loaded the count `w`, or did not ask. -/
def countOf (w : Nat) : Nat := if Arr.live.addr k = 0 then tokens k else if w % 2 ^ 32 < 2 ^ 31 then min (tokens k) (w % 2 ^ 32) else 0

theorem countOf_le (w : Nat) : countOf k w ≤ tokens k := by unfold countOf; split_ifs <;> omega

/-- The blocks of 1,024 tokens, of `ac`. -/
def blocks (ac : Nat) : Nat := (ac + 1023) / 1024

/-- The tiles of `x` tokens, as the kernel reckons them: by a division, or by a shift where a flag says that a tile is a power of two. -/
def up (x : Nat) : Nat :=
  let y := ((x + tile k) % 2 ^ 32 + 4294967295) % 2 ^ 32
  if par k 1 1 = 0 then AluOp.apply (.div 32 true) [y, tile k] else ofInt 32 (toInt 32 y / tile k)

def fin32 (n : Nat) : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
/-- The lane that lane `q` hears from, `δ` below, or itself. -/
def lower (q δ : Nat) : Fin 32 := fin32 (if δ ≤ q then q - δ else q)
def plus (q δ s x : Nat) : Nat := if δ ≤ q then (x + s) % 2 ^ 32 else x

/-- An expert's id out of the upper half of a packed word. -/
def ident (x : Nat) : Nat := ofInt 32 (toInt 16 x)
/-- `fp` is word `i` of the array `x`, which is given. -/
def Word (x : Arr) (i : Nat) (fp : Fp) : Prop := x.addr k ≠ 0 ∧ fp = word k x i

variable (ac c t : Nat)

/-- The `i`-th tile that an expert's thread comes to, `z`, where it has counted `x` tokens and put its first tile at `off`. -/
structure Tile (x off i z : Nat) : Prop where
  lt : c + i * k.grid.1 < 2 ^ 32
  z_eq : z = (c + i * k.grid.1 + off) % 2 ^ 32
  most : z < tilesMost k
  mine : ∀ j ≤ i, toInt 32 (c + j * k.grid.1) < toInt 32 (up k x)
  far : z = (c + off) % 2 ^ 32 + i * k.grid.1

/-- The numbers that the kernel stores of a tile: its expert, counted from this GPU's first, and the end of its tokens. -/
def batchOf (t : Nat) : Nat := ofInt 32 ((t : Int) - start k)
def limitOf (x off z : Nat) : Nat := AluOp.apply (.min 32 true) [(z + 1) * tile k, (off * tile k % 2 ^ 32 + x) % 2 ^ 32]

/-- What an expert's thread writes of a tile: its expert, its limit, and -1 in its places without a token, from `p0` on. -/
def TileWords (x off z p0 : Nat) : Words := fun fp n =>
  (Word k .batch z fp ∧ n = batchOf k t) ∨ (Word k .limit z fp ∧ n = limitOf k x off z) ∨ ∃ p, p0 ≤ p ∧ p < (z + 1) * tile k ∧ Word k .tokenAt p fp ∧ n = 2 ^ 32 - 1

/-- The first place without a token in tile `z`. -/
def padFrom (x off z : Nat) : Nat := AluOp.apply (.max 32 true) [limitOf k x off z, z * tile k]

/-- What it writes of all its tiles. -/
def TileRegion (x off : Nat) : Words := fun fp n => ∃ i z, Tile k c x off i z ∧ TileWords k t x off z (padFrom k x off z) fp n

/-- What a thread writes of token `i`: its place, or -1, and at the place, if it has one, the token. -/
def TokenRegion (i : Nat) (p : Option Nat) : Words := fun fp n =>
  (Word k .placeOf i fp ∧ n = p.getD (2 ^ 32 - 1)) ∨ ∃ p', p = some p' ∧ p' < places k ∧ (Word k .indexAt p' fp ∨ Word k .tokenAt p' fp) ∧ n = i

/-- The tiles in use, by the warps' sums. -/
def total (a0 a1 a2 a3 : Nat) : Nat := (((a1 + a0) % 2 ^ 32 + a2) % 2 ^ 32 + a3) % 2 ^ 32
/-- What the elected thread writes: the places and the tiles in use. -/
def SizeRegion (tot : Nat) : Words := fun fp n => (Word k .size 0 fp ∧ n = tot * tile k % 2 ^ 32) ∨ (Word k .tiles 0 fp ∧ n = tot)

/-- Token `j` of the thread's eight in block `b`. -/
def tok (b j : Nat) : Nat := 1024 * b + 128 * j + t

def half (i : Nat) : List Loc := gl k (Arr.packed.addr k + 4 * i + 2) 2

/-- The label of iteration `it`'s first action. -/
def base (it : Nat) : Nat := 20 + 100 * it

def tick (it b j : Nat) (K : Nat × Nat → Tree) : Tree :=
  if tok t b j < ac then
    .act (base it + 3 + 2 * j) (.ld 2 [half k (tok t b j)]) fun a =>
      if Local k (ident (a.headD 0)) then .act (base it + 4 + 2 * j) (.atom (sh countVar c (ident (a.headD 0))) 1) fun r => K (ident (a.headD 0), r.headD 0)
      else K (ident (a.headD 0), 0)
  else K (0, 0)

def look (it b j : Nat) (x : Nat × Nat) (K : Tree) : Tree :=
  if tok t b j < ac then
    if Local k x.1 then .act (base it + 25 + 2 * j) (.ld 4 [sh tileVar c x.1]) fun p => .free (base it + 26 + 2 * j) (TokenRegion k (tok t b j) (some ((p.headD 0 + x.2) % 2 ^ 32))) noWords K
    else .free (base it + 26 + 2 * j) (TokenRegion k (tok t b j) none) noWords K
  else K

abbrev Eight := Fin 8 → Nat × Nat

def ticks (it b : Nat) (K : Eight → Tree) : Tree :=
  tick k ac c t it b 0 fun x0 => tick k ac c t it b 1 fun x1 => tick k ac c t it b 2 fun x2 => tick k ac c t it b 3 fun x3 =>
  tick k ac c t it b 4 fun x4 => tick k ac c t it b 5 fun x5 => tick k ac c t it b 6 fun x6 => tick k ac c t it b 7 fun x7 => K ![x0, x1, x2, x3, x4, x5, x6, x7]

def looks (it b : Nat) (x : Eight) (K : Tree) : Tree :=
  look k ac c t it b 0 (x 0) <| look k ac c t it b 1 (x 1) <| look k ac c t it b 2 (x 2) <| look k ac c t it b 3 (x 3) <|
  look k ac c t it b 4 (x 4) <| look k ac c t it b 5 (x 5) <| look k ac c t it b 6 (x 6) <| look k ac c t it b 7 (x 7) K

/-- The tallies of block `b`: the expert's thread adds its count to the global one and hands its tile offset out. -/
def tally (it : Nat) (K : Tree) : Tree :=
  if t < experts k then
    .act (base it + 20) (.ld 4 [sh countVar c t]) fun m => .act (base it + 21) (.atom (word k .counts (experts k + t)) (m.headD 0 % 2 ^ 32)) fun g =>
    .act (base it + 22) (.ld 4 [sh offsetVar c t]) fun o => .act (base it + 23) (.st (sh tileVar c t) ((o.headD 0 + g.headD 0) % 2 ^ 32)) fun _ => K
  else K

def clear (it : Nat) (K : Tree) : Tree := if t < experts k then .act (base it + 1) (.st (sh countVar c t) 0) fun _ => K else K

def body (it b : Nat) (K : Tree) : Tree :=
  clear k c t it <| .act (base it + 2) (.bar 1344) fun _ => ticks k ac c t it b fun x => .act (base it + 19) (.bar 2124) fun _ => tally k c t it <| .act (base it + 24) (.bar 2140) fun _ => looks k ac c t it b x K

def iter (it b : Nat) (K : Tree) : Tree := if b = 0 then body k ac c t it b K else .act (base it) (.bar 1337) fun _ => body k ac c t it b K

def last (_ : KLaunch) (_ : Nat) : Tree := .done

def loop : Nat → Nat → Tree
  | 0, it => last k it
  | n + 1, it => if c + it * k.grid.1 < blocks ac then iter k ac c t it (c + it * k.grid.1) (loop n (it + 1)) else last k it

/-- The offset of an expert's first tile: the sums of the warps before, and of the lanes before. -/
def offset (a0 a1 a2 s0 s5 : Nat) : Nat :=
  ((if t / 32 = 0 then 0 else if t / 32 = 3 then ((a1 + a0) % 2 ^ 32 + a2) % 2 ^ 32 else if t / 32 = 2 then (a1 + a0) % 2 ^ 32 else a0) +
    (if t % 32 = 0 then 0 else ofInt 32 ((s5 : Int) - s0))) % 2 ^ 32

def totals (w tot : Nat) (K : Tree) : Tree :=
  if c = 0 ∧ w % 2 ^ 32 = 3 then .act 12 (.elect 118) fun _ => if k.leader c (t / 32) full % 32 = t % 32 then .free 13 (SizeRegion k tot) noWords K else K
  else K

def rest (w x tot off : Nat) : Tree :=
  .act 11 (.bar 109) fun _ => totals k c t w tot <| if t < experts k then .free 14 (TileRegion k c t x off) noWords (loop k ac c t (blocks ac) 0) else loop k ac c t (blocks ac) 0

def middle (w x s0 s5 : Nat) : Tree :=
  .act 8 (.bar 84) fun _ => .act 9 (.ld 4 [sh tempVar c 0, sh tempVar c 1, sh tempVar c 2, sh tempVar c 3]) fun a =>
    if t < experts k then .act 10 (.st (sh offsetVar c t) (offset t (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) s0 s5 * tile k % 2 ^ 32)) fun _ => rest k ac c t w x (total (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0)) (offset t (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) s0 s5)
    else rest k ac c t w x (total (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0)) (offset t (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) s0 s5)

def sums (w x : Nat) : Tree :=
  let q := t % 32
  let s0 := up k x
  .act 2 (.shfl 59 (s0 % 2 ^ 32) (lower q 1)) fun a =>
  let s1 := plus q 1 s0 (a.headD 0)
  .act 3 (.shfl 63 (s1 % 2 ^ 32) (lower q 2)) fun a =>
  let s2 := plus q 2 s1 (a.headD 0)
  .act 4 (.shfl 67 (s2 % 2 ^ 32) (lower q 4)) fun a =>
  let s3 := plus q 4 s2 (a.headD 0)
  .act 5 (.shfl 71 (s3 % 2 ^ 32) (lower q 8)) fun a =>
  let s4 := plus q 8 s3 (a.headD 0)
  .act 6 (.shfl 75 (s4 % 2 ^ 32) (lower q 16)) fun a =>
  let s5 := plus q 16 s4 (a.headD 0)
  if q = 31 then .act 7 (.st (sh tempVar c (t / 32)) (s5 % 2 ^ 32)) fun _ => middle k ac c t w x s0 s5 else middle k ac c t w x s0 s5

/-- **The thread.** -/
def thread : Tree :=
  .act 0 (.shfl 3 (t / 32) 0) fun w =>
    if t < experts k then .act 1 (.ld 4 [word k .counts t]) fun x => sums k ac c t (w.headD 0) (x.headD 0) else sums k ac c t (w.headD 0) 0

/-! ## The labels go up -/

section
variable {k ac c t}
theorem tick_asc {it b j : Nat} {K} (h : ∀ x, (K x).Asc (base it + 5 + 2 * j)) : (tick k ac c t it b j K).Asc (base it + 3 + 2 * j) := by
  unfold tick
  split
  · refine ⟨le_rfl, fun a => ?_⟩
    dsimp only
    split
    · exact ⟨by omega, fun r => (h _).mono (by omega)⟩
    · exact (h _).mono (by omega)
  · exact (h _).mono (by omega)

theorem look_asc {it b j : Nat} {x} {K : Tree} (h : K.Asc (base it + 27 + 2 * j)) : (look k ac c t it b j x K).Asc (base it + 25 + 2 * j) := by
  unfold look
  split
  · split
    · exact ⟨le_rfl, fun a => ⟨by omega, h.mono (by omega)⟩⟩
    · exact ⟨by omega, h.mono (by omega)⟩
  · exact h.mono (by omega)

theorem ticks_asc {it b : Nat} {K} (h : ∀ x, (K x).Asc (base it + 19)) : (ticks k ac c t it b K).Asc (base it + 3) := by
  unfold ticks
  iterate 8 refine (tick_asc fun _ => ?_).mono (by omega)
  exact (h _).mono (by omega)

theorem looks_asc {it b : Nat} {x} {K : Tree} (h : K.Asc (base it + 41)) : (looks k ac c t it b x K).Asc (base it + 25) := by
  unfold looks
  iterate 8 refine (look_asc ?_).mono (by omega)
  exact h.mono (by omega)

theorem body_asc {it b : Nat} {K : Tree} (h : K.Asc (base (it + 1))) : (body k ac c t it b K).Asc (base it + 1) := by
  have h : K.Asc (base it + 41) := h.mono (by unfold base; omega)
  have h1 : (Tree.act (base it + 2) (.bar 1344) fun _ => ticks k ac c t it b fun x => .act (base it + 19) (.bar 2124) fun _ => tally k c t it <| .act (base it + 24) (.bar 2140) fun _ => looks k ac c t it b x K).Asc (base it + 2) := by
    refine ⟨le_rfl, fun _ => ticks_asc fun x => ⟨le_rfl, fun _ => ?_⟩⟩
    have h2 : (Tree.act (base it + 24) (.bar 2140) fun _ => looks k ac c t it b x K).Asc (base it + 24) := ⟨le_rfl, fun _ => looks_asc h⟩
    unfold tally
    split
    · exact ⟨le_rfl, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => h2.mono (by omega)⟩⟩⟩⟩
    · exact h2.mono (by omega)
  unfold body clear
  split
  · exact ⟨le_rfl, fun _ => h1⟩
  · exact h1.mono (by omega)

theorem iter_asc {it b : Nat} {K : Tree} (h : K.Asc (base (it + 1))) : (iter k ac c t it b K).Asc (base it) := by
  unfold iter
  split
  · exact (body_asc h).mono (by omega)
  · exact ⟨le_rfl, fun _ => body_asc h⟩

theorem last_asc {it : Nat} : (last k it).Asc (base it) := by
  simp [last, Tree.Asc]

theorem loop_asc : ∀ {n it : Nat}, (loop k ac c t n it).Asc (base it)
  | 0, it => last_asc
  | n + 1, it => by unfold loop; split; exacts [iter_asc loop_asc, last_asc]

theorem rest_asc {w x tot off : Nat} : (rest k ac c t w x tot off).Asc 11 := by
  have h0 : (loop k ac c t (blocks ac) 0).Asc 15 := loop_asc.mono (by decide)
  have h : (if t < experts k then .free 14 (TileRegion k c t x off) noWords (loop k ac c t (blocks ac) 0) else loop k ac c t (blocks ac) 0 : Tree).Asc 14 := by
    split
    · exact ⟨le_rfl, h0⟩
    · exact h0.mono (by omega)
  refine ⟨le_rfl, fun _ => ?_⟩
  unfold totals
  split
  · refine ⟨le_rfl, fun _ => ?_⟩
    dsimp only
    split
    · exact ⟨le_rfl, h⟩
    · exact h.mono (by omega)
  · exact h.mono (by omega)

theorem middle_asc {w x s0 s5 : Nat} : (middle k ac c t w x s0 s5).Asc 8 := by
  refine ⟨le_rfl, fun _ => ⟨by omega, fun a => ?_⟩⟩
  dsimp only
  split
  · exact ⟨le_rfl, fun _ => rest_asc⟩
  · exact rest_asc.mono (by omega)

theorem sums_asc {w x : Nat} : (sums k ac c t w x).Asc 2 := by
  refine ⟨le_rfl, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ?_⟩⟩⟩⟩⟩
  dsimp only
  split
  · exact ⟨le_rfl, fun _ => middle_asc⟩
  · exact middle_asc.mono (by omega)

theorem thread_asc : (thread k ac c t).Asc 0 := by
  refine ⟨le_rfl, fun _ => ?_⟩
  dsimp only
  split
  · exact ⟨by omega, fun _ => sums_asc⟩
  · exact sums_asc.mono (by omega)
end

end Lachesis.Llama4RoutingNext
