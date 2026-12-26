import Kernels.FA4Causal.Tell

/-! # What warps 8 to 11 tell of a tile

For a lane, which has two rows of a tile, `u = 0, 1`: the scales taken (`Scaled`), the sums laid out (`Quot`), the log-sum-exp (`LogW`), in the terms of `Reckon`.
-/

namespace Lachesis.FA4Causal.V
open Front Flow
open Lachesis.Float (bf16 f32 Arith)

/-- The sums `o` of a row times its scale `a`. -/
def Times (a : Nat) (o w : Nat → Nat) : Prop := ∀ c < 128, G .mul [o c, a] (w c)
/-- The sums `o` over the sum of the weights `S`, in bf16, two to a word of `D`. -/
def Quot (S : Nat) (o D : Nat → Nat) : Prop := ∃ r, Float.Holds .rcp true [if nonzero S then S else oneW] r ∧ ∀ c < 128, ∃ v, G .mul [o c, r] v ∧ Half v (halfOf D c)
/-- The log-sum-exp from the sum of the weights and the maximum. -/
def LogW (s S M l : Nat) : Prop := ∃ y g a h, G .mul [s, M] y ∧ Float.Holds .lg2 true [S] g ∧ G .add [y, g] a ∧ G .mul [a, 0x3f317218] h ∧ l = if nonzero S then h else negInf

def againNotes (t j u : Nat) (o w : Nat → Nat) : List Note :=
  (List.range 8).flatMap fun i => [⟨t, j, 50 * u + 5 + 2 * i, (List.range 16).map fun e => o (16 * i + e)⟩, ⟨t, j, 50 * u + 6 + 2 * i, (List.range 16).map fun e => w (16 * i + e)⟩]
/-- **A row's scale taken**, `a`, and whether it is below 1 told in the vote, `b`; then the sums scaled, or left. -/
inductive Scaled (t j u : Nat) : List Note → Prop
  | no {a b} (hb : b = if below1 a then 1 else 0) : Scaled t j u [⟨t, j, 50 * u + 1, [a]⟩, ⟨t, j, 50 * u + 3, [b]⟩]
  | yes {a b o w} (hb : b = if below1 a then 1 else 0) (h : Times a o w) : Scaled t j u (⟨t, j, 50 * u + 1, [a]⟩ :: ⟨t, j, 50 * u + 3, [b]⟩ :: againNotes t j u o w)
def laidNotes (t n u S M : Nat) (o D : Nat → Nat) : List Note :=
  ⟨t, n, 50 * u + 1, [S]⟩ :: ⟨t, n, 50 * u + 2, [M]⟩ :: (List.range 8).flatMap fun i => [⟨t, n, 50 * u + 7 + 3 * i, (List.range 16).map fun e => o (16 * i + e)⟩,
    ⟨t, n, 50 * u + 8 + 3 * i, (List.range 4).map fun e => D (8 * i + e)⟩, ⟨t, n, 50 * u + 9 + 3 * i, (List.range 4).map fun e => D (8 * i + 4 + e)⟩]
/-- The blocks of keys from the `j`-th on, and the tile's end: `r0`, `r1` say whether the lane's two rows are among the queries. -/
inductive Later8 (t s n : Nat) (r0 r1 : Prop) [Decidable r0] [Decidable r1] : Nat → List Note → Prop
  | block {j ns0 ns1 ns} (hj : j < n) (h0 : Scaled t j 0 ns0) (h1 : Scaled t j 1 ns1) (later : Later8 t s n r0 r1 (j + 1) ns) : Later8 t s n r0 r1 j (ns0 ++ (ns1 ++ ns))
  | done {S0 M0 S1 M1 l0 l1 : Nat} {o0 D0 o1 D1 : Nat → Nat} (h0 : Quot S0 o0 D0) (h1 : Quot S1 o1 D1) (h2 : LogW s S0 M0 l0) (h3 : LogW s S1 M1 l1) :
      Later8 t s n r0 r1 n (laidNotes t n 0 S0 M0 o0 D0 ++ (laidNotes t n 1 S1 M1 o1 D1 ++ ((if r0 then [⟨t, n, 100, [l0]⟩] else []) ++ (if r1 then [⟨t, n, 101, [l1]⟩] else []))))
/-- **All tiles of a lane of warps 8 to 11**, from the block's `i`-th on. -/
inductive Tiles8 (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) : Nat → List Note → Prop
  | done : Tiles8 k q c W w l W.T []
  | tile {i ns ns'} (hi : i < W.T) (h : Later8 (i + 1) (sc k) (W.n k q c i) (q.row0 (W.block k c i) + rowOf w l < q.queries) (q.row0 (W.block k c i) + rowOf w l + 128 < q.queries) 1 ns) (later : Tiles8 k q c W w l (i + 1) ns') : Tiles8 k q c W w l i (ns ++ ns')

/-! ## From the lines' expressions -/

section
variable {f g : Nat → Nat} {n : Nat}
theorem ex_mod {x : Nat} (b : Bool) : f32.ex b (x % 2 ^ 32) = f32.ex b x := Float.f32_ex_mod ..
theorem holds_mod {o : Float.Fn} {b : Bool} {x r : Nat} (h : Float.Holds o b [x] r) : Float.Holds o b [x % 2 ^ 32] r := by
  unfold Float.Holds at h ⊢; simpa only [List.map_cons, List.map_nil, ex_mod] using h
theorem below1_mod {x : Nat} : below1 (x % 2 ^ 32) = below1 x := by unfold below1; rw [ex_mod]
theorem nonzero_mod {x : Nat} : nonzero (x % 2 ^ 32) = nonzero x := by unfold nonzero; rw [ex_mod]
theorem below_ {x p : Nat} (h : (AluOp.fsetp ⟨true, false, false, false⟩ f32 false 1).gives [x, oneW] p = true) : (if (p != 0) != false then 1 else 0) = if below1 (x % 2 ^ 32) then 1 else 0 := by
  rw [fset_ h, below1_mod]; unfold below1; split <;> simp_all

/-- A number of a pair times one that stands twice. -/
def mulE (a b r : Nat) : Ex := .a2 mul2 (pairE a b) (.var r)
theorem mul_ {a b r y : Nat} (hr : Twice (f r) y) (h : Has f (mulE a b r) n) {i : Nat} (hi : i < 2) : G .mul [f (if i = 0 then a else b) % 2 ^ 32, y] (bits n (32 * i) 32) := by
  obtain ⟨u, _, hu, rfl, h⟩ := h
  have := two h hi
  simpa only [List.map_cons, List.map_nil, pair_ hu hi, hr.at hi] using this
theorem times_ {O C : Nat → Nat} {r y : Nat} (hr : Twice (f r) y) (h : ∀ e < 16, Has f (.part 32 (e % 2) (mulE (O (2 * (e / 2))) (O (2 * (e / 2) + 1)) r)) (f (C e))) (hO : ∀ e < 16, f (O e) = g (O e)) : ∀ e < 16, G .mul [g (O e) % 2 ^ 32, y] (f (C e)) := fun e he => by
  obtain ⟨u, hu, h1⟩ := h e he
  have := mul_ hr hu (Nat.mod_lt e (by decide : 0 < 2))
  rw [← h1] at this; rw [← hO e he]
  rcases Nat.mod_two_eq_zero_or_one e with a | a <;> simp only [a, ↓reduceIte, Nat.one_ne_zero] at this
  · rwa [show 2 * (e / 2) = e by omega] at this
  · rwa [show 2 * (e / 2) + 1 = e by omega] at this
/-- Both numbers of a pair times one, in bf16. -/
def outE (a b r : Nat) : Ex := .a2 cvt2 (.part 32 1 (mulE a b r)) (.part 32 0 (mulE a b r))
theorem out_word {a b r y : Nat} (hr : Twice (f r) y) (h : Has f (outE a b r) n) : (∃ v, G .mul [f a % 2 ^ 32, y] v ∧ Half v (bits n 0 16)) ∧ ∃ v, G .mul [f b % 2 ^ 32, y] v ∧ Half v (bits n 16 16) := by
  obtain ⟨_, _, ⟨u, hu, rfl⟩, ⟨u', hu', rfl⟩, h⟩ := h
  obtain ⟨h1, h2, -⟩ := halves h
  exact ⟨⟨_, mul_ hr hu' (i := 0) (by decide), h1⟩, ⟨_, mul_ hr hu (i := 1) (by decide), h2⟩⟩
theorem quot_ {O C : Nat → Nat} {r y : Nat} (hr : Twice (f r) y) (h : ∀ v < 8, Has f (outE (O (2 * v)) (O (2 * v + 1)) r) (f (C v))) (hO : ∀ e < 16, f (O e) = g (O e)) :
    ∀ e < 16, ∃ v, G .mul [g (O e) % 2 ^ 32, y] v ∧ Half v (bits (f (C (e / 2))) (16 * (e % 2)) 16) := fun e he => by
  obtain ⟨h1, h2⟩ := out_word hr (h (e / 2) (by omega))
  rw [← hO e he]
  rcases Nat.mod_two_eq_zero_or_one e with a | a <;> rw [a]
  · rwa [show 2 * (e / 2) = e by omega] at h1
  · rwa [show 2 * (e / 2) + 1 = e by omega] at h2
/-- Numbers in eight stretches of 16. -/
def oct (fs : List (Nat → Nat)) (R : List Nat) (c : Nat) : Nat := fs.getD (c / 16) id (R.getD c 0)
def octW (fs : List (Nat → Nat)) (R : List Nat) (c : Nat) : Nat := fs.getD (c / 8) id (R.getD c 0)
theorem all8 {P : Nat → Prop} (h : ∀ i < 8, ∀ e < 16, P (16 * i + e)) : ∀ c < 128, P c := fun c hc => by
  have := h (c / 16) (by omega) (c % 16) (Nat.mod_lt _ (by decide)); rwa [show 16 * (c / 16) + c % 16 = c by omega] at this
theorem oct_at {fs : List (Nat → Nat)} {R : List Nat} {i e : Nat} (he : e < 16) : oct fs R (16 * i + e) = fs.getD i id (R.getD (16 * i + e) 0) := by unfold oct; rw [show (16 * i + e) / 16 = i by omega]
theorem octW_at {fs : List (Nat → Nat)} {R : List Nat} {i e : Nat} (he : e < 16) : octW fs R ((16 * i + e) / 2) = fs.getD i id (R.getD (8 * i + e / 2) 0) := by unfold octW; rw [show (16 * i + e) / 2 = 8 * i + e / 2 by omega, show (8 * i + e / 2) / 8 = i by omega]
theorem half_at {D : Nat → Nat} {i e : Nat} : halfOf D (16 * i + e) = bits (D ((16 * i + e) / 2)) (16 * (e % 2)) 16 := by unfold halfOf; rw [show (16 * i + e) % 2 = e % 2 by omega]
theorem rcp_ {S u v r : Nat} (h1 : (AluOp.fsetp ⟨true, false, true, false⟩ f32 false 1).gives [S, 0] u = true) (h2 : AluOp.selp.gives [S, oneW, u] v = true) (h3 : Float.Holds .rcp true [v] r) : Float.Holds .rcp true [if nonzero (S % 2 ^ 32) then S % 2 ^ 32 else oneW] r := by
  have e : v = if nonzero S then S else oneW := by rw [sel_ h2, fset_ h1]; unfold nonzero; split <;> simp_all
  rw [e] at h3; rw [nonzero_mod]
  split at h3 <;> rename_i e'
  · rw [ite_eq_left e']; exact holds_mod h3
  · rw [ite_eq_right e']; exact h3
theorem log_ {s S M u y g a h l : Nat} (hs : s < 2 ^ 32) (h1 : G .mul [s, M] y) (h2 : Float.Holds .lg2 true [S] g) (h3 : G .add [y, g] a) (h4 : G .mul [a, 1060205080] h) (h5 : AluOp.selp.gives [h, 4286578688, u] l = true) (hu : u = if nonzero (S % 2 ^ 32) then 1 else 0) :
    LogW s (S % 2 ^ 32) (M % 2 ^ 32) l := by
  refine ⟨y, g, a, h, ?_, holds_mod h2, h3, h4, ?_⟩
  · have := G_mod h1; simpa only [List.map_cons, List.map_nil, Nat.mod_eq_of_lt hs] using this
  · rw [sel_ h5, hu]; split <;> simp_all [negInf]
theorem nonzero_ {S u : Nat} (h1 : (AluOp.fsetp ⟨true, false, true, false⟩ f32 false 1).gives [S, 0] u = true) : u = if nonzero (S % 2 ^ 32) then 1 else 0 := by rw [fset_ h1, nonzero_mod]; rfl
theorem twice_mod {u v : Nat} (h : (AluOp.pack 32).gives [v, v] u = true) : Twice u (v % 2 ^ 32) := pack_parts h
end
end Lachesis.FA4Causal.V
