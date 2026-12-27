import Kernels.GatedDelta.Inverse

/-! # The checks of a pair of chunks depend on residues of its number -/

namespace Lachesis.GatedDelta.Inverse
open Front Flow
variable {p i n n' : Nat}

theorem hold_plain {x : Channel} {back : Bool} {u r : Nat} (h : n % (2 * x.depth) = n' % (2 * x.depth)) (hx : x ≠ .state) :
    (hold x back i n u r).plain = (hold x back 0 n' u r).plain := by
  cases x <;> simp only [hold, Op.plain, Channel.word, Channel.turn, Channel.depth, Op.wait.injEq, MbWord.mk.injEq, true_and, and_true, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at h hx ⊢ <;>
    cases back <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The products' turns alternate within a chunk. -/
theorem holdProduct_plain {back : Bool} {u r : Nat} (h : n % 2 = n' % 2) :
    (hold .kk back i n u r).plain = (hold .kk back 0 n' u r).plain := by
  simp only [hold, Op.plain, Channel.word, Channel.turn, Channel.depth, Op.wait.injEq, MbWord.mk.injEq, true_and, and_true] at h ⊢
  cases back <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem tell_plain {x : Channel} {back : Bool} {u q r : Nat} (h : n % x.depth = n' % x.depth) :
    (tell x back i n u q r).plain = (tell x back 0 n' u q r).plain := by
  simp only [tell, Op.plain, Channel.word, h]

theorem gate_mod {j : Nat} (h : n % 5 = n' % 5) : gate n j = gate n' j := by rw [gate, gate, h]
theorem beta_mod {j : Nat} (h : n % 5 = n' % 5) : beta n j = beta n' j := by rw [beta, beta, h]
theorem inv_mod {u : Nat} (h : n % 3 = n' % 3) : inv n u = inv n' u := by simp only [inv]; omega
theorem keys_eq {f : Nat → Regs} (h : f n = f n') : keys (f n) = keys (f n') := by rw [h]

theorem check1_mod (h : n % 10 = n' % 10) : check1 p i n = check1 p 0 n' := by
  unfold check1
  rw [← piece_plain, ← piece_plain (as := part1 p 0 n')]
  have g0 {j} : gate n j = gate n' j := gate_mod (by omega)
  have g1 {j} : gate (n+1) j = gate (n'+1) j := gate_mod (by omega)
  have g2 {j k} : gate (n+k%2) j = gate (n'+k%2) j := gate_mod (by omega)
  have b0 {j} : beta n j = beta n' j := beta_mod (by omega)
  have b1 {j} : beta (n+1) j = beta (n'+1) j := beta_mod (by omega)
  have w0 {u r} := hold_plain (i := i) (x := .beta) (back := false) (u := u) (r := r) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega) (by simp)
  have w1 {u r} := hold_plain (i := i) (x := .beta) (back := false) (u := u) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have w2 {u r} := hold_plain (i := i) (x := .gate) (back := false) (u := u) (r := r) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega) (by simp)
  have w3 {u r} := hold_plain (i := i) (x := .gate) (back := false) (u := u) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have w4 {u q r} := tell_plain (i := i) (x := .gate) (back := true) (u := u) (r := r) (q := q) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega)
  have w5 {u q r} := tell_plain (i := i) (x := .gate) (back := true) (u := u) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have e : (part1 p i n).map Code.plain = (part1 p 0 n').map Code.plain := by
    simp only [part1, gates, powers, betas, List.map_append, List.map_cons, List.map_nil, Code.plain, g0, g1, g2, b0, b1, w0, w1, w2, w3, w4, w5]
  rw [e]
  have : fives n n = fives n' n' := by simp only [fives, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  have : byFive n = byFive n' := by simp only [byFive, fives, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  rfl

theorem check2_mod (h : n % 6 = n' % 6) : check2 p i n = check2 p 0 n' := by
  unfold check2
  rw [← piece_plain, ← piece_plain (as := part2 p 0 n')]
  have v0 {u} : inv n u = inv n' u := inv_mod (by omega)
  have w0 {u r} := hold_plain (i := i) (x := .inverse) (back := true) (u := u) (r := r) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega) (by simp)
  have w1 {u r} := hold_plain (i := i) (x := .inverse) (back := true) (u := u) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have w2 {u r} := holdProduct_plain (i := i) (back := false) (u := u) (r := r) (n := n+1) (n' := n'+1) (by omega)
  have w3 {u r} := holdProduct_plain (i := i) (back := false) (u := u) (r := r) (n := n) (n' := n') (by omega)
  have w4 {u q r} := tell_plain (i := i) (x := .kk) (back := true) (u := u) (r := r) (q := q) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega)
  have w5 {u q r} := tell_plain (i := i) (x := .kk) (back := true) (u := u) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have e : (part2 p i n).map Code.plain = (part2 p 0 n').map Code.plain := by
    simp only [part2, scaled, diagonal, joined, List.map_append, List.map_cons, List.map_nil, Code.plain, v0, w0, w1, w2, w3, w4, w5]
  rw [e]
  have : threes n n = threes n' n' := by simp only [threes, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  have : byThree n = byThree n' := by simp only [byThree, threes, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  rfl

theorem check3_mod (h : n % 30 = n' % 30) : check3 p i n = check3 p 0 n' := by
  unfold check3
  rw [← piece_plain, ← piece_plain (as := kept p 0 n')]
  have b0 {j} : beta n j = beta n' j := beta_mod (by omega)
  have b1 {j} : beta (n+1) j = beta (n'+1) j := beta_mod (by omega)
  have v0 {u} : inv n u = inv n' u := inv_mod (by omega)
  have w0 {u q r} := tell_plain (i := i) (x := .beta) (back := true) (u := u) (r := r) (q := q) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega)
  have w1 {u q r} := tell_plain (i := i) (x := .beta) (back := true) (u := u) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have w2 {u q r} := tell_plain (i := i) (x := .inverse) (back := false) (u := u) (r := r) (q := q) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega)
  have w3 {u q r} := tell_plain (i := i) (x := .inverse) (back := false) (u := u) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have e : (kept p i n).map Code.plain = (kept p 0 n').map Code.plain := by
    simp only [kept, List.map_append, List.map_cons, List.map_nil, Code.plain, b0, b1, v0, w0, w1, w2, w3]
  rw [e]
  have : fives (n+2) (n+2) = fives (n'+2) (n'+2) := by simp only [fives, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  have : threes n (n+2) = threes n' (n'+2) := by simp only [threes, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  have : byFive n = byFive n' := by simp only [byFive, fives, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  have : byThree n = byThree n' := by simp only [byThree, threes, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  rfl

theorem check4_mod (h : n % 4 = n' % 4) : check4 p i n = check4 p 0 n' := by
  unfold check4
  rw [← piece_plain, ← piece_plain (as := weighed p 0 n')]
  have w0 {u r} := holdProduct_plain (i := i) (back := false) (u := u) (r := r) (n := n+1) (n' := n'+1) (by omega)
  have w1 {u r} := holdProduct_plain (i := i) (back := false) (u := u) (r := r) (n := n) (n' := n') (by omega)
  have w2 {u r} := hold_plain (i := i) (x := .weights) (back := true) (u := u) (r := r) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega) (by simp)
  have w3 {u r} := hold_plain (i := i) (x := .weights) (back := true) (u := u) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have w4 {u q r} := tell_plain (i := i) (x := .kk) (back := true) (u := u) (r := r) (q := q) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega)
  have w5 {u q r} := tell_plain (i := i) (x := .kk) (back := true) (u := u) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have w6 {u q r} := tell_plain (i := i) (x := .weights) (back := false) (u := u) (r := r) (q := q) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega)
  have w7 {u q r} := tell_plain (i := i) (x := .weights) (back := false) (u := u) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have e : (weighed p i n).map Code.plain = (weighed p 0 n').map Code.plain := by
    simp only [weighed, List.map_append, List.map_cons, List.map_nil, Code.plain, w0, w1, w2, w3, w4, w5, w6, w7]
  rw [e]
  have : twos n = twos n' := by simp only [twos, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  have : twos (n+2) = twos (n'+2) := by simp only [twos, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  simp only [this]
  rfl

end Lachesis.GatedDelta.Inverse
