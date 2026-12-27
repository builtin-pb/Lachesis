import Kernels.GatedDelta.State
import Kernels.GatedDelta.InverseResidue

/-! # The checks of a chunk of the state's warps depend on residues of its number -/

namespace Lachesis.GatedDelta.State
open Front Flow
open Inverse (hold tell cell gate hold_plain tell_plain gate_mod)
variable {p i n n' : Nat}

theorem prod_mod {j : Nat} (h : n % 5 = n' % 5) : prod n j = prod n' j := by rw [prod, prod, h]
theorem value_mod (h : n % 3 = n' % 3) : value n = value n' := by rw [value, value, h]
theorem output_mod (h : n % 2 = n' % 2) : output n = output n' := by rw [output, output, h]

/-- A slot of one stage with two turns to a chunk. -/
theorem holdTwice_plain {x : Channel} {back : Bool} {u r : Nat} (hx : x = .ks ∨ x = .qs) :
    (hold x back i n u r).plain = (hold x back 0 n' u r).plain := by
  rcases hx with rfl | rfl <;>
  · simp only [hold, Op.plain, Channel.word, Channel.turn, Channel.depth, Op.wait.injEq, MbWord.mk.injEq, true_and, and_true, Nat.mod_one]
    omega

theorem holdState_plain {back : Bool} {u r : Nat} (h : (n+i) % 2 = n' % 2) :
    (hold .state back i n u r).plain = (hold .state back 0 n' u r).plain := by
  simp only [hold, Op.plain, Channel.word, Channel.turn, Channel.depth, Op.wait.injEq, MbWord.mk.injEq, true_and, and_true, Nat.mod_one]
  omega

theorem tellOne_plain {x : Channel} {back : Bool} {u q r : Nat} (h : x.depth = 1) :
    (tell x back i n u q r).plain = (tell x back 0 n' u q r).plain :=
  tell_plain (by rw [h, Nat.mod_one, Nat.mod_one])

set_option maxRecDepth 100000 in
theorem check1_mod (h : n % 10 = n' % 10) : check1 p i n = check1 p 0 n' := by
  unfold check1
  rw [← part_plain, ← part_plain (as := enter p 0 n')]
  have w {r} := hold_plain (i := i) (x := .gate) (back := false) (u := 0) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have e : (enter p i n).map Code.plain = (enter p 0 n').map Code.plain := by
    simp only [enter, List.map_cons, List.map_nil, Code.plain, w, prod_mod (show n % 5 = n' % 5 by omega)]
  have a : gates n = gates n' := by simp only [gates, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  have b : gates (n+1) = gates (n'+1) := by simp only [gates, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  have c : ring n = ring n' := by simp only [ring, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  rw [e, a, b, c, show n%5 = n'%5 by omega]

set_option maxRecDepth 100000 in
theorem check2_mod (h : (n+i) % 2 = n' % 2) : check2 p i n = check2 p 0 n' := by
  unfold check2
  rw [← part_plain, ← part_plain (as := rounded p 0 n')]
  have w {r} := holdState_plain (back := false) (u := 0) (r := r) h
  have a {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .state) (back := b) (u := u) (q := q) (r := r) rfl
  have c {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .rounded) (back := b) (u := u) (q := q) (r := r) rfl
  have e : (rounded p i n).map Code.plain = (rounded p 0 n').map Code.plain := by
    simp only [rounded, List.map_cons, List.map_nil, Code.plain, w, a, c]
  have b : turns i n = turns 0 n' := by simp only [turns, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  have b' : turns i (n+1) = turns 0 (n'+1) := by simp only [turns, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  rw [e, b, b']

set_option maxRecDepth 100000 in
theorem check3_mod (h : n % 5 = n' % 5) : check3 p i n = check3 p 0 n' := by
  unfold check3
  rw [← part_plain, ← part_plain (as := decays p 0 n')]
  have w {q r} := tell_plain (i := i) (x := .gate) (back := true) (u := 0) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have g {j} := gate_mod (j := j) h
  have v {j} := prod_mod (j := j) h
  have e : (decays p i n).map Code.plain = (decays p 0 n').map Code.plain := by
    simp only [decays, List.map_cons, List.map_nil, Code.plain, w, g, v]
  have c : ring n = ring n' := by simp only [ring, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  rw [e, c]

set_option maxRecDepth 100000 in
theorem check4_mod (h : n % 6 = n' % 6) : check4 p i n = check4 p 0 n' := by
  unfold check4
  rw [← part_plain, ← part_plain (as := values p 0 n')]
  have w {r} := hold_plain (i := i) (x := .value) (back := false) (u := 0) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have e : (values p i n).map Code.plain = (values p 0 n').map Code.plain := by
    simp only [values, List.map_cons, List.map_nil, Code.plain, w, value_mod (show n % 3 = n' % 3 by omega)]
  have a : vals n = vals n' := by simp only [vals, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  have b : vals (n+1) = vals (n'+1) := by simp only [vals, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  rw [e, a, b, show n%3 = n'%3 by omega]

set_option maxRecDepth 100000 in
theorem check5_mod : check5 p i n = check5 p 0 n' := by
  unfold check5
  rw [← part_plain, ← part_plain (as := residual p 0 n')]
  have w {b u r} := holdTwice_plain (i := i) (n := n) (n' := n') (x := .ks) (back := b) (u := u) (r := r) (.inl rfl)
  have w' {b u r} := holdTwice_plain (i := i) (n := n) (n' := n') (x := .qs) (back := b) (u := u) (r := r) (.inr rfl)
  have a {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .ks) (back := b) (u := u) (q := q) (r := r) rfl
  have b {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .qs) (back := b) (u := u) (q := q) (r := r) rfl
  have c {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .residual) (back := b) (u := u) (q := q) (r := r) rfl
  have e : (residual p i n).map Code.plain = (residual p 0 n').map Code.plain := by
    simp only [residual, List.map_cons, List.map_nil, Code.plain, w, w', a, b, c]
  rw [e]

theorem check6_mod (h : n % 3 = n' % 3) : check6 p i n = check6 p 0 n' := by
  unfold check6
  rw [← part_plain, ← part_plain (as := returned p 0 n')]
  have w {q r} := tell_plain (i := i) (x := .value) (back := true) (u := 0) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have e : (returned p i n).map Code.plain = (returned p 0 n').map Code.plain := by
    unfold returned; split <;> simp only [List.map_cons, List.map_nil, Code.plain, w]
  rw [e, h]

set_option maxRecDepth 100000 in
theorem check7_mod : check7 p i n = check7 p 0 n' := by
  unfold check7
  rw [← part_plain, ← part_plain (as := corrected p 0 n')]
  have a {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .ks) (back := b) (u := u) (q := q) (r := r) rfl
  have b {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .correction) (back := b) (u := u) (q := q) (r := r) rfl
  have c {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .decayed) (back := b) (u := u) (q := q) (r := r) rfl
  have e : (corrected p i n).map Code.plain = (corrected p 0 n').map Code.plain := by
    simp only [corrected, List.map_cons, List.map_nil, Code.plain, a, b, c]
  rw [e]

theorem check8_mod (h : n % 4 = n' % 4) : check8 p i n = check8 p 0 n' := by
  unfold check8
  rw [← part_plain, ← part_plain (as := room p 0 n')]
  have w {r} := hold_plain (i := i) (x := .output) (back := true) (u := 0) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have e : (room p i n).map Code.plain = (room p 0 n').map Code.plain := by simp only [room, List.map_cons, List.map_nil, Code.plain, w]
  have a : outs n = outs n' := by simp only [outs, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  have b : outs (n+1) = outs (n'+1) := by simp only [outs, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  rw [e, a, b, show n%2 = n'%2 by omega]

set_option maxRecDepth 100000 in
theorem check9_mod (h : n % 2 = n' % 2) : check9 p i n = check9 p 0 n' := by
  unfold check9
  rw [← part_plain, ← part_plain (as := stored p 0 n')]
  have w {b u r} := holdTwice_plain (i := i) (n := n) (n' := n') (x := .qs) (back := b) (u := u) (r := r) (.inr rfl)
  have a {b u q r} := tellOne_plain (i := i) (n := n) (n' := n') (x := .qs) (back := b) (u := u) (q := q) (r := r) rfl
  have b {q r} := tell_plain (i := i) (x := .output) (back := false) (u := 0) (r := r) (q := q) (n := n) (n' := n') (by simp only [Channel.depth]; omega)
  have e : (stored p i n).map Code.plain = (stored p 0 n').map Code.plain := by
    simp only [stored, List.map_cons, List.map_nil, Code.plain, w, a, b, output_mod h]
  rw [e, h]

end Lachesis.GatedDelta.State
