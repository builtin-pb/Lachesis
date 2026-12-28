import Kernels.MegaMhc.Ranks

/-! # The ranks of the uses of the shared array

Each use of a slot of the shared array has a rank in the slot's round (`Ways.Rank`), by the split. The rounds: for the residual and x of hidden block `k`, warp 0's copy, Post's loads and stores, warp 3's copies to global memory; for the weights of `k % 2`, warp 1's copy and the products; for the coefficients, warp 3's copy and Post's loads; for the sums, Post's stores and the loads of warp 3 and of the draining warps. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

abbrev resC (k : Nat) : List Nat := [resE k, resF k, resR k]
abbrev fnC (b : Nat) : List Nat := [fnE b, fnF b]
abbrev coefC (z : Nat) : List Nat := [cE z, cF z]
abbrev sumC : List Nat := [sumE, sumF]
theorem spun_ok : (∀ k < 4, Ways.spun (resC k) = true) ∧ (∀ z < 2, Ways.spun (coefC z) = true) ∧ Ways.spun sumC = true := by decide +kernel
theorem no_commit_ok : (∀ k < 4, Ways.commits.contains (resE k) = false ∧ Ways.commits.contains (resR k) = false) ∧ ∀ z < 2, Ways.commits.contains (cE z) = false := by decide +kernel

section
variable {el h l : Bool} {c w : Nat}
theorem ep_res {k : Nat} (hk : k < 4) : (⟨resE k, 18 + 30 * k, true, c, 24⟩ : Epoch) ∈ epochs 0 el h l c ∧ (⟨resF k, 31 + 30 * k, false, c, 24⟩ : Epoch) ∈ epochs 0 el h l c := by
  unfold epochs; simp only [ite_true, List.mem_flatMap, List.mem_range]
  exact ⟨⟨k, hk, by simp⟩, ⟨k, hk, by simp⟩⟩
theorem ep_fn {k : Nat} (hk : k < 4) : (⟨fnE (k % 2), 14 + 29 * k, true, 2 * c + k / 2, 48⟩ : Epoch) ∈ epochs 1 el h l c ∧ (⟨fnF (k % 2), 18 + 29 * k, true, 2 * c + k / 2, 48⟩ : Epoch) ∈ epochs 1 el h l c ∧ (⟨fnF (k % 2), 30 + 29 * k, false, 2 * c + k / 2, 48⟩ : Epoch) ∈ epochs 1 el h l c := by
  unfold epochs; simp only [ite_true, one_ne_zero, ite_false, List.mem_flatMap, List.mem_range]
  exact ⟨⟨k, hk, by simp⟩, ⟨k, hk, by simp⟩, ⟨k, hk, by simp⟩⟩
theorem ep_mul (h1 : 1 ≤ c % 6) (h2 : c % 6 ≤ 4) : let s := c / 6; let k := c % 6 - 1
    (⟨fnF (k % 2), 8, true, 2 * s + k / 2 + 1, 8⟩ : Epoch) ∈ epochs 2 true h l c ∧ (⟨fnE (k % 2), 756, false, 2 * s + k / 2, 8⟩ : Epoch) ∈ epochs 2 true h l c ∧ (⟨dE (s % 2), 8, true, s / 2, 2⟩ : Epoch) ∈ epochs 2 true h l c ∧ (⟨dF (s % 2), 756, false, s / 2, 2⟩ : Epoch) ∈ epochs 2 true h l c ∧
      ∀ r < 8, (⟨aF (r % 4), mIn r, true, 8 * s + 2 * k + r / 4 + 1, 32⟩ : Epoch) ∈ epochs 2 true h l c ∧ (⟨aE (r % 4), mOut r, false, 8 * s + 2 * k + r / 4, 32⟩ : Epoch) ∈ epochs 2 true h l c := by
  dsimp only
  unfold epochs
  simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ite_false, ite_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, show ¬(c % 6 = 0 ∨ c % 6 = 5) by omega, List.mem_append, List.mem_flatMap, List.mem_range]
  refine ⟨.inl (by simp), .inl (by simp), .inl (by simp), .inl (by simp), fun r hr => ⟨.inr ⟨r, hr, by simp [mIn]⟩, .inr ⟨r, hr, by simp [mOut]⟩⟩⟩
theorem ep_coef : (∀ k < 4, (⟨resR k, 30 + 60 * k, true, c + 1, 24⟩ : Epoch) ∈ epochs 3 true h l c ∧ (⟨resE k, if k < 3 then 68 + 60 * k else if l then 248 else 280, false, c, 24⟩ : Epoch) ∈ epochs 3 true h l c) ∧
    (⟨sumF, if el then if l then 260 else 292 else if l then 152 else 165, true, c + 1, 24⟩ : Epoch) ∈ epochs 3 el h l c ∧ (⟨sumE, if l then 298 else 330, false, c, 24⟩ : Epoch) ∈ epochs 3 true h l c ∧
      (l = false → (⟨cE ((c + 1) % 2), 225, true, (c + 1) / 2, 12⟩ : Epoch) ∈ epochs 3 true h l c ∧ (⟨cF ((c + 1) % 2), 271, false, (c + 1) / 2, 12⟩ : Epoch) ∈ epochs 3 true h l c) := by
  refine ⟨fun k hk => ?_, ?_, ?_, ?_⟩
  · unfold epochs; simp only [show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, ite_false, ite_true, List.mem_append, List.mem_flatMap, List.mem_range]
    exact ⟨.inl ⟨k, hk, by simp⟩, .inl ⟨k, hk, by simp⟩⟩
  · unfold epochs; cases el <;> simp
  · unfold epochs; simp
  · rintro rfl; unfold epochs; simp
theorem ep_postP (h1 : 4 ≤ w) (h2 : w < 12) (h3 : c % 6 = 0) : let s := c / 6
    (⟨cF (s % 2), 6, true, s / 2 + 1, 2⟩ : Epoch) ∈ epochs w el h l c ∧ (⟨cE (s % 2), 43, false, s / 2, 2⟩ : Epoch) ∈ epochs w true h l c := by
  dsimp only; unfold epochs
  simp only [show ¬w = 0 by omega, show ¬w = 1 by omega, show ¬w = 2 by omega, show ¬w = 3 by omega, h2, h3, ite_true, ite_false]
  exact ⟨by simp, by simp⟩
theorem ep_postE (h1 : 4 ≤ w) (h2 : w < 12) (h3 : c % 6 = 5) : let s := c / 6
    (⟨sumE, 7, true, s, 4⟩ : Epoch) ∈ epochs w el h l c ∧ (⟨sumF, if h then 39 else 50, false, s, 4⟩ : Epoch) ∈ epochs w true h l c := by
  dsimp only; unfold epochs
  simp only [show ¬w = 0 by omega, show ¬w = 1 by omega, show ¬w = 2 by omega, show ¬w = 3 by omega, h2, h3, ite_true, ite_false, show ¬(5 = 0) by decide]
  exact ⟨by simp, by simp⟩
theorem ep_postK (h1 : 4 ≤ w) (h2 : w < 12) (h3 : 1 ≤ c % 6) (h4 : c % 6 ≤ 4) : let s := c / 6; let k := c % 6 - 1; let g := w / 4 - 1
    (⟨resF k, 10, true, s + 1, 4⟩ : Epoch) ∈ epochs w el h l c ∧ (⟨resR k, 749 + 2 * g, false, s, 4⟩ : Epoch) ∈ epochs w true h l c ∧
      ∀ r < 4, (⟨aE (g + 2 * (r % 2)), aIn g r, true, 8 * s + 2 * k + r / 2, 32⟩ : Epoch) ∈ epochs w el h l c ∧ (⟨aF (g + 2 * (r % 2)), aOut g r, false, 8 * s + 2 * k + r / 2, 32⟩ : Epoch) ∈ epochs w el h l c := by
  dsimp only; unfold epochs
  simp only [show ¬w = 0 by omega, show ¬w = 1 by omega, show ¬w = 2 by omega, show ¬w = 3 by omega, h2, show ¬c % 6 = 0 by omega, show ¬c % 6 = 5 by omega, ite_true, ite_false, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
  exact ⟨by simp, by simp, fun r hr => ⟨.inl (.inr ⟨r, hr, by simp [aIn]⟩), .inl (.inr ⟨r, hr, by simp [aOut]⟩)⟩⟩
theorem ep_drain (h1 : 12 ≤ w) : (⟨dF (c % 2), 21, true, c / 2 + 1, 12⟩ : Epoch) ∈ epochs w el h l c ∧ (⟨sumF, if el then 71 else 69, true, c + 1, 24⟩ : Epoch) ∈ epochs w el h l c ∧
    (⟨dE (c % 2), 65, false, c / 2, 12⟩ : Epoch) ∈ epochs w true h l c ∧ (⟨sumE, (if w = 12 then 95 else 91) + if h then 0 else 15, false, c, 24⟩ : Epoch) ∈ epochs w true h l c := by
  unfold epochs
  simp only [show ¬w = 0 by omega, show ¬w = 1 by omega, show ¬w = 2 by omega, show ¬w = 3 by omega, show ¬w < 12 by omega, ite_true, ite_false, List.mem_append, List.mem_cons]
  exact ⟨by simp, by simp, by simp, by simp⟩
end

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X}
section
variable {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool}

/-- What the epochs count at the turn `i` that a leg is. -/
theorem Use.counts (U : W.Use e u j x it p wr) {i : Nat} (hj : j + (W.who u).skip = 7 + i) (hi : i < (W.who u).turns) (h16 : (W.who u).w < 16) {r : Epoch} (hr : ∀ last, last = decide (i + 1 = (W.who u).turns) → r ∈ epochs (W.who u).w (W.who u).el (W.who u).half last (i % 24)) :
    r.y ∈ words ∧ (r.hop = false → holds r.y (W.who u).w (W.who u).el = true) ∧ (bif r.hop then W.hops u r.y (W.base u j + r.o) else W.arrs u r.y (W.base u j + r.o)) = r.v + r.R * (i / 24) :=
  let ⟨h1, _, h2, h3⟩ := W.epoch U.tag hj hi h16 (hr _ rfl); ⟨h1, h2, h3⟩

/-- **Warp 0's copies** of split `s`. -/
theorem Use.residual_fill (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {q : Nat} {last : Bool} (ht : x.1 = .res q last) {b : Buf} {o k : Nat} {a : Box} (hk : k < 4) (hp : p = .fill b o (226304 + 8 * k) a) {ob : Nat} (hl : X.H.In e (sm ⟨S, u.1⟩ u.2.1 ob)) (hob : ob < 226304) :
    (∃ i0 b', X.H.ev e = .unit i0 b' ∧ X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .bulkMb) ∧ b'.op.obj = false ∧ b'.op.operand? = none ∧ ((∃ s, b'.op = .copy s) ∨ b'.op = .write .weak 0)) ∧ ∃ s, j + (W.who u).skip = 7 + s ∧ W.Rank (X.H.CompletedBy e) e u (resC k) (3 * s) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, s, hs, hj, -⟩ := hw
  have hi : s < (W.who u).turns := by unfold Who.turns; simp [h1, h2, hs]
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  rw [ht, hp] at hn
  simp only [within, Bool.and_eq_true, Nat.ble_eq, show (226304 + 8 * k - 226304) / 8 = k by omega] at hn
  obtain ⟨-, -, e1⟩ := U.counts hj hi (by omega) (r := ⟨resE k, 18 + 30 * k, true, s % 24, 24⟩) (fun last _ => by rw [h1]; exact (ep_res hk).1)
  obtain ⟨-, -, e2⟩ := U.counts hj hi (by omega) (r := ⟨resF k, 31 + 30 * k, false, s % 24, 24⟩) (fun last _ => by rw [h1]; exact (ep_res hk).2)
  simp only [Bool.cond_true, Bool.cond_false] at e1 e2
  have e2 : W.arrs u (1024 + (226304 + 8 * k)) (W.base u j + (31 + 30 * k)) = s % 24 + 24 * (s / 24) := by rw [show 1024 + (226304 + 8 * k) = resF k by change _ = 227328 + 8 * k; omega]; exact e2
  obtain ⟨F, T⟩ := U.fill B hm hp (by omega) hl hob hn.1 hn.2 e1 e2
  refine ⟨F, s, hj, T.rank (fun h0 => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [resC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show 3 * s % 3 = 0 by omega]; rfl
  · omega
  · rw [show (3 * s + 1) % 3 = 1 by omega]; change 227328 + 8 * k = _; omega
  · omega

/-- What a fill's event is. -/
def Filling (W : Ways X) (e : X.E) (u : Threads S) (n : Nat) : Prop := ∃ i0 b', X.H.ev e = .unit i0 b' ∧ X.H.ev i0 = .own u (u, n) 0 (.issue .bulkMb) ∧ b'.op.obj = false ∧ b'.op.operand? = none ∧ ((∃ s, b'.op = .copy s) ∨ b'.op = .write .weak 0)

/-- **Warp 1's copies**: they wait for both words. -/
theorem Use.fn_fill (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {last : Bool} (ht : x.1 = .fn last) {b : Buf} {o k h : Nat} (hk : k < 4) (hp : p = .fill b o (226400 + 8 * (k % 2)) (.wt k h)) {ob : Nat} (hl : X.H.In e (sm ⟨S, u.1⟩ u.2.1 ob)) (hob : ob < 226304) :
    W.Filling e u (W.base u j + it.o) ∧ ∃ s, j + (W.who u).skip = 7 + s ∧ W.Rank (X.H.CompletedBy e) e u (fnC (k % 2)) (2 * (2 * s + k / 2)) ∧ ∀ {P : X.E → Prop}, X.Lasts P → ∀ {m : Nat}, m < 2 * s + k / 2 → W.Reaches P u (fnF (k % 2)) m → P e := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, s, hs, hj, -⟩ := hw
  have hi : s < (W.who u).turns := by unfold Who.turns; simp [h1, h2, hs]
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  rw [ht, hp] at hn
  simp only [within, Bool.and_eq_true, Nat.ble_eq] at hn
  obtain ⟨-, -, e1⟩ := U.counts hj hi (by omega) (r := ⟨fnE (k % 2), 14 + 29 * k, true, 2 * (s % 24) + k / 2, 48⟩) (fun last _ => by rw [h1]; exact (ep_fn hk).1)
  obtain ⟨-, -, e2⟩ := U.counts hj hi (by omega) (r := ⟨fnF (k % 2), 18 + 29 * k, true, 2 * (s % 24) + k / 2, 48⟩) (fun last _ => by rw [h1]; exact (ep_fn hk).2.1)
  obtain ⟨-, -, e3⟩ := U.counts hj hi (by omega) (r := ⟨fnF (k % 2), 30 + 29 * k, false, 2 * (s % 24) + k / 2, 48⟩) (fun last _ => by rw [h1]; exact (ep_fn hk).2.2)
  simp only [Bool.cond_true, Bool.cond_false] at e1 e2 e3
  have e3 : W.arrs u (1024 + (226400 + 8 * (k % 2))) (W.base u j + (30 + 29 * k)) = 2 * (s % 24) + k / 2 + 48 * (s / 24) := by rw [show 1024 + (226400 + 8 * (k % 2)) = fnF (k % 2) by change _ = 227424 + 8 * (k % 2); omega]; exact e3
  obtain ⟨F, T⟩ := U.fill B hm hp (by omega) hl hob (by omega) hn.2 e1 e3
  obtain ⟨-, T'⟩ := U.fill B hm hp (by omega) hl hob (by omega) hn.2 e2 e3
  refine ⟨F, s, hj, T.rank (fun h0 => ⟨?_, ?_⟩) ?_ ?_, fun L _ hm' R => T'.gets L (by omega) R⟩ <;> simp only [fnC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show 2 * (2 * s + k / 2) % 2 = 0 by omega]; rfl
  · omega
  · rw [show (2 * (2 * s + k / 2) + 1) % 2 = 1 by omega]; change 227424 + 8 * (k % 2) = _; omega
  · omega

/-- **Warp 3's copies of the coefficients** in split `s`, for the next. -/
theorem Use.coef_fill (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {last : Bool} {q : Nat} (ht : x.1 = .coef true last q) {b : Buf} {o z : Nat} {a : Box} (hz : z = (q + 1) % 2) (hp : p = .fill b o (226528 + 8 * z) a) {ob : Nat} (hl : X.H.In e (sm ⟨S, u.1⟩ u.2.1 ob)) (hob : ob < 226304) :
    W.Filling e u (W.base u j + it.o) ∧ ∃ s, j + (W.who u).skip = 7 + s ∧ z = (s + 1) % 2 ∧ W.Rank (X.H.CompletedBy e) e u (coefC z) (2 * ((s + 1) / 2)) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, s, hs, hj, hq, hla, -⟩ := hw
  have hi : s < (W.who u).turns := by unfold Who.turns; simp [h1, hs]
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  rw [ht, hp] at hn
  simp only [within, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at hn
  have hla' : ∀ l, l = decide (s + 1 = (W.who u).turns) → l = false := by
    intro l hl; rw [hl, ← hn.1.1, hla]; unfold Who.last Who.turns; simp [h1]
  have hz' : z = (s + 1) % 2 := by omega
  obtain ⟨-, -, e1⟩ := U.counts hj hi (by omega) (r := ⟨cE ((s % 24 + 1) % 2), 225, true, (s % 24 + 1) / 2, 12⟩) (fun l hl => by rw [h1, ← h2]; exact ((ep_coef (el := true)).2.2.2 (hla' l hl)).1)
  obtain ⟨-, -, e2⟩ := U.counts hj hi (by omega) (r := ⟨cF ((s % 24 + 1) % 2), 271, false, (s % 24 + 1) / 2, 12⟩) (fun l hl => by rw [h1, ← h2]; exact ((ep_coef (el := true)).2.2.2 (hla' l hl)).2)
  simp only [Bool.cond_true, Bool.cond_false] at e1 e2
  rw [show (s % 24 + 1) % 2 = z by omega] at e1 e2
  have e2 : W.arrs u (1024 + (226528 + 8 * z)) (W.base u j + 271) = (s % 24 + 1) / 2 + 12 * (s / 24) := by rw [show 1024 + (226528 + 8 * z) = cF z by change _ = 227552 + 8 * z; omega]; exact e2
  obtain ⟨F, T⟩ := U.fill B hm hp (by omega) hl hob hn.1.2 hn.2 e1 e2
  refine ⟨F, s, hj, hz', T.rank (fun h0 => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [coefC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show 2 * ((s + 1) / 2) % 2 = 0 by omega]; rfl
  · omega
  · rw [show (2 * ((s + 1) / 2) + 1) % 2 = 1 by omega]; change 227552 + 8 * z = _; omega
  · omega

set_option maxRecDepth 100000 in
private theorem first_all : (Tag.all.all fun t => t.log.items.all fun it => match t, it.place with | .go 3 i, some (.fill ..) => Nat.beq i 0 && Nat.beq (Cnt.run (1024 + 226528) ⟨0, 0, 0⟩ (upto (Tag.go 3 i).marks it.o)).a 0 | _, _ => true) = true := by decide +kernel
/-- **Those of the first tile**, before the loop. -/
theorem Use.coef_first (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {i : Nat} (ht : x.1 = .go 3 i) {b : Buf} {o : Nat} {a : Box} (hp : p = .fill b o 226528 a) {ob : Nat} (hl : X.H.In e (sm ⟨S, u.1⟩ u.2.1 ob)) (hob : ob < 226304) :
    W.Filling e u (W.base u j + it.o) ∧ j + (W.who u).skip = 6 ∧ (W.who u).w = 3 ∧ (W.who u).el = true ∧ W.Rank (X.H.CompletedBy e) e u (coefC 0) 0 := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨hj, hg, -⟩ := hw
  have hL := List.all_eq_true.1 (List.all_eq_true.1 first_all x.1 (Tag.mem_all _ (W.tag_ok u U.tag))) it U.item
  rw [U.place, ht, hp] at hL
  simp only [Bool.and_eq_true, Nat.beq_eq] at hL
  have h3 : (W.who u).w = 3 ∧ (W.who u).el = true := by
    obtain ⟨rfl, -⟩ := hL
    unfold Who.goes at hg
    split at hg
    · next h => rw [Tag.go.injEq] at hg; omega
    (repeat' split at hg) <;> simp_all <;> omega
  have e2 : W.arrs u (1024 + 226528) (W.base u j + it.o) = 0 := by
    unfold arrs
    rw [W.cnt_leg u _ U.tag U.lt.le, hj, Who.stands_six, ht]
    exact hL.2
  obtain ⟨F, T⟩ := U.fill B hm hp (by omega) hl hob le_rfl le_rfl (y := 0) rfl e2
  refine ⟨F, hj, h3.1, h3.2, T.rank (fun h0 => ?_) ?_ ?_⟩
  · omega
  · rfl
  · exact Nat.zero_le _

/-- **Warp 3's copies to global memory**. -/
theorem Use.coef_save (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {last : Bool} {q : Nat} (ht : x.1 = .coef true last q) {b : Buf} {o k : Nat} {three : Bool} (hk : k < 4) (hp : p = .save b o (.big k three)) {ob : Nat} (hl : X.H.In e (sm ⟨S, u.1⟩ u.2.1 ob)) :
    (∃ i0 b', X.H.ev e = .unit i0 b' ∧ X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .bulkGroup) ∧ b'.op.obj = false) ∧ ∃ s, j + (W.who u).skip = 7 + s ∧ W.Rank (X.Ends e) e u (resC k) (3 * s + 2) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, s, hs, hj, hq, hla, -⟩ := hw
  have hi : s < (W.who u).turns := by unfold Who.turns; simp [h1, hs]
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht, hp] at hn
  rw [ht] at hL
  simp only [within, lined, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_true, Bool.false_or] at hn hL
  have hL := List.all_eq_true.1 hL.2 k (List.mem_range.2 hk)
  rw [Bool.and_eq_true] at hL
  have hla' : ∀ l, l = decide (s + 1 = (W.who u).turns) → l = last := by
    intro l hl; rw [hl, hla]; unfold Who.last Who.turns; simp [h1]
  obtain ⟨-, -, e1⟩ := U.counts hj hi (by omega) (r := ⟨resR k, 30 + 60 * k, true, s % 24 + 1, 24⟩) (fun l hl => by rw [h1, ← h2]; exact ((ep_coef (el := true)).1 k hk).1)
  obtain ⟨g1, g2, e2⟩ := U.counts hj hi (by omega) (r := ⟨resE k, if k < 3 then 68 + 60 * k else if last then 248 else 280, false, s % 24, 24⟩) (fun l hl => by rw [h1, ← h2, hla' l hl]; exact ((ep_coef (el := true)).1 k hk).2)
  simp only [Bool.cond_true, Bool.cond_false] at e1 e2 g1 g2
  have hc : commits.contains (resE k) = false := (no_commit_ok.1 k hk).1
  obtain ⟨F, T⟩ := U.save B hm hp hl hn.1 hn.2 (od := saveB last k) (by unfold saveA saveB; split <;> [omega; (split <;> omega)]) (by unfold saveB; split <;> [omega; (split <;> omega)]) (by rw [ht]; exact hL.1) (by rw [ht]; exact hL.2) e1 e2 g1 hc (g2 trivial)
  refine ⟨F, s, hj, T.rank (fun h0 => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [resC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show (3 * s + 2) % 3 = 2 by omega]; rfl
  · omega
  · rw [show (3 * s + 2 + 1) % 3 = 0 by omega]; rfl
  · omega

/-- **A lane's access has the rank that its waits say**, and past the elected lane's proxy fence too. -/
theorem Turn.own_rank {u : Threads S} {C : List Nat} {r y n y' n' : Nat} (T : W.Turn (X.H.BasePath e) e u y n y' n') (F : W.Reaches (X.Since (Fenced X e u)) u y' n') (h1 : C.getD (r % C.length) 0 = y ∧ (r - 1) / C.length < n) (h2 : C.getD ((r + 1) % C.length) 0 = y') (h3 : n' ≤ r / C.length) : W.Rank (X.H.BasePath e) e u C r ∧ W.Rank (Fenced X e u) e u C r :=
  ⟨T.rank (fun _ => h1) h2 h3, (⟨T.gets, F⟩ : W.Turn _ e u y n y' n').rank (fun _ => h1) h2 h3⟩

theorem fence_led {t : Tag} (hf : ([true, false].all fun h => (t.led h).has .proxy t.fence) = true) (h : Bool) : (t.led h).has .proxy t.fence = true := List.all_eq_true.1 hf h (by cases h <;> simp)

/-- **Post's rows.** -/
theorem Use.row_rank (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {g q k : Nat} {el st : Bool} (ht : x.1 = .postK g el q k) {o a : Nat} (hp : p = .sm st 4 o (.row a)) (ho : o ≠ 226588) :
    (∃ k fp op, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly st op) ∧ ∃ s, j + (W.who u).skip = 7 + (6 * s + 1 + k) ∧ W.Rank (X.H.BasePath e) e u (resC k) (3 * s + 1) ∧ W.Rank (Fenced X e u) e u (resC k) (3 * s + 1) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, hg, hel, hk, s, hs, hj, hq, -⟩ := hw
  have hi : 6 * s + 1 + k < (W.who u).turns := by unfold Who.turns; simp only [show ¬((W.who u).w = 0 ∨ (W.who u).w = 1) by omega, show ¬(W.who u).w = 2 by omega, show ¬(W.who u).w = 3 by omega, h2, ite_true, ite_false]; omega
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht, hp] at hn
  rw [ht] at hL
  simp only [within, lined, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hn hL
  have a1 : (6 * s + 1 + k) % 24 % 6 = k + 1 := by omega
  have a2 : (6 * s + 1 + k) % 24 / 6 = s % 4 := by omega
  have E := fun (el h l : Bool) => ep_postK (el := el) (h := h) (l := l) h1 h2 (c := (6 * s + 1 + k) % 24) (by omega) (by omega)
  dsimp only at E
  rw [a1, a2, ← hg, Nat.add_sub_cancel] at E
  have hc : commits.contains (resR k) = false := (no_commit_ok.1 k hk).2
  have hb : ∀ h, (x.1.led h).barrier false = 734 + 2 * g := fun h => by rw [ht]; rfl
  obtain ⟨F, T, T'⟩ := U.plain B hm hp (by decide) ho (i := 6 * s + 1 + k) (by omega) hi (by omega) (by omega) (by rw [ht]; exact hL.1.1) (by rw [ht]; exact hn.2.le) (oi := 10) (oo := fun _ => 749 + 2 * g) hn.1 (E _ _ _).1 (fun h => (E true h _).2.1) hc (fun h => by rw [hb]; omega)
  have T' := T' (fun h => ⟨by rw [ht]; exact fence_led hL.1.2 h, by rw [hb, ht]; change _ < 742 + 2 * g; omega, by rw [ht]; change 742 + 2 * g < _; omega⟩)
  refine ⟨F, s, by omega, T.own_rank T' ⟨?_, ?_⟩ ?_ ?_⟩ <;> simp only [resC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show (3 * s + 1) % 3 = 1 by omega]; rfl
  · omega
  · rw [show (3 * s + 1 + 1) % 3 = 2 by omega]; rfl
  · omega

/-- **Post's loads of the coefficients.** -/
theorem Use.coef_rank (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {g q : Nat} {el st : Bool} (ht : x.1 = .postP g el q) {o : Nat} {ρ : Rel} (hp : p = .sm st 16 o ρ) (ho : o ≠ 226588) :
    (∃ k fp op, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly st op) ∧ ∃ s, j + (W.who u).skip = 7 + 6 * s ∧ q = s % 4 ∧ W.Rank (X.H.BasePath e) e u (coefC (q % 2)) (2 * (s / 2) + 1) ∧ W.Rank (Fenced X e u) e u (coefC (q % 2)) (2 * (s / 2) + 1) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, hg, hel, s, hs, hj, hq, -⟩ := hw
  have hi : 6 * s < (W.who u).turns := by unfold Who.turns; simp only [show ¬((W.who u).w = 0 ∨ (W.who u).w = 1) by omega, show ¬(W.who u).w = 2 by omega, show ¬(W.who u).w = 3 by omega, h2, ite_true, ite_false]; omega
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht, hp] at hn
  rw [ht] at hL
  simp only [within, lined, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hn hL
  have E := fun (el h l : Bool) => ep_postP (el := el) (h := h) (l := l) h1 h2 (c := (6 * s) % 24) (by omega)
  dsimp only at E
  rw [show 6 * s % 24 / 6 = q by omega] at E
  have hc : commits.contains (cE (q % 2)) = false := no_commit_ok.2 _ (Nat.mod_lt _ (by decide))
  have hb : ∀ h, (x.1.led h).barrier false = 31 := fun h => by rw [ht]; rfl
  obtain ⟨F, T, T'⟩ := U.plain B hm hp (by decide) ho (i := 6 * s) (by omega) hi (by omega) (by omega) (by rw [ht]; exact hL.1) (by rw [ht]; exact hn.2.le) (oi := 6) (oo := fun _ => 43) hn.1 (E _ _ _).1 (fun h => (E true h _).2) hc (fun h => by rw [hb]; omega)
  have T' := T' (fun h => ⟨by rw [ht]; exact fence_led hL.2 h, by rw [hb, ht]; change _ < 40; omega, by rw [ht]; change 40 < _; omega⟩)
  refine ⟨F, s, hj, hq, T.own_rank T' ⟨?_, ?_⟩ ?_ ?_⟩ <;> simp only [coefC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show (2 * (s / 2) + 1) % 2 = 1 by omega]; rfl
  · omega
  · rw [show (2 * (s / 2) + 1 + 1) % 2 = 0 by omega]; rfl
  · omega

/-- **Post's stores of the sums.** -/
theorem Use.sum_rank (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {g q : Nat} {el h last : Bool} (ht : x.1 = .postE g el q h last) {o : Nat} (hp : p = .sm true 4 o .sum) (ho : o ≠ 226588) :
    (∃ k fp op, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly true op) ∧ ∃ s, j + (W.who u).skip = 7 + (6 * s + 5) ∧ W.Rank (X.H.BasePath e) e u sumC (2 * s) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, hg, hel, hh, s, hs, hj, hq, -⟩ := hw
  have hi : 6 * s + 5 < (W.who u).turns := by unfold Who.turns; simp only [show ¬((W.who u).w = 0 ∨ (W.who u).w = 1) by omega, show ¬(W.who u).w = 2 by omega, show ¬(W.who u).w = 3 by omega, h2, ite_true, ite_false]; omega
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht, hp] at hn
  rw [ht] at hL
  simp only [within, lined, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hn hL
  have E := fun (el h l : Bool) => ep_postE (el := el) (h := h) (l := l) h1 h2 (c := (6 * s + 5) % 24) (by omega)
  dsimp only at E
  rw [show (6 * s + 5) % 24 / 6 = s % 4 by omega] at E
  obtain ⟨F, T, -⟩ := U.plain B hm hp (by decide) ho (i := 6 * s + 5) (by omega) hi (by omega) (by omega) (by rw [ht]; exact hL) (by rw [ht]; exact hn.2.le) (oi := 7) (oo := fun h => if h then 39 else 50) hn.1 (E _ _ _).1 (fun h => (E true h _).2) (by decide) (fun h => by rw [ht]; change (if h then 28 else 39) < if h then 39 else 50; cases h <;> simp)
  refine ⟨F, s, by omega, T.rank (fun _ => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [sumC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show 2 * s % 2 = 0 by omega]; rfl
  · omega
  · rw [show (2 * s + 1) % 2 = 1 by omega]; rfl
  · omega

/-- **Warp 3's loads of the sums**, -/
theorem Use.lane_rank (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {q : Nat} {el last : Bool} (ht : x.1 = .coef el last q) {o : Nat} (hp : p = .sm false 4 o .lane) (ho : o ≠ 226588) :
    (∃ k fp op, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly false op) ∧ ∃ s, j + (W.who u).skip = 7 + s ∧ W.Rank (X.H.BasePath e) e u sumC (2 * s + 1) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, s, hs, hj, hq, hla, -⟩ := hw
  have hi : s < (W.who u).turns := by unfold Who.turns; simp [h1, hs]
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht, hp] at hn
  rw [ht] at hL
  simp only [within, lined, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hn hL
  have hla' : decide (s + 1 = (W.who u).turns) = last := by rw [hla]; unfold Who.last Who.turns; simp [h1]
  have E := fun (el h : Bool) => ep_coef (el := el) (h := h) (l := last) (c := s % 24)
  obtain ⟨F, T, -⟩ := U.plain B hm hp (by decide) ho hj hi (by omega) (by omega) (by rw [ht]; exact hL.1) (by rw [ht]; exact hn.2.le) (oo := fun _ => if last then 298 else 330) hn.1 (by rw [h1, hla', ← h2]; exact (E _ _).2.1) (fun h => by rw [h1, hla']; exact (E true h).2.2.1) (by decide) (fun h => by rw [ht]; change (if last then 286 else 318) < if last then 298 else 330; cases last <;> simp)
  refine ⟨F, s, hj, T.rank (fun _ => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [sumC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show (2 * s + 1) % 2 = 1 by omega]; rfl
  · omega
  · rw [show (2 * s + 1 + 1) % 2 = 0 by omega]; rfl
  · omega
/-- and the draining warps'. -/
theorem Use.drain_rank (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {q : Nat} {w12 el h last : Bool} (ht : x.1 = .drain w12 el q h last) {o : Nat} (hp : p = .sm false 4 o .drain) (ho : o ≠ 226588) :
    (∃ k fp op, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly false op) ∧ ∃ s, j + (W.who u).skip = 7 + s ∧ W.Rank (X.H.BasePath e) e u sumC (2 * s + 1) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, -, hel, hh, s, hs, hj, hq, hla, -⟩ := hw
  have hi : s < (W.who u).turns := by unfold Who.turns; simp only [show ¬((W.who u).w = 0 ∨ (W.who u).w = 1) by omega, show ¬(W.who u).w = 2 by omega, show ¬(W.who u).w = 3 by omega, show ¬(W.who u).w < 12 by omega, h2, ite_true, ite_false, hs]
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht, hp] at hn
  rw [ht] at hL
  simp only [within, lined, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hn hL
  have E := fun (el h l : Bool) => ep_drain (el := el) (h := h) (l := l) (c := s % 24) h1
  obtain ⟨F, T, -⟩ := U.plain B hm hp (by decide) ho hj hi (by omega) (by omega) (by rw [ht]; exact hL.1.1.1.1.1) (by rw [ht]; exact hn.2.le) (oo := fun h => (if (W.who u).w = 12 then 95 else 91) + if h then 0 else 15) hn.1 (by rw [hel]; exact (E _ _ _).2.1) (fun h => (E true h _).2.2.2) (by decide) (fun h => by rw [ht]; change (if h then 72 else 87) < _; cases h <;> simp <;> split <;> omega)
  refine ⟨F, s, hj, T.rank (fun _ => ⟨?_, ?_⟩) ?_ ?_⟩ <;> simp only [sumC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show (2 * s + 1) % 2 = 1 by omega]; rfl
  · omega
  · rw [show (2 * s + 1 + 1) % 2 = 0 by omega]; rfl
  · omega

/-- **A product's access** in split `s` and at hidden block `k`: past the after-fence at `oi`, and done at the commit before `oo`. -/
theorem Use.product (B : W.Begun) (U : W.Use e u j x it p wr) {q k n o xo : Nat} {acc : Bool} (ht : x.1 = .mulK true q k) (hp : p = .mma q n o xo acc) {i0 : X.E} {b : Access Loc X.E .unit} (h : X.H.ev e = .unit i0 b)
    (h0 : X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue (.mma ((W.who u).base + 128 + 24 * q) (64, 24) false))) (hb : b.op.obj = false) :
    ∃ s, j + (W.who u).skip = 7 + (6 * s + 1 + k) ∧ s < (W.who u).splits ∧ k < 4 ∧ q = s % 2 ∧ (W.who u).w = 2 ∧ (W.who u).el = true ∧ ∀ {y oi v R y' oo v' R' : Nat}, x.1.has .after oi = true → oi < it.o → it.o < oo → commits.contains y' = true →
      (∀ h l, (⟨y, oi, true, v, R⟩ : Epoch) ∈ epochs 2 true h l ((6 * s + 1 + k) % 24)) → (∀ h l, (⟨y', oo, false, v', R'⟩ : Epoch) ∈ epochs 2 true h l ((6 * s + 1 + k) % 24)) →
      W.Turn (X.H.CompletedBy e) e u y (v + R * ((6 * s + 1 + k) / 24)) y' (v' + R' * ((6 * s + 1 + k) / 24)) := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨h1, h2, hk, s, hs, hj, hq, -⟩ := hw
  have hi : 6 * s + 1 + k < (W.who u).turns := by unfold Who.turns; simp only [h1, show ¬(2 = 0 ∨ 2 = 1) by decide, ite_true, ite_false]; omega
  refine ⟨s, by omega, hs, hk, hq, h1, h2.symm, fun ha hio hoo hc r1 r2 => ?_⟩
  obtain ⟨-, -, e1⟩ := U.counts (by omega) hi (by omega) (fun l _ => by rw [h1, ← h2]; exact r1 _ l)
  obtain ⟨g1, g2, e2⟩ := U.counts (by omega) hi (by omega) (fun l _ => by rw [h1, ← h2]; exact r2 _ l)
  simp only [Bool.cond_true, Bool.cond_false] at e1 e2 g1 g2
  have hi0 : X.H.issueOf e = some i0 := by simp [issueOf, h]
  have hob : X.H.obj e = false := (obj_unit h).trans hb
  refine ⟨gets_tc U.tag ha h0 rfl hi0 hob (by omega) e1.ge, ?_⟩
  exact e2 ▸ (B.commits g1 hc (g2 trivial) h0 rfl hi0 hob).mono ((W.cnt_mono u _ (by omega)).1)
end
end Ways
end Lachesis.MegaMhc
