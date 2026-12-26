import Kernels.TopK.R3
import Kernels.TopK.L2

/-! # SINGLE1's first phase: the scores counted by their first digits, and each thread's least and greatest key of the bin -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

section
variable {t : Thread k} {a : SgA}
/-- A visit: the score `x` with the key `K` is counted. -/
def sgV (w b K x lo hi : Nat) (X : Nat → Nat → Tree) : Tree := .act (.atom (.alu (.add 32)) (dis 32 (AluOp.apply (.add 32) [w + 1280, AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 19], 8188]]) 528) 1) fun _ => .act (.pick cvS [x]) fun y =>
  X (AluOp.selp.apply [AluOp.apply (.min 32 false) [lo, K], lo, AluOp.apply (.setp .eq 32 false) [b, scB (y.getD 0 0)]]) (AluOp.selp.apply [AluOp.apply (.max 32 false) [hi, K], hi, AluOp.apply (.setp .eq 32 false) [b, scB (y.getD 0 0)]])
/-- The visits of the two halves of a word, of a halfword. -/
def sgL1 (w b u lo hi : Nat) (X : Nat → Nat → Tree) : Tree := sgV w b (kx (AluOp.apply (.shl 32) [u, 16])) (AluOp.apply (.shl 32) [u, 16]) lo hi X
def sgH1 (w b u lo hi : Nat) (X : Nat → Nat → Tree) : Tree := sgV w b (kx (AluOp.apply (.and 32) [u, 4294901760])) (AluOp.apply (.and 32) [u, 4294901760]) lo hi X
/-- The visits of a vector. -/
def sg4 (w b a lo hi : Nat) (X : Nat → Nat → Tree) : Tree := .act (.ld (.sp .global) 4 2 a) fun v => sgL1 w b (v.getD 0 0) lo hi fun lo hi => sgH1 w b (v.getD 0 0) lo hi fun lo hi => sgL1 w b (v.getD 1 0) lo hi fun lo hi => sgH1 w b (v.getD 1 0) lo hi X
/-- The trees by their lines. -/
def sgZ (t : Thread k) (F : Nat) (a : SgA) (lo hi : Nat) : Tree := T12048 (t := t) F a.s a.n a.b0 a.bz a.pb a.i a.p a.rm lo hi a.g a.ab a.nl a.bs
def sgM (t : Thread k) (F : Nat) (a : SgA) (lo hi : Nat) : Tree := T11813 (t := t) F a.s a.n a.b0 a.bz a.pb a.i a.p a.rm (m4e a.n) lo hi a.g a.ab a.nl
def sgP (t : Thread k) (F m : Nat) (a : SgA) (lo hi i j : Nat) : Tree := T11707 (t := t) F m a.s a.n a.b0 a.bz a.pb a.i a.p a.rm (m4e a.n) lo hi j a.g a.ab a.nl i
def sgR (t : Thread k) (F : Nat) (a : SgA) (lo hi i : Nat) : Tree := T34769 (t := t) F a.s a.n a.g a.b0 a.ab a.bz a.pb a.i a.p a.rm a.nl (m4e a.n) lo hi i
/-- The compiler takes two vectors a round, and an odd last one by itself. -/
theorem sgB_eq {F : Nat} {a : SgA} : sgB (t := t) F a.s a.n a.b0 a.bz a.pb a.i a.p a.rm a.g a.ab a.nl = br (AluOp.apply (.setp .ge 32 false) [v54 k t, m4e a.n]) (br (AluOp.apply (.setp .eq 32 false) [AluOp.apply (.shr 32 false) [r45e t a.n, 12], 0]) (sgP t F F a 4294967295 0 (v54 k t) 0) (sgR t F a 4294967295 0 (v54 k t))) (sgM t F a 4294967295 0) := rfl
set_option maxRecDepth 100000 in
theorem sgR_eq (F lo hi i : Nat) : sgR t F a lo hi i = sg4 (win k t) a.b0 (dis 64 (adG (bsA t a.s) i) 0) lo hi fun lo hi => sgM t F a lo hi := rfl
set_option maxRecDepth 100000 in
theorem sgP_eq (F m lo hi i j : Nat) : sgP t F (m + 1) a lo hi i j = .tau (sg4 (win k t) a.b0 (dis 64 (adG (bsA t a.s) i) 0) lo hi fun lo hi => sg4 (win k t) a.b0 (dis 64 (adG (bsA t a.s) i) 8192) lo hi fun lo hi =>
    br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [j, 2], AluOp.apply (.and 32) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [r45e t a.n, 12], 1], 2097150]])
      (br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.and 32) [r45e t a.n, 4096], 0]) (sgR t F a lo hi (AluOp.apply (.add 32) [i, 8192])) (sgM t F a lo hi))
      (sgP t F m a lo hi (AluOp.apply (.add 32) [i, 8192]) (AluOp.apply (.add 32) [j, 2]))) := rfl
set_option maxRecDepth 100000 in
theorem sgM_eq (F lo hi : Nat) (hb : a.bs = bsA t a.s) : ∃ X Y Z, sgM t F a lo hi = br (AluOp.apply (.setp .ge 32 false) [AluOp.apply (.add 32) [m4e a.n, v2 k t], a.n]) (br (AluOp.apply (.setp .lt 32 false) [r50e t a.n, 7168]) X (br (AluOp.apply (.setp .lt 32 false) [r53e t a.n, 4]) Y (br (AluOp.apply (.setp .eq 32 false) [r54e t a.n, 1]) Z
    (.act (.ld (.sp .global) 2 1 (dis 64 (adG a.bs (AluOp.apply (.add 32) [m4e a.n, v2 k t])) 0)) fun u => sgL1 (win k t) a.b0 (u.getD 0 0) lo hi (sgZ t F a))))) (sgZ t F a lo hi) := by
  unfold sgZ; rw [hb]; exact ⟨_, _, _, rfl⟩
set_option maxRecDepth 100000 in
theorem sgZ_bar (F lo hi : Nat) : ∃ K, sgZ t F a lo hi = .act (.bar 5310) K := ⟨_, rfl⟩
end

attribute [local irreducible] TopK.sgV

/-- The least and the greatest key of bin `b` among the block's scores `l`. -/
def mnL (k : KLaunch) (d : KDecoded) (ρ L r b : Nat) (l : List Nat) : Nat := leastK b 4294967295 (l.map fun p => val k d ρ L (st L r + p))
def mxL (k : KLaunch) (d : KDecoded) (ρ L r b : Nat) (l : List Nat) : Nat := mostK b 0 (l.map fun p => val k d ρ L (st L r + p))
theorem mnL_add {ρ L r b i : Nat} {l : List Nat} : mnL k d ρ L r b (l ++ [i]) = mnS b (mnL k d ρ L r b l) (val k d ρ L (st L r + i)) := by unfold mnL leastK; rw [List.map_append, List.foldl_append]; rfl
theorem mxL_add {ρ L r b i : Nat} {l : List Nat} : mxL k d ρ L r b (l ++ [i]) = mxS b (mxL k d ρ L r b l) (val k d ρ L (st L r + i)) := by unfold mxL mostK; rw [List.map_append, List.foldl_append]; rfl
theorem leastK_lt {b : Nat} : ∀ {l : List Nat} {lo : Nat}, lo < 2 ^ 32 → leastK b lo l < 2 ^ 32 := fun {l lo} h => Nat.lt_of_le_of_lt (leastK_le (b := b) (l := l) (lo := lo)).1 h
theorem leastK_ex {b : Nat} : ∀ {l : List Nat} {lo : Nat}, leastK b lo l = lo ∨ ∃ x ∈ l, sbn x = b ∧ leastK b lo l = ek x
  | [], _ => .inl rfl
  | a :: l, lo => by
    have e : leastK b lo (a :: l) = leastK b (mnS b lo a) l := rfl
    rw [e]
    rcases leastK_ex (b := b) (l := l) (lo := mnS b lo a) with h | ⟨x, h1, h2, h3⟩
    · rw [h]; unfold mnS; split
      · rename_i hb
        rcases Nat.le_total lo (ek a) with h' | h'
        · left; omega
        · right; exact ⟨a, by simp, hb, by omega⟩
      · exact .inl rfl
    · exact .inr ⟨x, by simp [h1], h2, h3⟩
theorem mostK_ex {b : Nat} : ∀ {l : List Nat} {hi : Nat}, mostK b hi l = hi ∨ ∃ x ∈ l, sbn x = b ∧ mostK b hi l = ek x
  | [], _ => .inl rfl
  | a :: l, hi => by
    have e : mostK b hi (a :: l) = mostK b (mxS b hi a) l := rfl
    rw [e]
    rcases mostK_ex (b := b) (l := l) (hi := mxS b hi a) with h | ⟨x, h1, h2, h3⟩
    · rw [h]; unfold mxS; split
      · rename_i hb
        rcases Nat.le_total (ek a) hi with h' | h'
        · left; omega
        · right; exact ⟨a, by simp, hb, by omega⟩
      · exact .inl rfl
    · exact .inr ⟨x, by simp [h1], h2, h3⟩
theorem mnL_lt {ρ L r b : Nat} {l : List Nat} : mnL k d ρ L r b l < 2 ^ 32 := leastK_lt (by decide)
theorem mxL_lt {ρ L r b : Nat} {l : List Nat} : mxL k d ρ L r b l < 2 ^ 32 := by
  unfold mxL
  rcases mostK_ex (b := b) (l := l.map fun p => val k d ρ L (st L r + p)) (hi := 0) with h | ⟨x, h1, _, h3⟩
  · rw [h]; decide
  · rw [h3]; obtain ⟨p, _, rfl⟩ := List.mem_map.1 h1; exact ek_lt val_lt
/-- **What the least is**: at most each visited key of the bin, and one of them, or `2 ^ 32 - 1` if there is none. -/
theorem mnL_facts {ρ L r b : Nat} {l : List Nat} : (∀ p ∈ l, sbn (val k d ρ L (st L r + p)) = b → mnL k d ρ L r b l ≤ kp k d ρ L r p) ∧ (mnL k d ρ L r b l = 2 ^ 32 - 1 ∨ ∃ p ∈ l, sbn (val k d ρ L (st L r + p)) = b ∧ mnL k d ρ L r b l = kp k d ρ L r p) := by
  refine ⟨fun p hp hb => leastK_le.2 _ (List.mem_map_of_mem hp) hb, ?_⟩
  rcases leastK_ex (b := b) (l := l.map fun p => val k d ρ L (st L r + p)) (lo := 4294967295) with h | ⟨x, h1, h2, h3⟩
  · exact .inl h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1; exact .inr ⟨p, hp, h2, h3⟩
theorem mxL_facts {ρ L r b : Nat} {l : List Nat} : (∀ p ∈ l, sbn (val k d ρ L (st L r + p)) = b → kp k d ρ L r p ≤ mxL k d ρ L r b l) ∧ (mxL k d ρ L r b l = 0 ∨ ∃ p ∈ l, sbn (val k d ρ L (st L r + p)) = b ∧ mxL k d ρ L r b l = kp k d ρ L r p) := by
  refine ⟨fun p hp hb => le_mostK.2 _ (List.mem_map_of_mem hp) hb, ?_⟩
  rcases mostK_ex (b := b) (l := l.map fun p => val k d ρ L (st L r + p)) (hi := 0) with h | ⟨x, h1, h2, h3⟩
  · exact .inl h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1; exact .inr ⟨p, hp, h2, h3⟩

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat} {c : SgA}
include h hρ

omit h hρ in
theorem sg_adr {w K : Nat} (hw : w + 1280 + 2 ^ 24 ≤ 2 ^ 32) : dis 32 (AluOp.apply (.add 32) [w + 1280, AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 19], 8188]]) 528 = w + (1280 + (528 + 4 * (K % 2 ^ 32 / 2 ^ 21))) := by
  rw [a_shr, show Nat.min (19 % 2 ^ 32) 32 = 19 from rfl, Nat.shiftRight_eq_div_pow, a_and, show 8188 = (2 ^ 11 - 1) * 2 ^ 2 from rfl, and_mid, a_add, Nat.mod_eq_of_lt (show w + 1280 + _ < 2 ^ 32 by omega)]
  exact (disp (j := 528) (by omega)).trans (by omega)

/-- The counters of the first digits. -/
abbrev gS (k : KLaunch) (d : KDecoded) (c ρ L r : Nat) : Nat → Nat → List Eff := gc c 528 (fun _ => True) fun p => kp k d ρ L r p / 2 ^ 21

theorem Lw.sgV {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L b p n x : Nat} {l : List Nat} {es : List Eff} {X : Nat → Nat → Tree} (hr : r < 8) (hb : b < 2 ^ 32) (hh : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (528 + 4 * t) x)
    (hx : ∀ y, cvS.gives [x] y = true → scB y = sbn (val k d ρ L (TopK.st L r + p)))
    (hX : ∀ y < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ gS k d (blk h hρ r) ρ L r p y) (X (mnL k d ρ L r b (l ++ [p])) (mxL k d ρ L r b (l ++ [p])))) :
    Lw (eb h hρ r) M rd q Q (n + 2) es (TopK.sgV (win k (tb h hρ r q)) b (kp k d ρ L r p) x (mnL k d ρ L r b l) (mxL k d ρ L r b l) X) := by
  have hw := win_r h hρ (q := q) hr
  have hK := kp_lt h hρ (d := d) (r := r) (L := L) (p := p)
  unfold TopK.sgV
  rw [sg_adr (by omega), Nat.mod_eq_of_lt hK]
  refine Lw.atomR h hρ (o := 528 + 4 * (kp k d ρ L r p / 2 ^ 21)) rfl (by omega) (by omega) (hh _ (by omega)) fun y hy => ?_
  refine Lw.pick (AluOp.gives_total _ (by decide) _) fun z hz => ?_
  have := hX y hy
  unfold gS gc at this
  rw [ite_eq_left trivial] at this
  rw [List.getD_cons_zero, hx z hz, show kp k d ρ L r p = ek (val k d ρ L (TopK.st L r + p)) from rfl, (mnS_eq val_lt hb mnL_lt).1, (mxS_eq val_lt hb mxL_lt).1, ← mnL_add, ← mxL_add]
  exact this
theorem Free.sgV {M1 : Mem} {I1 R A : Loc → Prop} {b r' x lo hi K : Nat} {X : Nat → Nat → Tree} (hr : r < 8) (hA : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), A l) (hX : ∀ lo hi, Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (X lo hi)) :
    Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (TopK.sgV (win k (tb h hρ r q)) b K x lo hi X) := by
  have hw := win_r h hρ (q := q) hr
  unfold TopK.sgV
  rw [sg_adr (by omega)]
  exact .inr (.inl ⟨atom_intoR h hρ (o := 528 + 4 * (K % 2 ^ 32 / 2 ^ 21)) rfl (by omega) (by omega) fun l hl => ⟨hA _ (by omega) l hl, by simp⟩, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => hX _ _⟩)⟩)

theorem Free.sg4 {M1 : Mem} {I1 R A : Loc → Prop} {b r' a lo hi : Nat} {X : Nat → Nat → Tree} (hr : r < 8) (hA : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), A l) (hX : ∀ lo hi, Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (X lo hi)) :
    Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (TopK.sg4 (win k (tb h hρ r q)) b a lo hi X) :=
  .inr (.inl ⟨trivial, fun _ _ => Free.sgV h hρ hr hA fun _ _ => Free.sgV h hρ hr hA fun _ _ => Free.sgV h hρ hr hA fun _ _ => Free.sgV h hρ hr hA hX⟩)

/-- One vector. -/
theorem Lw.sg4 {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L i a b n : Nat} {l : List Nat} {es : List Eff} {X : Nat → Nat → Tree} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hb : b < 2 ^ 32) (hh : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (528 + 4 * t) x)
    (hes : ∀ e ∈ es, ∀ l ∈ e.locs, ¬Given k l) (hi : i + 3 < ln L r) (hi4 : i % 4 = 0) (ha : a = sbase k ρ + 2 * (TopK.st L r + i)) 
    (hX : ∀ x0 < 2 ^ 32, ∀ x1 < 2 ^ 32, ∀ x2 < 2 ^ 32, ∀ x3 < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ gS k d (blk h hρ r) ρ L r i x0 ++ gS k d (blk h hρ r) ρ L r (i + 1) x1 ++ gS k d (blk h hρ r) ρ L r (i + 2) x2 ++ gS k d (blk h hρ r) ρ L r (i + 3) x3)
      (X (mnL k d ρ L r b (l ++ [i, i + 1, i + 2, i + 3])) (mxL k d ρ L r b (l ++ [i, i + 1, i + 2, i + 3])))) :
    Lw (eb h hρ r) M rd q Q (n + 9) es (TopK.sg4 (win k (tb h hρ r q)) b a (mnL k d ρ L r b l) (mxL k d ρ L r b l) X) := by
  have hs8 : TopK.st L r % 8 = 0 := by unfold TopK.st; omega
  have v (e : Nat) (he : e < 4) := val_sco h hρ (d := d) (r := r) (i := i + e) hr hL2.1 (by omega)
  have w (e : Nat) (he : e < 4) : ek (sco k d ρ (TopK.st L r + i + e)) = kp k d ρ L r (i + e) := by unfold kp; rw [(v e he).1, Nat.add_assoc]
  have s0 := sco_lt k d ρ (TopK.st L r + i); have s1 := sco_lt k d ρ (TopK.st L r + i + 1); have s2 := sco_lt k d ρ (TopK.st L r + i + 2); have s3 := sco_lt k d ρ (TopK.st L r + i + 3)
  have hw3 := (v 3 (by omega)).2
  have u0 : (sco k d ρ (TopK.st L r + i) + 65536 * sco k d ρ (TopK.st L r + i + 1)) % 65536 = sco k d ρ (TopK.st L r + i) := by omega
  have u1 : (sco k d ρ (TopK.st L r + i) + 65536 * sco k d ρ (TopK.st L r + i + 1)) / 65536 % 65536 = sco k d ρ (TopK.st L r + i + 1) := by omega
  have u2 : (sco k d ρ (TopK.st L r + i + 2) + 65536 * sco k d ρ (TopK.st L r + i + 3)) % 65536 = sco k d ρ (TopK.st L r + i + 2) := by omega
  have u3 : (sco k d ρ (TopK.st L r + i + 2) + 65536 * sco k d ρ (TopK.st L r + i + 3)) / 65536 % 65536 = sco k d ρ (TopK.st L r + i + 3) := by omega
  have v0 := (v 0 (by omega)).1; have v1 := (v 1 (by omega)).1; have v2 := (v 2 (by omega)).1; have v3 := (v 3 (by omega)).1
  unfold TopK.sg4
  refine Lw.sco4 h hρ (c := blk h hρ r) (i := TopK.st L r + i) (n := n + 8) hM (fun l hl => ⟨hrd l hl, fun e he hc => hes e he l hc hl⟩) (by omega) (by omega) ha ?_
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  unfold sgL1 sgH1
  rw [sh_ek, hi_ek, sh_ek, hi_ek, u0, u1, u2, u3, w 1 (by omega), w 2 (by omega), w 3 (by omega), show ek (sco k d ρ (TopK.st L r + i)) = kp k d ρ L r i from w 0 (by omega)]
  refine Lw.sgV h hρ (n := n + 6) hr hb hh (fun y hy => by rw [scB_lo hy, u0]; exact congrArg sbn v0.symm) fun x0 h0 => ?_
  refine Lw.sgV h hρ (n := n + 4) hr hb hh (fun y hy => by rw [scB_hi hy, u1, v1]; rfl) fun x1 h1 => ?_
  refine Lw.sgV h hρ (n := n + 2) hr hb hh (fun y hy => by rw [scB_lo hy, u2, v2]; rfl) fun x2 h2 => ?_
  refine Lw.sgV h hρ (n := n) hr hb hh (fun y hy => by rw [scB_hi hy, u3, v3]; rfl) fun x3 h3 => ?_
  have := hX x0 h0 x1 h1 x2 h2 x3 h3
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- The numbers of a thread's `N` vectors, as the text has them. -/
theorem sgP_nums {L N : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hn : c.n = ln L r) (hs : c.s = TopK.st L r) (hN : ∀ e, 4 * q + 4096 * e < m4 (ln L r) ↔ e < N) (h0 : 0 < N) :
    AluOp.apply (.shr 32 false) [r45e (tb h hρ r q) c.n, 12] = N - 1 ∧ AluOp.apply (.and 32) [AluOp.apply (.add 32) [N - 1, 1], 2097150] = 2 * (N / 2) ∧ AluOp.apply (.and 32) [r45e (tb h hρ r q) c.n, 4096] = (N - 1) % 2 * 4096 ∧
    ∀ e < N, dis 64 (adG (bsA (tb h hρ r q) c.s) (4 * q + 4096 * e)) 0 = sbase k ρ + 2 * (TopK.st L r + (4 * q + 4096 * e)) ∧ ∀ i, i + 1 = e → dis 64 (adG (bsA (tb h hρ r q) c.s) (4 * q + 4096 * i)) 8192 = sbase k ρ + 2 * (TopK.st L r + (4 * q + 4096 * e)) := by
  have hln := ln_le (r := r) hL2.2
  have hse := scores_end h hρ
  have hst := st_le hr hL2.1
  have hle := (len_le h hρ).1
  have hsl := ln_end (r := r) hr hL2.1
  have m4le : m4 (ln L r) ≤ ln L r := by omega
  have hsb' : bsA (tb h hρ r q) c.s = sbase k ρ + 2 * TopK.st L r := by rw [hs]; exact bsA_val h hρ hr hL hL2
  obtain ⟨-, e2, e4, -⟩ := gl_nums h hρ (r := r) (q := q) (n := c.n) (bs := bsA (tb h hρ r q) c.s) hr hq hL hL2 hn hsb'
  have p0 := (hN 0).2 h0
  have p1 := (hN (N - 1)).2 (by omega); have p2 := hN N
  rw [(e2 (by omega)).1, a_shr, show Nat.min (12 % 2 ^ 32) 32 = 12 from rfl, Nat.shiftRight_eq_div_pow]
  refine ⟨by omega, ?_, ?_, fun e he => ?_⟩
  · rw [a_add, a_and, show 2097150 = (2 ^ 20 - 1) * 2 ^ 1 from rfl, and_mid]; omega
  · rw [a_and, show 4096 = (2 ^ 1 - 1) * 2 ^ 12 from rfl, and_mid]; omega
  · have p3 := (hN e).2 he
    refine ⟨by rw [e4 _ (by omega), dis0 (by omega)], fun i hi => ?_⟩
    rw [e4 _ (by omega)]; exact (disp (j := 8192) (by omega)).trans (by omega)

/-- One vector of a thread's, the `j`-th. -/
theorem Lw.sgW {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L b j a n : Nat} {es : List Eff} {X : Nat → Nat → Tree} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb : b < 2 ^ 32)
    (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hh : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (528 + 4 * t) x) (hoff : Off k (gS k d (blk h hρ r) ρ L r)) (p1 : 4 * q + 4096 * j < m4 (ln L r)) (ha : a = sbase k ρ + 2 * (TopK.st L r + (4 * q + 4096 * j)))
    (hes : Vs (gS k d (blk h hρ r) ρ L r) (gvv (ln L r) q j) es)
    (hX : ∀ es, Vs (gS k d (blk h hρ r) ρ L r) (gvv (ln L r) q (j + 1)) es → Lw (eb h hρ r) M rd q Q n es (X (mnL k d ρ L r b (gvv (ln L r) q (j + 1))) (mxL k d ρ L r b (gvv (ln L r) q (j + 1))))) :
    Lw (eb h hρ r) M rd q Q (n + 9) es (TopK.sg4 (win k (tb h hρ r q)) b a (mnL k d ρ L r b (gvv (ln L r) q j)) (mxL k d ρ L r b (gvv (ln L r) q j)) X) := by
  have hln := ln_le (r := r) hL2.2
  have m4le : m4 (ln L r) ≤ ln L r := by omega
  have fr {i' : Nat} (h' : 4 * q + 4096 * j ≤ i') : i' ∉ gvv (ln L r) q j := fun hc => by obtain ⟨e, he, _, r', hr', rfl⟩ := gvv_mem.1 hc; omega
  refine Lw.sg4 h hρ (n := n) hr hL hL2 hM hrd hb hh (Vs.off h hρ hoff hes) (by omega) (by omega) ha fun x0 h0 x1 h1 x2 h2 x3 h3 => ?_
  have t0 := hes.step (fr le_rfl) h0
  have t1 := t0.step (i := 4 * q + 4096 * j + 1) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fr (by omega), by omega⟩) h1
  have t2 := t1.step (i := 4 * q + 4096 * j + 2) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨fr (by omega), by omega⟩, by omega⟩) h2
  have t3 := t2.step (i := 4 * q + 4096 * j + 3) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨⟨fr (by omega), by omega⟩, by omega⟩, by omega⟩) h3
  simp only [List.append_assoc, List.cons_append, List.nil_append] at t3
  rw [← gvv_step p1] at t3 ⊢
  exact hX _ (by simpa only [List.append_assoc] using t3)

/-- **A thread's vectors**, two a round from the `2 i`-th on; the rest follows. -/
theorem Lw.sgP {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {F L N n0 : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hn : c.n = ln L r) (hs : c.s = TopK.st L r) (hb : c.b0 < 2 ^ 32)
    (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hh : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (528 + 4 * t) x) (hoff : Off k (gS k d (blk h hρ r) ρ L r)) (hN : ∀ e, 4 * q + 4096 * e < m4 (ln L r) ↔ e < N) (hN16 : N ≤ 16)
    (hZ : ∀ es, Vs (gS k d (blk h hρ r) ρ L r) (gvv (ln L r) q N) es → Lw (eb h hρ r) M rd q Q n0 es (sgM (tb h hρ r q) F c (mnL k d ρ L r c.b0 (gvv (ln L r) q N)) (mxL k d ρ L r c.b0 (gvv (ln L r) q N)))) :
    ∀ w i m, i + (w + 1) = N / 2 → w + 1 ≤ m → ∀ es, Vs (gS k d (blk h hρ r) ρ L r) (gvv (ln L r) q (2 * i)) es →
      Lw (eb h hρ r) M rd q Q (n0 + 9 * (N % 2) + 19 * (w + 1)) es (TopK.sgP (tb h hρ r q) F m c (mnL k d ρ L r c.b0 (gvv (ln L r) q (2 * i))) (mxL k d ρ L r c.b0 (gvv (ln L r) q (2 * i))) (4 * q + 4096 * (2 * i)) (2 * i)) := by
  intro w
  induction w with
  | zero => ?_
  | succ w ih => ?_
  all_goals
    intro i m hj hm es hes
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n1, n2, n3, n4⟩ := sgP_nums h hρ hr hq hL hL2 hn hs hN (by omega)
    have e2 : AluOp.apply (.add 32) [4 * q + 4096 * (2 * i), 8192] = 4 * q + 4096 * (2 * (i + 1)) := by rw [a_add]; omega
    have e3 : AluOp.apply (.add 32) [2 * i, 2] = 2 * (i + 1) := by rw [a_add]; omega
    rw [sgP_eq, e2, e3, n1, n2, a_ne]
  · refine Lw.tau (Lw.sgW h hρ (n := n0 + 9 * (N % 2) + 9) hr hq hL hL2 hb hM hrd hh hoff ((hN _).2 (by omega)) (n4 _ (by omega)).1 hes fun es hes => Lw.sgW h hρ (n := n0 + 9 * (N % 2)) hr hq hL hL2 hb hM hrd hh hoff ((hN _).2 (by omega)) ((n4 (2 * i + 1) (by omega)).2 _ rfl) hes fun es hes => ?_)
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at hes ⊢
    rw [br_zero (by rw [ind_eq]; omega), n3, a_ne]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := not_not.1 (ind_eq.1 hc)
      obtain rfl | h2 : N = 2 * (i + 1) + 1 ∨ N % 2 = 0 := by omega
      · rw [sgR_eq]; exact (Lw.sgW h hρ (n := n0) hr hq hL hL2 hb hM hrd hh hoff ((hN _).2 (by omega)) (n4 _ (by omega)).1 hes hZ).mono (by omega)
      · omega
    · have hc := ind_ne.1 hc
      obtain rfl : N = 2 * (i + 1) := by omega
      exact (hZ _ hes).mono (by omega)
  · rw [show n0 + 9 * (N % 2) + 19 * (w + 1 + 1) = n0 + 9 * (N % 2) + 19 * (w + 1) + 9 + 9 + 1 by ring]
    refine Lw.tau (Lw.sgW h hρ (n := n0 + 9 * (N % 2) + 19 * (w + 1) + 9) hr hq hL hL2 hb hM hrd hh hoff ((hN _).2 (by omega)) (n4 _ (by omega)).1 hes fun es hes => Lw.sgW h hρ (n := n0 + 9 * (N % 2) + 19 * (w + 1)) hr hq hL hL2 hb hM hrd hh hoff ((hN _).2 (by omega)) ((n4 (2 * i + 1) (by omega)).2 _ rfl) hes fun es hes => ?_)
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at hes ⊢
    rw [br_pos (by rw [ind_ne]; omega)]
    exact ih (i + 1) m (by omega) (by omega) _ hes

theorem Free.sgP {M1 : Mem} {I1 R A : Loc → Prop} {F L N r' : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hn : c.n = ln L r) (hs : c.s = TopK.st L r) (hN : ∀ e, 4 * q + 4096 * e < m4 (ln L r) ↔ e < N) (hN16 : N ≤ 16)
    (hA : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), A l) (hZ : ∀ lo hi, Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (sgM (tb h hρ r q) F c lo hi)) :
    ∀ w i m, i + (w + 1) = N / 2 → w + 1 ≤ m → ∀ lo hi, Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (TopK.sgP (tb h hρ r q) F m c lo hi (4 * q + 4096 * (2 * i)) (2 * i)) := by
  intro w
  induction w with
  | zero => ?_
  | succ w ih => ?_
  all_goals
    intro i m hj hm lo hi
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n1, n2, -, -⟩ := sgP_nums h hρ hr hq hL hL2 hn hs hN (by omega)
    have e2 : AluOp.apply (.add 32) [4 * q + 4096 * (2 * i), 8192] = 4 * q + 4096 * (2 * (i + 1)) := by rw [a_add]; have := (hN (2 * i)).2 (by omega); omega
    have e3 : AluOp.apply (.add 32) [2 * i, 2] = 2 * (i + 1) := by rw [a_add]; omega
    rw [sgP_eq, e2, e3, n1, n2, a_ne]
    refine Free.sg4 h hρ hr hA fun lo hi => Free.sg4 h hρ hr hA fun lo hi => ?_
  · rw [br_zero (by rw [ind_eq]; omega)]
    refine Free.br' (fun _ => ?_) fun _ => hZ _ _
    rw [sgR_eq]; exact Free.sg4 h hρ hr hA hZ
  · rw [br_pos (by rw [ind_ne]; omega)]; exact ih (i + 1) m (by omega) (by omega) _ _

/-- The last visit, where there is one. -/
theorem sgM_val {F L lo hi : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hn : c.n = ln L r) (hsb : c.bs = bsA (tb h hρ r q) c.s) (hs : c.s = TopK.st L r) :
    sgM (tb h hρ r q) F c lo hi = if m4 (ln L r) + q < ln L r then .act (.ld (.sp .global) 2 1 (sbase k ρ + 2 * (TopK.st L r + (m4 (ln L r) + q)))) fun u => sgL1 (win k (tb h hρ r q)) c.b0 (u.getD 0 0) lo hi (sgZ (tb h hρ r q) F c) else sgZ (tb h hρ r q) F c lo hi := by
  have hln := ln_le (r := r) hL2.2
  have hst := st_le hr hL2.1
  have hle := (len_le h hρ).1
  have hse := scores_end h hρ
  have hsl := ln_end (r := r) hr hL2.1
  have m4le : m4 (ln L r) ≤ ln L r := by omega
  obtain ⟨e1, -, e4, e5⟩ := gl_nums h hρ (r := r) (q := q) (n := c.n) (bs := c.bs) hr hq hL hL2 hn (by rw [hsb, hs]; exact bsA_val h hρ hr hL hL2)
  obtain ⟨X, Y, Z, eX⟩ := sgM_eq (t := tb h hρ r q) (a := c) F lo hi hsb
  have e2 : AluOp.apply (.add 32) [m4e c.n, v2 k (tb h hρ r q)] = m4 (ln L r) + q := by rw [show v2 k (tb h hρ r q) = q from th_val h hq, e1, a_add]; omega
  rw [hn] at e2 e5 eX
  rw [eX, e2, a_geu]
  by_cases hc : m4 (ln L r) + q < ln L r
  · obtain ⟨n1, n2, n3⟩ := e5 hc
    rw [ite_eq_left hc, br_zero (by rw [ind_eq]; omega), n1, br_pos (by rw [a_ltu, ind_ne]; decide), n2, br_pos (by decide +kernel), n3, br_pos (by decide +kernel), e4 _ (by omega), dis0 (by omega)]
  · rw [ite_eq_right hc, br_pos (by rw [ind_ne]; omega)]

set_option maxRecDepth 100000 in
/-- **SINGLE1's first phase**: from the cleared table to the bar before its reductions. -/
theorem cntS {F L B n b : Nat} {cf : Nat → SgA} {b0 : Nat} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 16 ≤ F) (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb : b0 < 2 ^ 32)
    (hc : ∀ q < 1024, (cf q).n = ln L r ∧ (cf q).s = st L r ∧ (cf q).bs = bsA (tb h hρ r q) (st L r) ∧ (cf q).b0 = b0) (hM : ∀ l, Given k l → M l = mem0 k d l) (hpl : ∀ l, O l → (M l).plain) (hOt : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), O l ∧ rd l) (hrd : ∀ l, Given k l → rd l) (h0 : ∀ t < 2048, Holds4 M (blk h hρ r) (528 + 4 * t) 0)
    (hT : ∀ q < 1024, Ts q = sgB (t := tb h hρ r q) F (cf q).s (cf q).n (cf q).b0 (cf q).bz (cf q).pb (cf q).i (cf q).p (cf q).rm (cf q).g (cf q).ab (cf q).nl)
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → (∀ l, (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → M' l = M l) → (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (num (ln L r) fun p => kp k d ρ L r p / 2 ^ 21 = t)) →
      (∀ q < 1024, Ts q = (sgZ (tb h hρ r q) F (cf q) (mnL k d ρ L r b0 (gvs (ln L r) q)) (mxL k d ρ L r b0 (gvs (ln L r) q))).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 164) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 164) Fin (n + 1) b M Ts := by
  have hln := ln_le (r := r) hL2.2
  have hst := st_le hr hL2.1
  have hle := (len_le h hρ).1
  have hse := scores_end h hρ
  have hsl := ln_end (r := r) hr hL2.1
  let Te (q : Nat) : Tree := sgZ (tb h hρ r q) F (cf q) (mnL k d ρ L r b0 (gvs (ln L r) q)) (mxL k d ρ L r b0 (gvs (ln L r) q))
  have hTe {q lo hi : Nat} : ∃ K, sgZ (tb h hρ r q) F (cf q) lo hi = .act (.bar 5310) K := sgZ_bar _ _ _
  have hf {p : Nat} : kp k d ρ L r p / 2 ^ 21 < 2048 := by have := kp_lt h hρ (d := d) (r := r) (L := L) (p := p); omega
  have hoff : Off k (gS k d (blk h hρ r) ρ L r) := gc_off h hρ (K := 2048) fun p => hf
  have hNe (q : Nat) : ∃ N ≤ 16, ∀ e, 4 * q + 4096 * e < m4 (ln L r) ↔ e < N := ⟨(m4 (ln L r) - 4 * q + 4095) / 4096, by omega, fun e => by omega⟩
  -- the tree's beginning
  have hbeg {q : Nat} (hq : q < 1024) : Ts q = if 4 * q + 4096 * 0 < m4 (ln L r) then br (AluOp.apply (.setp .eq 32 false) [AluOp.apply (.shr 32 false) [r45e (tb h hρ r q) (cf q).n, 12], 0]) (TopK.sgP (tb h hρ r q) F F (cf q) 4294967295 0 (4 * q + 4096 * (2 * 0)) (2 * 0)) (sgR (tb h hρ r q) F (cf q) 4294967295 0 (4 * q + 4096 * 0)) else sgM (tb h hρ r q) F (cf q) 4294967295 0 := by
    obtain ⟨c1, c2, c3, _⟩ := hc q hq
    have e1 : m4e (cf q).n = m4 (ln L r) := by rw [c1]; exact (gl_nums h hρ (r := r) (q := q) (n := ln L r) (bs := bsA (tb h hρ r q) (st L r)) hr hq hL hL2 rfl (bsA_val h hρ hr hL hL2)).1
    have e54 : v54 k (tb h hρ r q) = 4 * q := by rw [v54, show v2 k (tb h hρ r q) = q from th_val h hq, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
    rw [hT q hq, sgB_eq, e54, e1, a_geu, Nat.mul_zero, Nat.add_zero]
    by_cases h4 : 4 * q < m4 (ln L r)
    · rw [ite_eq_left h4, br_zero (by rw [ind_eq]; omega)]
    · rw [ite_eq_right h4, br_pos (by rw [ind_ne]; omega)]
  refine Cta.count h hρ (B := B + 163) (N := n) (o := 528) (K := 2048) (n := ln L r) (V := gvs (ln L r)) (gvs_cover hln) (by omega) (cnd := fun _ => True) (f := fun p => kp k d ρ L r p / 2 ^ 21) (fun p _ _ => hf) (by omega)
    hpl (fun _ _ h => by cases h) hOt h0 (fun q T => T = Te q) (fun q T e => by obtain ⟨K, e'⟩ := hTe (q := q); rw [e]; exact (congrArg Tree.halts e').mpr rfl) (.inl ⟨rfl, rfl⟩) (fun q hq => ?_) (fun q hq rd' hrd' => ?_) fun M' Ts' hpl' hs hh hP => ?_
  · obtain ⟨c1, c2, c3, _⟩ := hc q hq
    obtain ⟨N, hN16, hN⟩ := hNe q
    have hA : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), ∃ t < 2048, l ∈ wd (blk h hρ r) (528 + 4 * t) := fun t ht l hl => ⟨t, ht, hl⟩
    have hz {lo hi : Nat} : Free (eb h hρ r q) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ t < 2048, l ∈ wd (blk h hρ r) (528 + 4 * t)) [] (0 + 1024 * 0) 0 (sgZ (tb h hρ r q) F (cf q) lo hi) := by
      obtain ⟨K, e⟩ := hTe (q := q) (lo := lo) (hi := hi); rw [e]; exact Free.bar
    have hm (lo hi : Nat) : Free (eb h hρ r q) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ t < 2048, l ∈ wd (blk h hρ r) (528 + 4 * t)) [] (0 + 1024 * 0) 0 (sgM (tb h hρ r q) F (cf q) lo hi) := by
      rw [sgM_val h hρ hr hq hL hL2 c1 (c3.trans (by rw [c2])) c2]
      split
      · exact .inr (.inl ⟨trivial, fun _ _ => Free.sgV h hρ hr hA fun _ _ => hz⟩)
      · exact hz
    rw [hbeg hq]
    split
    · have h0 : 0 < N := (hN 0).1 ‹_›
      rw [(sgP_nums h hρ hr hq hL hL2 c1 c2 hN h0).1, a_eq]
      refine Free.br' (fun hc => ?_) fun _ => by rw [sgR_eq]; exact Free.sg4 h hρ hr hA hm
      have hc := ind_eq.1 hc
      exact Free.sgP h hρ hr hq hL hL2 c1 c2 hN hN16 hA hm (N / 2 - 1) 0 F (by omega) (by omega) _ _
    · exact hm _ _
  · obtain ⟨c1, c2, c3, c4⟩ := hc q hq
    obtain ⟨N, hN16, hN⟩ := hNe q
    have hrg : ∀ l, Given k l → rd' q l := fun l hl => hrd' l (hrd l hl) (fun h => by cases h) fun t _ hl' => by
      obtain ⟨_, _, rfl⟩ := wd_mem.1 hl'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
    have hh' : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (528 + 4 * t) x := fun t ht => ⟨0, by decide, h0 t ht⟩
    have hz {es : List Eff} (hes : Vs (gS k d (blk h hρ r) ρ L r) (gvs (ln L r) q) es) : Lw (eb h hρ r) M rd' q (fun es T => Vs (gS k d (blk h hρ r) ρ L r) (gvs (ln L r) q) es ∧ T = Te q) 0 es (Te q) :=
      .stop ⟨hes, rfl⟩ (by obtain ⟨K, e⟩ := hTe (q := q) (lo := mnL k d ρ L r b0 (gvs (ln L r) q)) (hi := mxL k d ρ L r b0 (gvs (ln L r) q)); exact (congrArg Tree.rests e).mpr rfl)
    have hend : gvv (ln L r) q N = gvv (ln L r) q 16 := by
      obtain ⟨m', hm'⟩ : ∃ m', 16 = N + m' := ⟨16 - N, by omega⟩
      rw [hm']; exact (gvv_end (fun h' => by have := (hN N).1 h'; omega) m').symm
    have hm : ∀ es, Vs (gS k d (blk h hρ r) ρ L r) (gvv (ln L r) q N) es → Lw (eb h hρ r) M rd' q (fun es T => Vs (gS k d (blk h hρ r) ρ L r) (gvs (ln L r) q) es ∧ T = Te q) 3 es (sgM (tb h hρ r q) F (cf q) (mnL k d ρ L r (cf q).b0 (gvv (ln L r) q N)) (mxL k d ρ L r (cf q).b0 (gvv (ln L r) q N))) := by
      intro es hes
      rw [hend] at hes ⊢
      rw [sgM_val h hρ hr hq hL hL2 c1 (c3.trans (by rw [c2])) c2, c4]
      split
      · rename_i hi
        obtain ⟨v1, v2⟩ := val_sco h hρ (d := d) hr hL2.1 hi
        have hg : gvs (ln L r) q = gvv (ln L r) q 16 ++ [m4 (ln L r) + q] := by unfold gvs; rw [ite_eq_left hi]
        refine Lw.sco1 h hρ (n := 2) (c := blk h hρ r) (i := st L r + (m4 (ln L r) + q)) hM (fun l hl => ⟨hrg l hl, fun e he hc => Vs.off h hρ hoff hes e he l hc hl⟩) (by omega) rfl ?_
        have hsc := sco_lt k d ρ (st L r + (m4 (ln L r) + q))
        beta_reduce
        rw [List.getD_cons_zero]
        unfold sgL1
        rw [sh_ek, Nat.mod_eq_of_lt hsc, ← v1]
        refine Lw.sgV h hρ (n := 0) hr hb hh' (fun y hy => by rw [scB_lo hy, v1, Nat.mod_eq_of_lt hsc]) fun x hx => ?_
        rw [← hg]
        exact hz (by rw [hg]; exact hes.step (fun hc => by obtain ⟨e, _, h1, r', _, h2⟩ := gvv_mem.1 hc; omega) hx)
      · rename_i hi
        have hg : gvs (ln L r) q = gvv (ln L r) q 16 := by unfold gvs; rw [ite_eq_right hi, List.append_nil]
        rw [← hg]; rw [← hg] at hes
        exact (hz hes).mono (by omega)
    rw [hbeg hq]
    have hv0 : gvv (ln L r) q 0 = [] := rfl
    split
    · rename_i h4
      have hN1 := (hN 0).1 h4
      obtain ⟨n1, -, -, n4⟩ := sgP_nums h hρ hr hq hL hL2 c1 c2 hN hN1
      rw [n1, a_eq]
      refine Lw.br' (fun hc => ?_) fun hc => ?_
      · have hc := ind_eq.1 hc
        exact (Lw.sgP h hρ (F := F) hr hq hL hL2 c1 c2 (c4 ▸ hb) hM hrg hh' hoff hN hN16 hm (N / 2 - 1) 0 F (by omega) (by omega) [] Vs.nil).mono (by omega)
      · have hc := ind_ne.1 hc
        obtain rfl : N = 1 := by omega
        rw [sgR_eq]; exact (Lw.sgW h hρ (n := 3) (j := 0) hr hq hL hL2 (c4 ▸ hb) hM hrg hh' hoff h4 (n4 0 (by omega)).1 Vs.nil hm).mono (by omega)
    · rename_i h4
      obtain rfl : N = 0 := by have := hN 0; omega
      exact (hm [] Vs.nil).mono (by omega)
  · exact .inr ⟨⟨5310, fun q hq => by rw [hP q hq]; exact hTe⟩, fun Ts'' hT'' => next M' Ts'' hpl' hs (fun t ht => by simpa only [true_and] using hh t ht) fun q hq => by rw [hT'' q hq, hP q hq]⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.cntS
#print axioms Lachesis.TopK.mxL_facts
