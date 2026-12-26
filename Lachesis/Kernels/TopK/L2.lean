import Kernels.TopK.L1

/-! # SINGLE1's two reductions, to the cluster's arrive -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- What SINGLE1's trees carry: the part's start and length, the bin, the base of its keys, whether it was probed, the round, the pivot, how many are wanted, the part's first segment, how many the probe wants, whether the bin's keys are to be listed, the base of the scores. -/
structure SgA where
  (s n b0 bz pb i p rm g ab nl bs : Nat)
def SgA.on {α : Type} (a : SgA) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α := f a.s a.n a.b0 a.bz a.pb a.i a.p a.rm a.g a.ab a.nl a.bs

section
variable {t : Thread k}
/-- What follows the first reduction, `X` after its bar. -/
def rd1 (w q x y : Nat) (X : Tree) : Tree := br ((AluOp.setp Cmp.ne 32 false).apply [(AluOp.and 32).apply [q, 31], 0]) (.act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [w + 1280, (AluOp.shl 32).apply [(AluOp.shr 32 false).apply [q, 5], 2]]) 148096) [x]) fun _ =>
  .act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [w + 1280, (AluOp.shl 32).apply [(AluOp.shr 32 false).apply [q, 5], 2]]) 148224) [y]) fun _ => X) X
/-- What follows the second. -/
def rd2 (t : Thread k) (l x y : Nat) (X : Tree) : Tree := br ((AluOp.setp Cmp.gt 32 false).apply [l, 7]) (told (v10165 k t) l fun a => .act (.st .cluster 4 (dis 32 ((AluOp.add 32).apply [a, (AluOp.shl 32).apply [v0 k t, 2]]) 0) [x]) fun _ =>
  told (v10186 k t) l fun a => .act (.st .cluster 4 (dis 32 ((AluOp.add 32).apply [a, (AluOp.shl 32).apply [v0 k t, 2]]) 0) [y]) fun _ => X) X
set_option maxRecDepth 100000 in
theorem T12048_next {F mn mx : Nat} {a : SgA} : (T12048 (t := t) F a.s a.n a.b0 a.bz a.pb a.i a.p a.rm mn mx a.g a.ab a.nl a.bs).next [] = mm5 5311 (t.2.val % 32) mn mx fun x y => rd1 (win k t) (v2 k t) x y (a.on (T12078 (t := t) F)) := by
  unfold SgA.on T12048 Tree.next mm5 mmF rd1
  rfl
set_option maxRecDepth 100000 in
theorem T12078_next {F : Nat} {a : SgA} : (a.on (T12078 (t := t) F)).next [] = br ((AluOp.setp Cmp.ne 32 false).apply [v48 k t, 0])
    (.act (.ld (.sp .shared) 4 1 (dis 32 ((AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [v47 k t, 2]]) 148224)) fun x => .act (.ld (.sp .shared) 4 1 (dis 32 ((AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [v47 k t, 2]]) 148096)) fun x1 =>
      mm5 5340 (t.2.val % 32) (x1.getD 0 0) (x.getD 0 0) fun x y => rd2 t (v47 k t) x y (a.on (T12156 (t := t) F))) (a.on (T12156 (t := t) F)) := by
  unfold SgA.on T12078 Tree.next mm5 mmF rd2
  rfl
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r : Nat}
include h hρ

/-- What the two reductions leave of block `r`: in every block, the least and the greatest of its threads' numbers. -/
structure Lst (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (mn mx : Nat → Nat) (M : Mem) : Prop where
  low : ∃ m, (∀ q < 1024, m ≤ mn q) ∧ (∃ q < 1024, m = mn q) ∧ ∀ R < 8, Holds4 M (blk h hρ R) (148352 + 4 * r) m
  high : ∃ m, (∀ q < 1024, mx q ≤ m) ∧ (∃ q < 1024, m = mx q) ∧ ∀ R < 8, Holds4 M (blk h hρ R) (148384 + 4 * r) m

set_option maxRecDepth 100000 in
/-- **SINGLE1's reductions**, from their first bar to the cluster's. -/
theorem Cta.least {F B N b : Nat} {a : Nat → SgA} {mn mx : Nat → Nat} (hr : r < 8) (h1 : ∀ q < 1024, mn q < 2 ^ 32) (h2 : ∀ q < 1024, mx q < 2 ^ 32)
    {rdU O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hOw : ∀ o, 32 ≤ o → o < 148352 → O (sr (blk h hρ r) o) ∧ rdU (sr (blk h hρ r) o)) (hOk : ∀ R < 8, ∀ o, (o = 148352 + 4 * r ∨ o = 148384 + 4 * r) → ∀ l ∈ wd (blk h hρ R) o, O l)
    (hT : ∀ q < 1024, Ts q = (T12048 (t := tb h hρ r q) F (a q).s (a q).n (a q).b0 (a q).bz (a q).pb (a q).i (a q).p (a q).rm (mn q) (mx q) (a q).g (a q).ab (a q).nl (a q).bs).next [])
    (fin : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ o, 148096 ≤ o → l ≠ sr (blk h hρ r) o) → (∀ R < 8, ∀ o, (o = 148352 + 4 * r ∨ o = 148384 + 4 * r) → l ∉ wd (blk h hρ R) o) → M' l = M l) → Lst k d h hρ r mn mx M' →
      (∀ q < 1024, Ts' q = (a q).on (T12156 (t := tb h hρ r q) F)) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 20) Fin (N + 2) b M Ts := by
  have hw {q : Nat} : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  have hv0 {q : Nat} : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have hln {q : Nat} (hq : q < 1024) : (tb h hρ r q).2.val % 32 = q % 32 := by rw [show (tb h hρ r q).2.val = q from th_val h hq]
  have e31 {q : Nat} (hq : q < 1024) : (AluOp.and 32).apply [q, 31] = q % 32 := by rw [a_and, show 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e5 {q : Nat} (hq : q < 1024) : (AluOp.shr 32 false).apply [q, 5] = q / 32 := by rw [a_shr, show Nat.min (5 % 2 ^ 32) 32 = 5 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have hv2 {q : Nat} (hq : q < 1024) : v2 k (tb h hρ r q) = q := th_val h hq
  have e47 {q : Nat} (hq : q < 1024) : v47 k (tb h hρ r q) = q % 32 := by rw [v47, hv2 hq]; exact e31 hq
  have e48 {q : Nat} (hq : q < 1024) : v48 k (tb h hρ r q) = q / 32 := by rw [v48, hv2 hq]; exact e5 hq
  have ad {q y off : Nat} {z : Int} (hz : z = (off : Nat)) (hy : y < 32) (ho : off < 150000) : dis 32 ((AluOp.add 32).apply [win k (tb h hρ r q) + 1280, (AluOp.shl 32).apply [y, 2]]) z = win k (tb h hρ r q) + (1280 + (off + 4 * y)) := by
    subst hz
    have := hw (q := q)
    rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add, Nat.mod_eq_of_lt (by omega)]; exact (disp (by omega)).trans (by omega)
  -- the first: a warp's lanes
  let wn (w : Nat) (y : Nat → Nat) (q : Nat) : Nat := y (32 * w + q)
  let lo (w : Nat) : Nat := al5 min (wn w mn) 0
  let hi (w : Nat) : Nat := al5 max (wn w mx) 0
  have hal {f : Nat → Nat → Nat} {w q : Nat} {y : Nat → Nat} (hle : ∀ a b, f a b = a ∨ f a b = b) (hq : q < 32) (h' : ∀ q1 < 32, ∀ q2 < 32, al5 f y q1 = al5 f y q2) : al5 f y q = al5 f y 0 := h' q hq 0 (by omega)
  have hmin {y : Nat → Nat} : ∀ q1 < 32, ∀ q2 < 32, al5 min y q1 = al5 min y q2 := by
    have (q1 : Nat) (h1 : q1 < 32) (q2 : Nat) (h2 : q2 < 32) : al5 min y q1 ≤ al5 min y q2 := by
      obtain ⟨q', hq', e⟩ := al5_ex (f := min) (x := y) min_or h2
      rw [e]; exact al5_all (R := fun a b => a ≤ b) (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans) (fun a b => by omega) h1 hq'
    exact fun q1 h1 q2 h2 => Nat.le_antisymm (this q1 h1 q2 h2) (this q2 h2 q1 h1)
  have hmax {y : Nat → Nat} : ∀ q1 < 32, ∀ q2 < 32, al5 max y q1 = al5 max y q2 := by
    have (q1 : Nat) (h1 : q1 < 32) (q2 : Nat) (h2 : q2 < 32) : al5 max y q2 ≤ al5 max y q1 := by
      obtain ⟨q', hq', e⟩ := al5_ex (f := max) (x := y) max_or h2
      rw [e]; exact al5_all (R := fun a b => b ≤ a) (fun _ => Nat.le_refl _) (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) (fun a b => by omega) h1 hq'
    exact fun q1 h1 q2 h2 => Nat.le_antisymm (this q2 h2 q1 h1) (this q1 h1 q2 h2)
  have loP (y : Nat → Nat) : (∀ q < 32, al5 min y 0 ≤ y q) ∧ ∃ q < 32, al5 min y 0 = y q := ⟨fun q hq => al5_all (R := fun a b => a ≤ b) (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans) (fun a b => by omega) (by omega) hq, al5_ex min_or (by omega)⟩
  have hiP (y : Nat → Nat) : (∀ q < 32, y q ≤ al5 max y 0) ∧ ∃ q < 32, al5 max y 0 = y q := ⟨fun q hq => al5_all (R := fun a b => b ≤ a) (fun _ => Nat.le_refl _) (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) (fun a b => by omega) (by omega) hq, al5_ex max_or (by omega)⟩
  have hlo {w : Nat} (hw : w < 32) : lo w < 2 ^ 32 := by obtain ⟨q, hq, e⟩ := (loP (wn w mn)).2; simp only [lo]; rw [e]; exact h1 _ (by omega)
  have hhi {w : Nat} (hw : w < 32) : hi w < 2 ^ 32 := by obtain ⟨q, hq, e⟩ := (hiP (wn w mx)).2; simp only [hi]; rw [e]; exact h2 _ (by omega)
  let Z1 (q : Nat) : Tree := (a q).on (T12078 (t := tb h hρ r q) F)
  let Z2 (q : Nat) : Tree := (a q).on (T12156 (t := tb h hρ r q) F)
  have hZ1 (q : Nat) : ∃ K, Z1 q = .act (.bar 5334) K := ⟨_, rfl⟩
  have hZ2 (q : Nat) : ∃ K K', Z2 q = .act (.arr 5408) K ∧ K [] = .act (.await (5408 + 1)) K' := ⟨_, _, rfl, rfl⟩
  let l1 (q : Nat) : List Eff := if q % 32 = 0 then [.put (wd (blk h hρ r) (148096 + 4 * (q / 32))) (lo (q / 32)), .put (wd (blk h hρ r) (148224 + 4 * (q / 32))) (hi (q / 32))] else []
  have mem1 {q : Nat} {e : Eff} (hq : q < 1024) (he : e ∈ l1 q) : ∃ o v, (o = 148096 + 4 * (q / 32) ∨ o = 148224 + 4 * (q / 32)) ∧ e = .put (wd (blk h hρ r) o) v ∧ q % 32 = 0 := by
    simp only [l1] at he; split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact he.elim (fun h => ⟨_, _, .inl rfl, h, ‹_›⟩) fun h => ⟨_, _, .inr rfl, h, ‹_›⟩
    · cases he
  have dsj {o o' : Nat} {v v' : Nat} (hne : o + 4 ≤ o' ∨ o' + 4 ≤ o) : Agree (.put (wd (blk h hρ r) o) v) (.put (wd (blk h hρ r) o') v') := .inl (wd_disj hne)
  have ag1 {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y : Eff} (hx : x ∈ l1 q) (hy : y ∈ l1 q') : Agree x y := by
    by_cases e : q = q'
    · subst e
      have two {e : Eff} (he : e ∈ l1 q) : e = .put (wd (blk h hρ r) (148096 + 4 * (q / 32))) (lo (q / 32)) ∨ e = .put (wd (blk h hρ r) (148224 + 4 * (q / 32))) (hi (q / 32)) := by
        simp only [l1] at he; split at he
        · simpa only [List.mem_cons, List.not_mem_nil, or_false] using he
        · cases he
      rcases two hx with rfl | rfl <;> rcases two hy with rfl | rfl
      · exact .inr ⟨rfl, rfl⟩
      · exact dsj (by omega)
      · exact dsj (by omega)
      · exact .inr ⟨rfl, rfl⟩
    · obtain ⟨o, v, ho, rfl, h0⟩ := mem1 hq hx; obtain ⟨o', v', ho', rfl, h0'⟩ := mem1 hq' hy
      exact dsj (by omega)
  have stv {R : Loc → Prop} {q o v : Nat} (ho : o + 4 ≤ 156416) (h4 : o % 4 = 0) (hR : ∀ l ∈ wd (blk h hρ r) o, R l) : (Act.st (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + o)) [v]).into (eb h hρ r q) R :=
    st_intoR h hρ (o := o) rfl (by simpa using ho) (by simp) (by simpa using h4) fun j hj l hl => hR l (by simpa [Nat.lt_one_iff.1 hj] using hl)
  refine Cta.fixedW (Z := Z1) (lg := l1) (fun q l => q % 32 = 0 ∧ (l ∈ wd (blk h hρ r) (148096 + 4 * (q / 32)) ∨ l ∈ wd (blk h hρ r) (148224 + 4 * (q / 32)))) hO (fun _ h => by cases h) (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ag1 hq hq' hx hy) (fun q hq => ?_) (fun w hw1 => ?_) fun M1 hpl1 hs1 hput1 Ts1 hT1 => .inr ⟨⟨5334, fun q hq => by rw [hT1 q hq]; exact hZ1 q⟩, fun Ts2 hT2 => ?_⟩
  · obtain ⟨o, v, ho, rfl, _⟩ := mem1 hq hx
    exact ⟨_, _, rfl, wd_nodup, fun l hl => by obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact (hOw _ (by omega) (by omega)).1⟩
  · rw [hT q hq, T12048_next]
    refine Free.mm5 fun x y => ?_
    unfold rd1
    rw [hv2 hq, e31 hq, e5 hq, ad (off := 148096) (z := 148096) rfl (by omega) (by omega), ad (off := 148224) (z := 148224) rfl (by omega) (by omega), a_ne]
    have hX : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q % 32 = 0 ∧ (l ∈ wd (blk h hρ r) (148096 + 4 * (q / 32)) ∨ l ∈ wd (blk h hρ r) (148224 + 4 * (q / 32)))) (fun _ => False) [] (0 + 1024 * 0) 0 (Z1 q) := by obtain ⟨K, e⟩ := hZ1 q; rw [e]; exact .inl rfl
    refine Free.br' (fun hc => ?_) fun _ => hX
    have hc := not_not.1 (ind_eq.1 hc)
    exact .inr (.inl ⟨stv (by omega) (by omega) fun l hl => ⟨by omega, .inl hl⟩, fun _ _ => .inr (.inl ⟨stv (by omega) (by omega) fun l hl => ⟨by omega, .inr hl⟩, fun _ _ => hX⟩)⟩)
  · refine Ww.mm5 (n := B + 10) (s := 5311) (x := wn w mn) (y := wn w mx) (K := fun q x y => rd1 (win k (tb h hρ r (32 * w + q))) (v2 k (tb h hρ r (32 * w + q))) x y (Z1 (32 * w + q))) (fun q hq => ?_) (fun q hq => h1 _ (by omega)) (fun q hq => h2 _ (by omega)) fun T1 h1' => ?_
    · have hq1 : 32 * w + q < 1024 := by omega
      rw [hT _ hq1, T12048_next, hln hq1, show (32 * w + q) % 32 = q by omega]
    · refine .run (n := B + 9) (fun q es T => es = l1 (32 * w + q) ∧ T = Z1 (32 * w + q)) (fun q hq => ?_) fun es2 T2 h2' => .stop h2' fun q hq => by rw [(h2' q hq).2]; exact (show (Z1 (32 * w + q)).halts from rfl)
      have hq1 : 32 * w + q < 1024 := by omega
      rw [h1' q hq, hmin q hq 0 (by omega), hmax q hq 0 (by omega)]
      unfold rd1
      rw [hv2 hq1, e31 hq1, e5 hq1, show (32 * w + q) % 32 = q by omega, show (32 * w + q) / 32 = w by omega, ad (off := 148096) (z := 148096) rfl (by omega) (by omega), ad (off := 148224) (z := 148224) rfl (by omega) (by omega), a_ne]
      refine Lw.br' (fun hc => ?_) fun hc => ?_
      · have hc := not_not.1 (ind_eq.1 hc)
        refine Lw.stR h hρ (n := B + 8) (o := 148096 + 4 * w) rfl (by simp only [List.length_cons, List.length_nil]; omega) (by simp) (by simp only [List.length_cons, List.length_nil]; omega) (Lw.stR h hρ (n := B + 7) (o := 148224 + 4 * w) rfl (by simp only [List.length_cons, List.length_nil]; omega) (by simp) (by simp only [List.length_cons, List.length_nil]; omega) (.stop ⟨?_, rfl⟩ rfl))
        have a1 := Nat.mod_eq_of_lt (hlo hw1); have a2 := Nat.mod_eq_of_lt (hhi hw1)
        simp only [l1]; rw [ite_eq_left (by omega), show (32 * w + q) / 32 = w by omega]
        simp only [lo, hi, Nat.reducePow] at a1 a2
        simp [lo, hi, a1, a2, show List.range 1 = [0] from rfl]
      · have hc := ind_ne.1 hc
        exact .stop ⟨by simp only [l1]; rw [ite_eq_right (by omega)], rfl⟩ rfl
  -- the second: warp 0
  have hW1 {o v q : Nat} (hq : q < 1024) (he : .put (wd (blk h hρ r) o) v ∈ l1 q) : Holds4 M1 (blk h hρ r) o v := fun j hj => hput1 q hq _ _ he j _ (by simp [wd, hj])
  have hmn1 (w : Nat) (hw1 : w < 32) : Holds4 M1 (blk h hρ r) (148096 + 4 * w) (lo w) := hW1 (q := 32 * w) (by omega) (by simp only [l1]; rw [ite_eq_left (by omega), show 32 * w / 32 = w by omega]; exact .head _)
  have hmx1 (w : Nat) (hw1 : w < 32) : Holds4 M1 (blk h hρ r) (148224 + 4 * w) (hi w) := hW1 (q := 32 * w) (by omega) (by simp only [l1]; rw [ite_eq_left (by omega), show 32 * w / 32 = w by omega]; exact .tail _ (.head _))
  let m0 : Nat := al5 min lo 0
  let x0 : Nat := al5 max hi 0
  have hm0 : m0 < 2 ^ 32 := by obtain ⟨q, hq, e⟩ := (loP lo).2; simp only [m0]; rw [e]; exact hlo hq
  have hx0 : x0 < 2 ^ 32 := by obtain ⟨q, hq, e⟩ := (hiP hi).2; simp only [x0]; rw [e]; exact hhi hq
  let l2 (q : Nat) : List Eff := if q < 8 then [.put (wd (blk h hρ q) (148352 + 4 * r)) m0, .put (wd (blk h hρ q) (148384 + 4 * r)) x0] else []
  have mem2 {q : Nat} {e : Eff} (he : e ∈ l2 q) : q < 8 ∧ (e = .put (wd (blk h hρ q) (148352 + 4 * r)) m0 ∨ e = .put (wd (blk h hρ q) (148384 + 4 * r)) x0) := by
    simp only [l2] at he; split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact ⟨‹_›, he⟩
    · cases he
  have mpa {q off : Nat} (hq : q < 8) (ho : off < 150000) : (eb h hρ r q).mapa (win k (tb h hρ r q) + (1280 + off)) q = some (q * 2 ^ 24 + (1280 + off)) := by
    rw [h.mapa, hw]
    have g1 : (r * 2 ^ 24 + (1280 + off)) / W24 = r := by change _ / 2 ^ 24 = _; omega
    have g2 : (r * 2 ^ 24 + (1280 + off)) % W24 = 1280 + off := by change _ % 2 ^ 24 = _; omega
    rw [g1, g2, ite_eq_left ⟨hr, hq⟩]
  have cla {q off : Nat} (hq : q < 8) (ho : off < 150000) : dis 32 ((AluOp.add 32).apply [q * 2 ^ 24 + (1280 + off), (AluOp.shl 32).apply [v0 k (tb h hρ r q), 2]]) 0 = q * 2 ^ 24 + (1280 + (off + 4 * r)) := by
    rw [hv0, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]; exact (dis0 (by omega)).trans (by omega)
  have hZ2f {q : Nat} {R : Loc → Prop} : Free (eb h hρ r q) (mem0 k d) (Given k) R (fun _ => False) [] (0 + 1024 * 0) 0 (Z2 q) := by obtain ⟨K, _, e, _⟩ := hZ2 q; rw [e]; exact .inl rfl
  have hZ2r {q : Nat} : (Z2 q).rests ∧ (Z2 q).halts := by obtain ⟨K, _, e, _⟩ := hZ2 q; rw [e]; exact ⟨rfl, rfl⟩
  have hTn {q : Nat} (hq : q < 1024) : Ts2 q = br (ind (¬q / 32 = 0)) (.act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + (1280 + (148224 + 4 * (q % 32))))) fun a => .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + (1280 + (148096 + 4 * (q % 32))))) fun a1 =>
      TopK.mm5 5340 (q % 32) (a1.getD 0 0) (a.getD 0 0) fun x y => rd2 (tb h hρ r q) (q % 32) x y (Z2 q)) (Z2 q) := by
    rw [hT2 q hq, hT1 q hq]
    simp only [Z1]
    rw [T12078_next, hln hq, e47 hq, e48 hq, ad (off := 148096) (z := 148096) rfl (by omega) (by omega), ad (off := 148224) (z := 148224) rfl (by omega) (by omega), a_ne, show ind (¬q / 32 % 2 ^ 32 = 0 % 2 ^ 32) = ind (¬q / 32 = 0) from ind_iff (by omega)]
  have dj2 {q q' o o' : Nat} (hq : q < 8) (hq' : q' < 8) (hne : q ≠ q' ∨ o + 4 ≤ o' ∨ o' + 4 ≤ o) : Disj (wd (blk h hρ q) o) (wd (blk h hρ q') o') := wd_apart h hρ hq hq' hne
  refine Cta.fixedW (Z := Z2) (lg := l2) (fun q l => q < 8 ∧ (l ∈ wd (blk h hρ q) (148352 + 4 * r) ∨ l ∈ wd (blk h hρ q) (148384 + 4 * r))) hpl1 (fun _ h => by cases h) (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q hq => ?_) (fun w hw1 => ?_) fun M3 hpl3 hs3 hput3 Ts3 hT3 => .inl ⟨.inr ⟨5408, fun q hq => by rw [hT3 q hq]; exact hZ2 q⟩, fin M3 Ts3 hpl3 (fun l g1 g2 => ?_) ⟨?_, ?_⟩ hT3⟩
  · obtain ⟨h8, rfl | rfl⟩ := mem2 hx
    · exact ⟨_, _, rfl, wd_nodup, fun l hl => hOk q h8 _ (.inl rfl) l hl⟩
    · exact ⟨_, _, rfl, wd_nodup, fun l hl => hOk q h8 _ (.inr rfl) l hl⟩
  · obtain ⟨a1, e1⟩ := mem2 hx; obtain ⟨a2, e2⟩ := mem2 hy
    by_cases e : q = q'
    · subst e
      rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl (dj2 a1 a2 (by omega))
      · exact .inl (dj2 a1 a2 (by omega))
      · exact .inr ⟨rfl, rfl⟩
    · rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> exact .inl (dj2 a1 a2 (.inl e))
  · rw [hTn hq]
    refine Free.br' (fun hc => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => Free.mm5 fun x y => ?_⟩)⟩)) fun _ => hZ2f
    have hq32 := not_not.1 (ind_eq.1 hc)
    unfold rd2
    rw [a_gtu]
    refine Free.br' (fun hc8 => ?_) fun _ => hZ2f
    have h8 := ind_eq.1 hc8
    rw [show q % 32 = q by omega, (s10165 h _).1, (s10165 h _).2]
    have sc {off : Nat} (ho : off = 148352 ∨ off = 148384) {v : Nat} : (Act.st .cluster 4 (q * 2 ^ 24 + (1280 + (off + 4 * r))) [v]).into (eb h hρ r q) (fun l => q < 8 ∧ (l ∈ wd (blk h hρ q) (148352 + 4 * r) ∨ l ∈ wd (blk h hρ q) (148384 + 4 * r))) := fun fps he fp hf l hl => by
      rw [show ([v] : List Nat).length = 1 from rfl, elems_cl h hρ (by omega) (by omega) (by omega)] at he
      cases he; rw [List.mem_singleton.1 hf] at hl
      exact ⟨by omega, by rcases ho with rfl | rfl; exacts [.inl hl, .inr hl]⟩
    refine Free.told (mpa (by omega) (by omega)) (by omega) ?_
    rw [cla (by omega) (by omega)]
    refine .inr (.inl ⟨sc (.inl rfl), fun _ _ => Free.told (mpa (by omega) (by omega)) (by omega) ?_⟩)
    rw [cla (by omega) (by omega)]
    exact .inr (.inl ⟨sc (.inr rfl), fun _ _ => hZ2f⟩)
  · by_cases hw0 : w = 0
    · subst hw0
      simp only [Nat.mul_zero, Nat.zero_add]
      refine .run (n := B + 19) (fun q es T => es = [] ∧ T = TopK.mm5 5340 q (lo q) (hi q) fun x y => rd2 (tb h hρ r q) q x y (Z2 q)) (fun q hq => ?_) fun es2 T2 h2' => ?_
      · have hrdl {o : Nat} (ho : 148096 ≤ o ∧ o + 4 ≤ 148352) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : (rdU l ∧ (false = true → b + 1 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ 0 * 32 + q → ¬(t' < 8 ∧ (l ∈ wd (blk h hρ t') (148352 + 4 * r) ∨ l ∈ wd (blk h hρ t') (148384 + 4 * r)))) := by
          refine ⟨by obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact (hOw _ (by omega) (by omega)).2, (fun h => by cases h), id, by simp, fun t' _ _ ⟨h8, h'⟩ => ?_⟩
          rcases h' with h' | h' <;> exact dj2 hr h8 (by omega) l hl h'
        simp only [Nat.mul_zero, Nat.zero_add]
        rw [hTn (by omega), show q / 32 = 0 by omega, show q % 32 = q by omega, br_not (by omega)]
        refine Lw.ldR h hρ (n := B + 18) (o := 148224 + 4 * q) (m := 1) (x := fun _ => hi q) (by omega) (by omega) (by omega) (by omega) (fun i hi' => by rw [Nat.lt_one_iff.1 hi']; exact ⟨hmx1 q hq, hhi hq⟩) (fun i hi' l hl => ⟨?_, by simp⟩) (Lw.ldR h hρ (n := B + 17) (o := 148096 + 4 * q) (m := 1) (x := fun _ => lo q) (by omega) (by omega) (by omega) (by omega) (fun i hi' => by rw [Nat.lt_one_iff.1 hi']; exact ⟨hmn1 q hq, hlo hq⟩) (fun i hi' l hl => ⟨?_, by simp⟩) (.stop ⟨rfl, rfl⟩ rfl))
        · have := hrdl (by omega) hl; simpa using this
        · have := hrdl (by omega) hl; simpa using this
      · refine Ww.mm5 (n := B + 9) (w := 0) (s := 5340) (x := lo) (y := hi) (K := fun q x y => rd2 (tb h hρ r q) q x y (Z2 q)) (fun q hq => by have := (h2' q hq).2; simpa using this) (fun q hq => hlo hq) (fun q hq => hhi hq) fun T3 h3' => ?_
        refine .run (n := B + 8) (fun q es T => es = l2 q ∧ T = Z2 q) (fun q hq => ?_) fun es4 T4 h4' => .stop (fun q hq => by simpa using h4' q hq) fun q hq => by have := (h4' q hq).2; simp only [Nat.mul_zero, Nat.zero_add] at this ⊢; rw [this]; exact hZ2r.2
        have e3 := h3' q hq; have e2 := (h2' q hq).1
        simp only [Nat.mul_zero, Nat.zero_add] at e3 e2 ⊢
        rw [e3, e2, hmin q hq 0 (by omega), hmax q hq 0 (by omega)]
        unfold rd2
        rw [a_gtu, (s10165 h _).1, (s10165 h _).2]
        refine Lw.br' (fun hc => ?_) fun hc => ?_
        · have h8 : q < 8 := by have := ind_eq.1 hc; omega
          refine Lw.told (n := B + 6) (mpa h8 (by omega)) (by omega) ?_
          rw [cla h8 (by omega)]
          refine .st (n := B + 5) (elems_cl h hρ h8 (by omega) (by omega)) (List.pairwise_singleton _ _) (Lw.told (n := B + 3) (mpa h8 (by omega)) (by omega) ?_)
          rw [cla h8 (by omega)]
          refine .st (n := B + 2) (elems_cl h hρ h8 (by omega) (by omega)) (List.pairwise_singleton _ _) (.stop ⟨?_, rfl⟩ hZ2r.1)
          have a1 := Nat.mod_eq_of_lt hm0; have a2 := Nat.mod_eq_of_lt hx0
          simp only [l2]; rw [ite_eq_left h8]
          simp only [m0, x0, Nat.reducePow] at a1 a2
          simp [m0, x0, a1, a2]
        · have h8 := ind_ne.1 hc
          exact .stop ⟨by simp only [l2]; rw [ite_eq_right (by omega)], rfl⟩ hZ2r.1
    · refine .run (n := B + 19) (fun q es T => es = l2 (32 * w + q) ∧ T = Z2 (32 * w + q)) (fun q hq => ?_) fun es2 T2 h2' => .stop h2' fun q hq => by rw [(h2' q hq).2]; exact hZ2r.2
      rw [hTn (by omega), br_yes (by omega)]
      exact .stop ⟨by simp only [l2]; rw [ite_eq_right (by omega)], rfl⟩ hZ2r.1
  · rw [hs3 l fun q hq x hx hl => ?_, hs1 l fun q hq x hx hl => ?_]
    · obtain ⟨o, v, ho, rfl, _⟩ := mem1 hq hx; obtain ⟨j, _, e⟩ := wd_mem.1 hl; exact g1 _ (by omega) e
    · obtain ⟨h8, rfl | rfl⟩ := mem2 hx
      · exact g2 q h8 _ (.inl rfl) hl
      · exact g2 q h8 _ (.inr rfl) hl
  · refine ⟨m0, fun q hq => ?_, ?_, fun R hR j hj => ?_⟩
    · have a1 := (loP lo).1 (q / 32) (by omega); have a2 := (loP (wn (q / 32) mn)).1 (q % 32) (by omega)
      simp only [wn, show 32 * (q / 32) + q % 32 = q by omega] at a2
      exact Nat.le_trans a1 a2
    · obtain ⟨w, hw1, e1⟩ := (loP lo).2; obtain ⟨q, hq, e2⟩ := (loP (wn w mn)).2
      exact ⟨32 * w + q, by omega, e1.trans e2⟩
    · exact hput3 R (by omega) (wd (blk h hρ R) (148352 + 4 * r)) _ (by simp only [l2]; rw [ite_eq_left hR]; exact .head _) j _ (by simp [wd, hj])
  · refine ⟨x0, fun q hq => ?_, ?_, fun R hR j hj => ?_⟩
    · have a1 := (hiP hi).1 (q / 32) (by omega); have a2 := (hiP (wn (q / 32) mx)).1 (q % 32) (by omega)
      simp only [wn, show 32 * (q / 32) + q % 32 = q by omega] at a2
      exact Nat.le_trans a2 a1
    · obtain ⟨w, hw1, e1⟩ := (hiP hi).2; obtain ⟨q, hq, e2⟩ := (hiP (wn w mx)).2
      exact ⟨32 * w + q, by omega, e1.trans e2⟩
    · exact hput3 R (by omega) (wd (blk h hρ R) (148384 + 4 * r)) _ (by simp only [l2]; rw [ite_eq_left hR]; exact .tail _ (.head _)) j _ (by simp [wd, hj])
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.least
#print axioms Lachesis.TopK.T12078_next
