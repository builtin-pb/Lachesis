import Kernels.TopK.M7h

/-! # More than 64 ties, from the first phase to the last -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
attribute [local irreducible] cntD cumD allD two

theorem ofInt_lt_sb {x y : Nat} : sb x y < 2 ^ 32 := by unfold sb; rw [a_sub]; exact ofInt_lt

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem many1 {n F B ab : Nat} {W M : Mem} {Ts : Nat → Tree} {C : Cand} {e : Nat → Nat} (hM : Kept k d ρ (blk h hρ 0) W M) (hz : Holds4 M (blk h hρ 0) 0 0) (hT : ∀ q < 1024, Ts q = (t1492 (th h (blk h hρ 0) q) F ab C q (e q)).next [])
    (next : ∀ (M : Mem) (Ts : Nat → Tree) (X : Nat → Nat), Kept k d ρ (blk h hρ 0) W M → Holds4 M (blk h hρ 0) 0 0 → (∀ w < 32, X w < 2 ^ 32 ∧ Holds4 M (blk h hρ 0) (1168 + 4 * w) (X w)) → (∀ q < 1024, ∀ b < 32, (X (q / 32)).testBit b = false → (e q).testBit b = false) → (∀ q < 1024, Ts q = (t1497 (th h (blk h hρ 0) q) F ab C q).next []) → Solo h hρ (B + 46) n 7 M Ts) :
    Solo h hρ (B + 46) (n + 1) 6 M Ts := by
  classical
  have : ∀ w, ∃ x < 2 ^ 32, reduxF (.or 32) 0 (offers 3194 w fun t => e t % 2 ^ 32) = some x ∧ ∀ b < 32, x.testBit b = false → ∀ q < 32, (e (32 * w + q) % 2 ^ 32).testBit b = false := fun w => redux_or
  choose X hX1 hX2 hX3 using this
  have rest (q : Nat) : (t1497 (th h (blk h hρ 0) q) F ab C q).halts ∧ (t1497 (th h (blk h hρ 0) q) F ab C q).rests := by unfold t1497 T1497; exact ⟨rfl, rfl⟩
  let lg (q : Nat) : List Eff := if q % 32 = 0 then [.put (wd (blk h hρ 0) (1168 + 4 * (q / 32))) (X (q / 32))] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q % 32 = 0 ∧ e = .put (wd (blk h hρ 0) (1168 + 4 * (q / 32))) (X (q / 32)) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have h1118 {q : Nat} (hq : q < 1024) : v1009 k (th h (blk h hρ 0) q) = ind (¬q % 32 = 0) := by rw [v1009, lane47 h hρ hq, a_ne]; unfold ind; congr 1; simp; omega
  refine Solo.phaseK h hρ (R := fun q l => q % 32 = 0 ∧ l ∈ wd (blk h hρ 0) (1168 + 4 * (q / 32))) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg q ∧ T = t1497 (th h (blk h hρ 0) q) F ab C q)
    hM (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    have fX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => q % 32 = 0 ∧ l ∈ wd (blk h hρ 0) (1168 + 4 * (q / 32))) (fun _ => False) [] (0 + 1024 * 0) 0 (t1497 (th h (blk h hρ 0) q) F ab C q) := by unfold t1497 T1497; exact .inl rfl
    refine .inr (.inl ⟨trivial, fun a _ => Free.br' (fun hb => ?_) fun _ => fX⟩)
    rw [h1118 hq, ind_eq, not_not] at hb
    refine Free.st' (st_into h hρ (adr418' h hρ hq) (by simp <;> omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨hb, ?_⟩) fun _ => fX
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    refine .coll (n := B + 45) (s := 3194) (arg := fun t => e t % 2 ^ 32) (f := fun _ => reduxF (.or 32) 0) (K := fun q a => br (v1009 k (th h (blk h hρ 0) q)) (.act (.st (.sp .shared) 4 (dis 32 (v418 k (th h (blk h hρ 0) q)) 1168) [a.getD 0 0]) fun _ => t1497 (th h (blk h hρ 0) q) F ab C q) (t1497 (th h (blk h hρ 0) q) F ab C q)) (x := fun _ => X w)
      (fun q hq => by rw [hT _ (hq0 hq)]; rfl) (fun q hq => hX2 w) fun T1 h1 => ?_
    refine Ww.lanes (P := fun q es T => es = lg q ∧ T = t1497 (th h (blk h hρ 0) q) F ab C q) (n := B + 44) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _).1
    rw [h1 q hq]
    have hq1 := hq0 hq
    have hqw : (32 * w + q) / 32 = w := by omega
    generalize 32 * w + q = q' at *
    rw [h1118 hq1]
    refine Lw.br' (fun hb => ?_) fun hb => ?_
    · have hb := not_not.1 (ind_eq.1 hb)
      refine Lw.stS h hρ (n := B + 43) (adr418' h hρ hq1) (by simp <;> omega) (by simp) (by simp <;> omega) (.stop ⟨?_, rfl⟩ (rest _).2)
      simp only [lg, hb, ↓reduceIte, List.length_cons, List.length_nil, show List.range (0 + 1) = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, List.nil_append, hqw, Nat.mod_eq_of_lt (hX1 w)]
    · have hb := ind_ne.1 hb
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right hb], rfl⟩ (rest _).2
  · rw [hP.1]; intro e he
    obtain ⟨_, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => ⟨_, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨3197, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' X hM' (hz.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun w hw => ⟨hX1 w, ?_⟩) (fun q hq b hb h0 => ?_) fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold t1497 T1497; exact ⟨_, rfl⟩
    · rw [(hP q hq).1] at hx
      obtain ⟨_, rfl⟩ := mem hx
      exact wd_disj (o := 0) (o' := 1168 + 4 * (q / 32)) (by omega) l hl hl'
    · have hx : .put (wd (blk h hρ 0) (1168 + 4 * w)) (X w) ∈ es (32 * w) := by
        rw [(hP _ (by omega)).1]; simp only [lg]; rw [ite_eq_left (by omega), show 32 * w / 32 = w by omega]; exact .head _
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · have := hX3 _ b hb h0 (q % 32) (by omega)
      rwa [show 32 * (q / 32) + q % 32 = q by omega, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and] at this
    · rw [hT'' q hq, (hP q hq).2]

/-- The bytes in question are known to all, and the first round begins, or none is needed. -/
theorem many2 {n F B ab : Nat} {g : Nat → Nat} {W M : Mem} {Ts : Nat → Tree} {C : Cand} {X : Nat → Nat} (hF : 6 ≤ F) (hR : ∀ f l, Rok C (rou0 ab f l)) (hL : Lead k d ρ ab g W) (hPl : Pool k d ρ ab g (fun j => j < 2048 ∧ C.ac j = 1) C.id) (hK : ∀ j, j < 2048 ∧ C.ac j = 1 → C.ke j = ek (sco k d ρ (C.id j)))
    (hM : Kept k d ρ (blk h hρ 0) W M) (hz : Holds4 M (blk h hρ 0) 0 0) (hX : ∀ w < 32, X w < 2 ^ 32 ∧ Holds4 M (blk h hρ 0) (1168 + 4 * w) (X w)) (hD : ∀ b < 32, (∀ w < 32, (X w).testBit b = false) → ∀ i j, i < 2048 ∧ C.ac i = 1 → j < 2048 ∧ C.ac j = 1 → (C.ke i).testBit b = (C.ke j).testBit b)
    (hT : ∀ q < 1024, Ts q = (t1497 (th h (blk h hρ 0) q) F ab C q).next []) :
    Solo h hρ (B + 46) (n + 30) 7 M Ts := by
  classical
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  -- the same word for every warp
  obtain ⟨y, hy, hy', hy0⟩ := redux_or (s := 3200) (w := 0) (arg := fun t => X (t % 32))
  have hy2 (w : Nat) : reduxF (.or 32) 0 (offers 3200 w fun t => X (t % 32)) = some y := by
    rw [← hy']; congr 1; funext q; unfold offers; simp only; rw [show (32 * w + q.val) % 32 = (32 * 0 + q.val) % 32 by omega]
  let f := if y = 0 then 0 else fbyte y
  let l := if y = 0 then 0 else lbyte y
  have hfl : f ≤ l ∧ l ≤ 3 ∧ ∀ b < 32, 32 ≤ b + 8 * f ∨ b + 8 * l < 24 → y.testBit b = false := by
    by_cases h0 : y = 0
    · simp [f, l, h0]
    · simp only [f, l, h0, ↓reduceIte]; exact byte_spec h0 hy
  have way (q : Nat) : br (AluOp.apply (.setp .eq 32 false) [y, 0]) (br (gtU (fbyte y) (lbyte y)) (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab (fbyte y) (lbyte y))) .done) (br (gtU 0 0) (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab 0 0)) .done) =
      hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab f l) := by
    rw [a_eq, Nat.mod_eq_of_lt hy, Nat.zero_mod, br_ind]
    by_cases h0 : y = 0
    · simp only [f, l, h0, ↓reduceIte]; rfl
    · obtain ⟨b1, b2, -⟩ := byte_spec h0 hy
      simp only [f, l, h0, ↓reduceIte]
      exact br_zero (by rw [gtU, a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ind_eq]; omega) _ _
  let S := rou0 ab f l
  let lg (q : Nat) : List Eff := if q < 256 then [.put (wd (blk h hρ 0) (144 + 4 * q)) 0] else []
  let Te (q : Nat) : Tree := t1525 (th h (blk h hρ 0) q) (F + 1) F C q S
  have rest (q : Nat) : (Te q).halts ∧ (Te q).rests := by
    simp only [Te]; unfold t1525 T1525; exact ⟨rfl, rfl⟩
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q < 256 ∧ e = .put (wd (blk h hρ 0) (144 + 4 * q)) 0 := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hhd {q : Nat} (hq : q < 1024) : hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q S = .tau (if q < 256 then .act (.st (.sp .shared) 4 (1280 + (144 + 4 * q)) [0]) fun _ => Te q else Te q) := by
    rw [hd_succ, (v1158_ h hρ hq).2.2, br_ind, adr1135 h hρ hq]
    congr 1
    by_cases hc : 255 < q
    · rw [ite_eq_left hc, ite_eq_right (by omega)]
    · rw [ite_eq_right hc, ite_eq_left (by omega)]
  -- whatever is told, only the counts are cleared
  have ffX (q : Nat) (C : Cand) (S : Rou) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l' => ∃ b < 256, b = q ∧ l' ∈ wd (blk h hρ 0) (144 + 4 * b)) (fun _ => False) [] (0 + 1024 * 0) 0 (t1525 (th h (blk h hρ 0) q) (F + 1) F C q S) := by unfold t1525 T1525; exact .inl rfl
  have ffh {q : Nat} (hq : q < 1024) (S : Rou) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l' => ∃ b < 256, b = q ∧ l' ∈ wd (blk h hρ 0) (144 + 4 * b)) (fun _ => False) [] (0 + 1024 * 0) 0 (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q S) := by
    rw [hd_succ, (v1158_ h hρ hq).2.2]
    refine Free.br' (fun hc => ?_) fun _ => ffX q C S
    have hc := ind_eq.1 hc
    refine Free.st' (st_into h hρ (adr1135 h hρ hq) (by simp; omega) (by simp) (by simp <;> omega) fun i hi l' hl => ⟨q, by omega, rfl, ?_⟩) fun _ => ffX q C S
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  rw [show n + 30 = (n + 29) + 1 from rfl]
  refine Solo.phaseK h hρ (R := fun q l' => ∃ b < 256, b = q ∧ l' ∈ wd (blk h hρ 0) (144 + 4 * b)) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg q ∧ T = Te q)
    hM (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, t1497_next]
    exact .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => Free.br' (fun _ => ffh hq _) fun _ => trivial) fun _ => Free.br' (fun _ => ffh hq _) fun _ => trivial⟩)⟩)
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    refine .run (n := B + 45) (fun q es T => es = [] ∧ T = .act (.coll 3200 (X ((32 * w + q) % 32)) (reduxF (.or 32) 0)) fun a =>
      br (AluOp.apply (.setp .eq 32 false) [a.getD 0 0, 0]) (br (gtU (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0))) (hd (th h (blk h hρ 0) (32 * w + q)) (F + 1) (F + 1) C (32 * w + q) (rou0 ab (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0)))) .done) (br (gtU 0 0) (hd (th h (blk h hρ 0) (32 * w + q)) (F + 1) (F + 1) C (32 * w + q) (rou0 ab 0 0)) .done)) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq), t1497_next]
      have hq1 := hq0 hq
      generalize 32 * w + q = q' at *
      have hx := hX (q' % 32) (by omega)
      refine Lw.ldS h hρ (n := B + 44) (x := fun _ => X (q' % 32)) (adr421' h hρ hq1) (by simp; omega) (by simp) (by simp <;> omega) (fun i hi => ⟨?_, hx.1⟩) (fun i hi l' hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ ⟨b, hb, _, hr⟩ => ?_⟩, by simp⟩) (.stop ⟨rfl, ?_⟩ rfl)
      · obtain rfl : i = 0 := by simpa using hi
        exact hx.2
      · obtain rfl : i = 0 := by simpa using hi
        exact wd_disj (o := 1168 + 4 * (q' % 32) + 4 * 0) (o' := 144 + 4 * b) (by omega) l' hl hr
      · simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mod_eq_of_lt hx.1]
    refine .coll (n := B + 44) (s := 3200) (arg := fun t => X (t % 32)) (f := fun _ => reduxF (.or 32) 0) (K := fun q a => br (AluOp.apply (.setp .eq 32 false) [a.getD 0 0, 0]) (br (gtU (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0))) (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0)))) .done) (br (gtU 0 0) (hd (th h (blk h hρ 0) q) (F + 1) (F + 1) C q (rou0 ab 0 0)) .done))
      (x := fun _ => y) (fun q hq => (hP q hq).2) (fun q hq => hy2 w) fun T1 h1 => ?_
    refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 43) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _).1
    rw [h1 q hq, (hP q hq).1]
    have hq1 := hq0 hq
    generalize 32 * w + q = q' at *
    simp only [List.getD_cons_zero]
    rw [way q']
    rw [hhd hq1]
    refine .tau (n := B + 42) ?_
    by_cases hc : q' < 256
    · rw [ite_eq_left hc]
      refine Lw.stS h hρ (n := B + 41) rfl (by simp; omega) (by simp) (by simp <;> omega) (.stop ⟨?_, rfl⟩ (rest _).2)
      simp only [lg]; rw [ite_eq_left hc]; simp
    · rw [ite_eq_right hc]
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right hc], rfl⟩ (rest _).2
  · rw [hP.1]; intro e he
    obtain ⟨_, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => ⟨_, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨3225, fun q hq => ?_⟩, fun Ts'' hT'' => ?_⟩
    · rw [(hP q hq).2]; simp only [Te]; unfold t1525 T1525; exact ⟨_, rfl⟩
    · obtain ⟨j, hj⟩ : ∃ j, f + (j + 1) = l + 1 := ⟨l - f, by omega⟩
      have hF : Fair k d ρ C S g W := ⟨hL, hPl, hK, fun i j hi hj b hb h' => hD b hb (fun w hw => by have := hy0 b hb (hfl.2.2 b hb h') w hw; rwa [show (32 * 0 + w) % 32 = w by omega] at this) i j hi hj, hfl.1, hfl.2.1, by
        have hs : ∀ f ≤ 3, (AluOp.apply (.neg 32) [AluOp.apply (.shl 32) [f, 3]] + 8 * f) % 2 ^ 32 = 0 ∧ AluOp.apply (.neg 32) [AluOp.apply (.shl 32) [f, 3]] < 2 ^ 32 := by decide +kernel
        have hr : ∀ f ≤ 3, ∀ l ≤ 3, (sb f l + l) % 2 ^ 32 = f := by decide +kernel
        exact ⟨(hs f (by omega)).1, (hs f (by omega)).2, hr f (by omega) l hfl.2.1, ofInt_lt_sb⟩⟩
      rw [show n + 29 = 6 * j + (n + 24 - 6 * j) + 5 by omega]
      refine round_from h hρ (F := F + 1) (N := F) (S := S) (C := C) (rounds h hρ j) (hR f l) hF hj (by change l < _; omega) (by omega) ⟨hM', fun b hb => ?_, hz.same fun l' hl => hs l' fun ⟨q, hq, x, hx, hl'⟩ => ?_⟩ fun q hq => by rw [hT'' q hq, (hP q hq).2]
      · have hx : .put (wd (blk h hρ 0) (144 + 4 * b)) 0 ∈ es b := by rw [(hP _ (by omega)).1]; simp only [lg]; rw [ite_eq_left hb]; exact .head _
        exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
      · rw [(hP q hq).1] at hx
        obtain ⟨_, rfl⟩ := mem hx
        exact wd_disj (o := 0) (o' := 144 + 4 * q) (by omega) l' hl hl'
end
end Lachesis.TopK
