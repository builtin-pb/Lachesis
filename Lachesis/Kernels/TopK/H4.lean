import Kernels.TopK.E9

/-! # The joined phase where the margin's bin is too full: RECOVER1 clears a table -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- What the phase leaves: the finder's words, and the table from `o` on cleared. -/
structure Rc3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L r b0 o : Nat) (M : Mem) : Prop extends S3 k d h hρ L r M where
  w0 : Holds4 M (blk h hρ r) 384 b0
  w1 : Holds4 M (blk h hρ r) 388 (L - cs3 k d ρ L (b0 + 1))
  w2 : Holds4 M (blk h hρ r) 392 (tot k d ρ L b0)
  zero : ∀ i < 2048, Holds4 M (blk h hρ r) (o + 4 * i) 0

/-- The table that is cleared. -/
def tb3 (b : Nat) : Nat := open Classical in if probed b then 148096 else 528

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r : Nat}
include h hρ

theorem rec3p {F L B b b0 : Nat} {Fin After : Mem → (Nat → Tree) → Prop} {rd O : Loc → Prop} (hrd : OwnR (blk h hρ r) rd) (hOw : OwnO k (blk h hρ r) O) {M : Mem} {Ts : Nat → Tree} (hF : 2 ≤ F) (hr : r < 8) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (hM : Fd3 k d h hρ L r b0 M) (htot : 2048 < tot k d ρ L b0) (hOp : ∀ l, O l → (M l).plain) (hOz : ∀ o, tb3 b0 ≤ o → o < tb3 b0 + 8192 → O (sr (blk h hρ r) o))
    (hT : ∀ q < 1024, Ts q = (T2172 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next [])
    (next1 : probed b0 → ∀ M Ts, (∀ l, O l → (M l).plain) → Rc3 k d h hρ L r b0 148096 M → (∀ q < 1024, ∃ y, cvB.gives [bh b0] y = true ∧ Ts q = prB (t := tb h hρ r q) F L (st L r) (ln L r) b0 (2048 - (L - cs3 k d ρ L (b0 + 1))) (bs' y) (sg L r)) → After M Ts)
    (next2 : ¬probed b0 → ∀ M Ts, (∀ l, O l → (M l).plain) → Rc3 k d h hρ L r b0 528 M → (∀ q < 1024, ∃ y, cvB.gives [bh b0] y = true ∧ Ts q = sgB (t := tb h hρ r q) F (st L r) (ln L r) b0 (bs' y) 0 0 0 2048 (sg L r) (2048 - (L - cs3 k d ρ L (b0 + 1))) 0) → After M Ts) :
    Pw3 h hρ r rd O (B + 15) b Fin After M Ts := by
  classical
  have hlen := len_le h hρ
  have hsc := scores_end h hρ
  have hst := st_le hr hL2.1
  have hln := ln_le (r := r) hL2.2
  have hab := hbin.1
  let c : Nat := blk h hρ r
  let o0 := tb3 b0
  have ho0 : o0 = 148096 ∨ o0 = 528 := by simp only [o0, tb3]; split <;> simp
  let lg (q : Nat) : List Eff := [.put (wd c (o0 + 4 * q)) 0, .put (wd c (o0 + 4 * (q + 1024))) 0]
  let E1 (q y : Nat) : Tree := prB (t := tb h hρ r q) F L (st L r) (ln L r) b0 (2048 - (L - cs3 k d ρ L (b0 + 1))) (bs' y) (sg L r)
  let E2 (q y : Nat) : Tree := sgB (t := tb h hρ r q) F (st L r) (ln L r) b0 (bs' y) 0 0 0 2048 (sg L r) (2048 - (L - cs3 k d ρ L (b0 + 1))) 0
  let P (q : Nat) (es : List Eff) (T : Tree) : Prop := es = lg q ∧ ∃ y, cvB.gives [bh b0] y = true ∧ T = if probed b0 then .act (.bar 3929) fun _ => E1 q y else .act (.bar 4610) fun _ => E2 q y
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : ∃ i < 2, e = .put (wd c (o0 + 4 * (q + 1024 * i))) 0 := by
    simp only [lg, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
  have hZ {q : Nat} {l : Loc} (hq : q < 1024) (hl : Zs c q l) : ∃ o, (528 ≤ o ∧ o < 8720 ∨ 148096 ≤ o ∧ o < 156288) ∧ l = sr c o := by
    obtain ⟨i, hi, hl | hl⟩ := hl <;> obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl <;> exact ⟨_, by omega, rfl⟩
  have hHd {l : Loc} (hl : Hd c l) {q : Nat} (hq : q < 1024) : ¬Zs c q l := fun hz => by
    obtain ⟨o, h1, e⟩ := hZ hq hz; obtain ⟨o', h2, h3, e'⟩ := hl
    rw [e] at e'; have := sr_inj e'; omega
  have hHr {l : Loc} (hl : Hd c l) : rd l := by obtain ⟨o', h2, h3, rfl⟩ := hl; exact hrd o' (.inl (by omega))
  have htz : (AluOp.setp Cmp.gt 32 false).apply [tot k d ρ L b0, 2048] ≠ 0 := by
    have h1 := cs3_le (k := k) (d := d) (ρ := ρ) (n := b0 + 1) hL2.1 (by omega)
    rw [cs3_succ] at h1
    rw [a_gtu, ind_ne]; omega
  refine Ph.phaseX (B := B + 15) (R := fun q l => Zs c q l) (A := fun _ => False) (x := wd c 128) (v0 := 0) (r0 := 64) (bd := fun _ _ => True) (cp := fun _ T => T) P
    hOp (fun _ _ h => by cases h) (.inr ⟨hM.above.word (by decide), by decide⟩) (fun l hl => ?_) (shown3 h hρ hrd hF hr hL2 hb0 hM hT) (fun q hq => ?_) (fun q _ => .id) (.inl fun _ _ => trivial)
    (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hpl hs hO hput htick => ?_
  · have hl := hl.resolve_left id
    refine ⟨hrd.wd (by omega) hl, (fun h => by cases h), fun q hq hz => ?_⟩
    obtain ⟨o, h1, e⟩ := hZ hq hz; obtain ⟨j, hj, e'⟩ := wd_mem.1 hl
    rw [e] at e'; have := sr_inj e'; omega
  · rw [hT q hq, T2172_next']
    refine .inr (.inl ⟨trivial, fun a ha => ?_⟩)
    rw [hd3_told h hρ hL2 hb0 hM (fun _ h => h) ha]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [br_pos htz]
    exact Free.recH h hρ hF hr hq fun _ h => h
  · have hrd' {q : Nat} {l : Loc} (hl : Hd c l) : rd l ∧ (false = true → b ≤ 1 → ¬Dl k (blk h hρ r) l) ∧ ¬False ∧ l ∉ wd c 128 ∧ ∀ t' < 1024, t' ≠ q → ¬Zs c t' l :=
      ⟨hHr hl, (fun h => by cases h), id, hl.off (by omega), fun _ ht _ => hHd hl ht⟩
    refine Ww.lanes (P := P) (n := B + 14) (fun q hq => ?_) fun q es T hT => ?_
    · have hq1 : 32 * w + q < 1024 := by omega
      generalize 32 * w + q = q' at *
      beta_reduce
      rw [hT q' hq1, T2172_next']
      refine Lw.ldR h hρ (n := B + 13) (o := 384) (m := 4) (by omega) (by omega) (by omega) (by omega) (fun i hi => hd3 h hρ hL2 hb0 hM i hi) (fun i hi l hl => ⟨hrd' (Hd.wd (by omega) hl), by simp⟩) ?_
      rw [show (List.range 4).map (fun i => if i = 0 then b0 else if i = 1 then L - cs3 k d ρ L (b0 + 1) else if i = 2 then tot k d ρ L b0 else 0) = [b0, L - cs3 k d ρ L (b0 + 1), tot k d ρ L b0, 0] from rfl]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [br_pos htz]
      refine (Lw.recH h hρ (N := 0) hF hr hq1 (by omega) hM.w1 (fun l hl => hrd' (Hd.wd (by omega) hl)) (fun hp y hy => ?_) fun hp y hy => ?_).mono (by omega)
      · refine .stop ⟨?_, y, hy, (ite_eq_left hp).symm⟩ rfl
        simp only [lg, o0, tb3, ite_eq_left hp]; rfl
      · refine .stop ⟨?_, y, hy, (ite_eq_right hp).symm⟩ rfl
        simp only [lg, o0, tb3, ite_eq_right hp]; rfl
    · obtain ⟨-, y, -, rfl⟩ := hT; split <;> exact rfl
  · rw [hP.1]; intro e he
    obtain ⟨i, hi, rfl⟩ := mem he
    exact ⟨wd_nodup, fun l hl => by obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl; exact hOz _ (by simp only [o0]; omega) (by simp only [o0]; omega)⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨i, hi, rfl⟩ := mem hx; obtain ⟨i', hi', rfl⟩ := mem hy
      by_cases e : q + 1024 * i = q' + 1024 * i'
      · rw [e]; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · have hsame {l : Loc} (hl : ∀ o, (528 ≤ o ∧ o < 8720 ∨ 148096 ≤ o ∧ o < 156288) → l ≠ sr c o) : M' l = M l := hs l fun ⟨q, hq, x, hx, hl'⟩ => by
      rw [(hP q hq).1] at hx
      obtain ⟨i, hi, rfl⟩ := mem hx
      obtain ⟨j, hj, e⟩ := wd_mem.1 hl'
      exact hl _ (by omega) e
    have keep {o v : Nat} (ho : o + 4 ≤ 528) (hv : Holds4 M c o v) : Holds4 M' c o v := fun j hj => by rw [hsame fun o' h' e => by have := sr_inj e; omega]; exact hv j hj
    have hrc : Rc3 k d h hρ L r b0 o0 M' := by
      refine ⟨hM.toS3.nextO h hρ hOw hpl hO fun p hp j hj => hsame fun o' h' e => ?_, keep (by omega) hM.w0, keep (by omega) hM.w1, keep (by omega) hM.w2, fun i hi j hj => ?_⟩
      · have := sr_inj e; have h1 : p < ln L r + 7 := by omega
        omega
      · by_cases h1 : i < 1024
        · exact hput i h1 (wd c (o0 + 4 * i)) 0 (by rw [(hP i h1).1]; exact .head _) j _ (by simp [wd, hj, c])
        · exact hput (i - 1024) (by omega) (wd c (o0 + 4 * i)) 0 (by rw [(hP (i - 1024) (by omega)).1, show i = i - 1024 + 1024 by omega]; simp [lg]) j _ (by simp [wd, hj, c])
    by_cases hp : probed b0
    · have e0 : o0 = 148096 := ite_eq_left hp
      rw [e0] at hrc
      refine .inr ⟨⟨3929, fun q hq => ?_⟩, fun Ts'' hT'' => next1 hp M' Ts'' hpl hrc fun q hq => ?_⟩
      · obtain ⟨-, y, -, e⟩ := hP q hq; rw [e, ite_eq_left hp]; exact ⟨_, rfl⟩
      · obtain ⟨-, y, hy, e⟩ := hP q hq; exact ⟨y, hy, by rw [hT'' q hq, e, ite_eq_left hp]; rfl⟩
    · have e0 : o0 = 528 := ite_eq_right hp
      rw [e0] at hrc
      refine .inr ⟨⟨4610, fun q hq => ?_⟩, fun Ts'' hT'' => next2 hp M' Ts'' hpl hrc fun q hq => ?_⟩
      · obtain ⟨-, y, -, e⟩ := hP q hq; rw [e, ite_eq_right hp]; exact ⟨_, rfl⟩
      · obtain ⟨-, y, hy, e⟩ := hP q hq; exact ⟨y, hy, by rw [hT'' q hq, e, ite_eq_right hp]; rfl⟩
end
end
end Lachesis.TopK
