import Kernels.TopK.H8

/-! # The prefix sums of a table of 2,048 words, two a thread, and the bin at the margin

The trees and the phases for any such table: PROBE1 has them once, RESCAN1 in every round. -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- A thread's two words, added up along its warp; the warp's last stores the sum. -/
def pfT (s1 s2 s3 s4 s5 ln v1 v2 v3 v4 v5 v6 ad ad' : Nat) (Nx : Nat → Nat → Nat → Tree) : Tree := .act (.ld (.sp .shared) 4 2 ad) fun a =>
  sc s1 1 ln v1 (AluOp.apply (.add 32) [a.getD 1 0, a.getD 0 0]) fun x => sc s2 2 ln v2 x fun x => sc s3 4 ln v3 x fun x => sc s4 8 ln v4 x fun x => sc s5 16 ln v5 x fun x =>
    br v6 (.act (.st (.sp .shared) 4 ad' [x]) fun _ => Nx (a.getD 0 0) (a.getD 1 0) x) (Nx (a.getD 0 0) (a.getD 1 0) x)
/-- The first warp adds up the warps' sums. -/
def w0T (s1 s2 s3 s4 s5 ln v1 v2 v3 v4 v5 v6 ad : Nat) (Nx : Tree) : Tree := br v6 (.act (.ld (.sp .shared) 4 1 ad) fun a =>
  sc s1 1 ln v1 (a.getD 0 0) fun x => sc s2 2 ln v2 x fun x => sc s3 4 ln v3 x fun x => sc s4 8 ln v4 x fun x => sc s5 16 ln v5 x fun x => .act (.st (.sp .shared) 4 ad [x]) fun _ => Nx) Nx
/-- The thread that has the bin at the margin tells which, how many lie above, and how many in it. -/
def fnT (z rm h0 h1 x i1 i0 T y : Nat) (Nx : Tree) : Tree :=
  let S := AluOp.apply (.sub 32) [T, AluOp.apply (.add 32) [x, y]]
  br (AluOp.apply (.or 1) [AluOp.apply (.setp .ge 32 false) [S, rm], AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [S, h1], rm]]) (.act (.st (.sp .shared) 4 (z + 1664) [i1, S, h1, 0]) fun _ => Nx)
    (br (AluOp.apply (.or 1) [AluOp.apply (.setp .ge 32 false) [AluOp.apply (.add 32) [S, h1], rm], AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [AluOp.apply (.add 32) [S, h1], h0], rm]]) (.act (.st (.sp .shared) 4 (z + 1664) [i0, AluOp.apply (.add 32) [S, h1], h0, 0]) fun _ => Nx) Nx)
def mgT (z v ad rm h0 h1 x i1 i0 : Nat) (Nx : Tree) : Tree := .act (.ld (.sp .shared) 4 1 (z + 1804)) fun a => br v (.act (.ld (.sp .shared) 4 1 ad) fun a1 => fnT z rm h0 h1 x i1 i0 (a.getD 0 0) (a1.getD 0 0) Nx) (fnT z rm h0 h1 x i1 i0 (a.getD 0 0) 0 Nx)

/-- The sum of a table's first `n` words. -/
def cuH (H : Nat → Nat) (n : Nat) : Nat := ((List.range n).map H).sum
theorem cuH_zero (H : Nat → Nat) : cuH H 0 = 0 := rfl
theorem cuH_succ (H : Nat → Nat) (n : Nat) : cuH H (n + 1) = cuH H n + H n := by unfold cuH; rw [List.range_succ, List.map_append, List.sum_append]; simp
theorem cuH_mono (H : Nat → Nat) {a b : Nat} (h : a ≤ b) : cuH H a ≤ cuH H b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [cuH_succ]; omega

/-- The lanes' conditions of the text's scans. -/
def LnC (v1 v2 v3 v4 v5 : Nat → Nat) : Prop := ∀ q < 1024, v1 q = ind (q % 32 < 1) ∧ v2 q = ind (q % 32 < 2) ∧ v3 q = ind (q % 32 < 4) ∧ v4 q = ind (q % 32 < 8) ∧ v5 q = ind (q % 32 < 16)

/-- What a block may do with its own words from 384 to 528, and that it may read the table from `o` on. -/
structure Fr2 (c o : Nat) (rd O : Loc → Prop) : Prop where
  own : ∀ i, 384 ≤ i → i < 528 → O (sr c i) ∧ rd (sr c i)
  tab : ∀ t < 2048, ∀ l ∈ wd c (o + 4 * t), rd l
  lo : 528 ≤ o
  hi : o + 8192 ≤ 156416
  al : o % 8 = 0
theorem Fr2.wd {c o : Nat} {rd O : Loc → Prop} (F : Fr2 c o rd O) {i : Nat} (h1 : 384 ≤ i) (h2 : i + 4 ≤ 528) : ∀ l ∈ wd c i, O l ∧ rd l := fun l hl => by
  obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl; exact F.own _ (by omega) (by omega)
/-- Outside the words from 384 to 528 nothing has changed. -/
def Off2 (c : Nat) (M M' : Mem) : Prop := ∀ l, (∀ i, 384 ≤ i → i < 528 → l ≠ sr c i) → M' l = M l
theorem Off2.trans {c : Nat} {M M' M'' : Mem} (h : Off2 c M M') (h' : Off2 c M' M'') : Off2 c M M'' := fun l hl => (h' l hl).trans (h l hl)
theorem Off2.keep {c i v : Nat} {M M' : Mem} (h : Off2 c M M') (hi : i + 4 ≤ 384 ∨ 528 ≤ i) (hv : Holds4 M c i v) : Holds4 M' c i v := fun j hj => by
  rw [h _ fun i' h1 h2 e => by have := sr_inj e; omega]; exact hv j hj

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r : Nat}
  {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {o : Nat} {H : Nat → Nat} {M : Mem} {Ts : Nat → Tree} {s1 s2 s3 s4 s5 n B b : Nat} {v1 v2 v3 v4 v5 v6 ad ad' : Nat → Nat}
include h hρ

/-- **The warps' sums.** -/
theorem pre2k {Nx : Nat → Nat → Nat → Nat → Tree} {site : Nat} (hr : r < 8) (F : Fr2 (blk h hρ r) o rd O) (hpl : ∀ l, O l → (M l).plain) (hs : cuH H 2048 ≤ 2 ^ 20) (hH : ∀ t < 2048, Holds4 M (blk h hρ r) (o + 4 * t) (H t))
    (hv : LnC v1 v2 v3 v4 v5) (hv6 : ∀ q < 1024, v6 q = ind (¬q % 32 = 31)) (ha : ∀ q < 1024, ad q = win k (tb h hρ r q) + (1280 + (o + 4 * (2 * q)))) (ha' : ∀ q < 1024, ad' q = win k (tb h hρ r q) + (1280 + (400 + 4 * (q / 32))))
    (hT : ∀ q < 1024, Ts q = pfT s1 s2 s3 s4 s5 (q % 32) (v1 q) (v2 q) (v3 q) (v4 q) (v5 q) (v6 q) (ad q) (ad' q) (Nx q)) (hNx : ∀ q < 1024, ∀ a0 a1 x, ∃ K, Nx q a0 a1 x = .act (.bar site) K)
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → Off2 (blk h hρ r) M M' → (∀ w < 32, Holds4 M' (blk h hρ r) (400 + 4 * w) (cuH H (64 * w + 64) - cuH H (64 * w))) →
      (∀ q < 1024, Ts q = (Nx q (H (2 * q)) (H (2 * q + 1)) (cuH H (2 * q + 2) - cuH H (64 * (q / 32)))).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin (n + 1) b M Ts := by
  let S (q : Nat) : Nat := cuH H (2 * q + 2) - cuH H (64 * (q / 32))
  let Te (q : Nat) : Tree := Nx q (H (2 * q)) (H (2 * q + 1)) (S q)
  let lg (q : Nat) : List Eff := if q % 32 = 31 then [.put (wd (blk h hρ r) (400 + 4 * (q / 32))) (S q)] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q % 32 = 31 ∧ e = .put (wd (blk h hρ r) (400 + 4 * (q / 32))) (S q) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hcu {m : Nat} (hm : m ≤ 2048) : cuH H m ≤ 2 ^ 20 := (cuH_mono H hm).trans hs
  have hS {q : Nat} (hq : q < 1024) : S q < 2 ^ 32 := by have := hcu (show 2 * q + 2 ≤ 2048 by omega); simp only [S]; omega
  have hNe {q a0 a1 x : Nat} (hq : q < 1024) : (Nx q a0 a1 x).rests ∧ (Nx q a0 a1 x).halts := by obtain ⟨K, e⟩ := hNx q hq a0 a1 x; rw [e]; exact ⟨rfl, rfl⟩
  have hNf {q a0 a1 x : Nat} (hq : q < 1024) {M1 : Mem} {I1 R A : Loc → Prop} {r0 : Nat} : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r0 (Nx q a0 a1 x) := by obtain ⟨K, e⟩ := hNx q hq a0 a1 x; rw [e]; exact .inl rfl
  have hlo := F.lo; have hhi := F.hi; have hal := F.al
  refine Cta.phase (B := B + 9) (R := fun q l => q % 32 = 31 ∧ l ∈ wd (blk h hρ r) (400 + 4 * (q / 32))) (A := fun _ => False) (fun q es T => q < 1024 ∧ es = lg q ∧ T = Te q) hpl (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl' hs' hO hput htick => ?_
  · rw [hT q hq, hv6 q hq, ha' q hq]
    refine .inr (.inl ⟨trivial, fun a _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.br' (fun hb => ?_) fun _ => hNf hq⟩)
    have hb := not_not.1 (ind_eq.1 hb)
    refine .inr (.inl ⟨st_intoR h hρ (o := 400 + 4 * (q / 32)) rfl (by simp; omega) (by simp) (by simp) fun i hi l hl => ⟨hb, ?_⟩, fun _ _ => hNf hq⟩)
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hm {q : Nat} (hq : q < 32) : (32 * w + q) % 32 = q := by omega
    let X (q : Nat) : Nat := H (2 * q) + H (2 * q + 1)
    let Dm (m : Nat) : Nat := cuH H (2 * min m 1024)
    refine .run (n := B + 8) (fun q es T => es = [] ∧ T = sc s1 1 q (v1 (32 * w + q)) (X (32 * w + q)) fun x => sc s2 2 q (v2 (32 * w + q)) x fun x => sc s3 4 q (v3 (32 * w + q)) x fun x => sc s4 8 q (v4 (32 * w + q)) x fun x => sc s5 16 q (v5 (32 * w + q)) x fun x =>
        br (v6 (32 * w + q)) (.act (.st (.sp .shared) 4 (ad' (32 * w + q)) [x]) fun _ => Nx (32 * w + q) (H (2 * (32 * w + q))) (H (2 * (32 * w + q) + 1)) x) (Nx (32 * w + q) (H (2 * (32 * w + q))) (H (2 * (32 * w + q) + 1)) x)) (fun q hq => ?_) fun es Ts' hP => ?_
    · have hq1 := hq0 hq
      have hmq := hm hq
      rw [hT _ hq1, hmq]
      generalize 32 * w + q = q' at *
      have hx (i : Nat) (hi : i < 2) : H (2 * q' + i) ≤ 2 ^ 20 := by have := hcu (show 2 * q' + i + 1 ≤ 2048 by omega); rw [cuH_succ] at this; omega
      refine Lw.ldR h hρ (n := B + 7) (o := o + 4 * (2 * q')) (m := 2) (x := fun i => H (2 * q' + i)) (ha q' hq1) (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by have := hx i hi; omega⟩) (fun i hi l hl => ⟨⟨?_, (fun h => by cases h), id, by simp, fun t' ht' _ hr' => ?_⟩, by simp⟩) ?_
      · rw [show o + 4 * (2 * q') + 4 * i = o + 4 * (2 * q' + i) by omega]; exact hH _ (by omega)
      · exact F.tab (2 * q' + i) (by omega) l (by rwa [show o + 4 * (2 * q' + i) = o + 4 * (2 * q') + 4 * i by omega])
      · exact wd_disj (o := o + 4 * (2 * q') + 4 * i) (o' := 400 + 4 * (t' / 32)) (by omega) l hl hr'.2
      · refine .stop ⟨rfl, ?_⟩ rfl
        have h0 : H (2 * q') ≤ 2 ^ 20 := hx 0 (by omega)
        have := hx 1 (by omega)
        simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
        rw [show AluOp.apply (.add 32) [H (2 * q' + 1), H (2 * q')] = X q' by rw [a_add]; simp only [X]; omega]
    · refine Ww.scan5 (n := B + 3) (D := Dm) (x0 := fun q => X (32 * w + q)) (v1 := fun q => v1 (32 * w + q)) (v2 := fun q => v2 (32 * w + q)) (v3 := fun q => v3 (32 * w + q)) (v4 := fun q => v4 (32 * w + q)) (v5 := fun q => v5 (32 * w + q))
        (fun a b hab => cuH_mono H (by omega)) (fun m => by have := hcu (show 2 * min m 1024 ≤ 2048 by omega); simp only [Dm]; omega) (fun q hq => (hP q hq).2) (fun q hq => ?_) (fun q hq => ?_) fun T5 h5 => ?_
      · have := hq0 hq
        simp only [X, Dm]
        rw [show min (32 * w + q + 1) 1024 = 32 * w + q + 1 by omega, show min (32 * w + q) 1024 = 32 * w + q by omega, show 2 * (32 * w + q + 1) = 2 * (32 * w + q) + 1 + 1 by omega, cuH_succ, cuH_succ]; omega
      · have := hv (32 * w + q) (hq0 hq); rwa [hm hq] at this
      refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = lg q ∧ T = Te q) (n := B + 2) (fun q hq => ?_) fun q es T hT => by rw [hT.2.2]; exact (hNe hT.1).2
      have hq1 := hq0 hq
      have e : Dm (32 * w + q + 1) - Dm (32 * w) = S (32 * w + q) := by
        simp only [Dm, S]
        rw [show min (32 * w + q + 1) 1024 = 32 * w + q + 1 by omega, show min (32 * w) 1024 = 32 * w by omega, show (32 * w + q) / 32 = w by omega, show 2 * (32 * w + q + 1) = 2 * (32 * w + q) + 2 by omega, show 2 * (32 * w) = 64 * w by omega]
      rw [h5 q hq, e, (hP q hq).1]
      generalize 32 * w + q = q' at *
      rw [hv6 q' hq1]
      refine Lw.br' (fun hb => ?_) fun hb => ?_
      · have hb := not_not.1 (ind_eq.1 hb)
        refine Lw.stR h hρ (n := B + 1) (o := 400 + 4 * (q' / 32)) (ha' q' hq1) (by simp; omega) (by simp) (by simp) (.stop ⟨hq1, ?_, rfl⟩ (hNe hq1).1)
        simp only [lg]; rw [ite_eq_left hb]
        simp [Nat.mod_eq_of_lt (hS hq1)]; exact hS hq1
      · have hb := ind_ne.1 hb
        exact .stop ⟨hq1, by simp only [lg]; rw [ite_eq_right hb], rfl⟩ (hNe hq1).1
  · rw [hP.2.1]; intro e he
    obtain ⟨_, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => (F.wd (by omega) (by omega) l hl).1⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).2.1] at hx; rw [(hP q' hq').2.1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine .inr ⟨⟨site, fun q hq => by rw [(hP q hq).2.2]; exact hNx q hq _ _ _⟩, fun Ts'' hT'' => next M' Ts'' hpl' (fun l hl => hs' l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun w hw j hj => ?_) fun q hq => by rw [hT'' q hq, (hP q hq).2.2]⟩
    · rw [(hP q hq).2.1] at hx
      obtain ⟨_, rfl⟩ := mem hx
      obtain ⟨j, hj, e⟩ := wd_mem.1 hl'; exact hl _ (by omega) (by omega) e
    · have := hput (32 * w + 31) (by omega) (wd (blk h hρ r) (400 + 4 * w)) (S (32 * w + 31)) (by rw [(hP _ (by omega)).2.1]; simp only [lg]; rw [ite_eq_left (by omega), show (32 * w + 31) / 32 = w by omega]; exact .head _) j (sr (blk h hρ r) (400 + 4 * w + j)) (by simp [wd, hj])
      simp only [S] at this
      rwa [show (32 * w + 31) / 32 = w by omega, show 2 * (32 * w + 31) + 2 = 64 * w + 64 by omega] at this

/-- **The first warp's sums of the warps' sums.** -/
theorem pre2k0 {Nx : Nat → Tree} {site : Nat} (hr : r < 8) (F : Fr2 (blk h hρ r) o rd O) (hpl : ∀ l, O l → (M l).plain) (hs : cuH H 2048 ≤ 2 ^ 20) (hW : ∀ w < 32, Holds4 M (blk h hρ r) (400 + 4 * w) (cuH H (64 * w + 64) - cuH H (64 * w)))
    (hv : LnC v1 v2 v3 v4 v5) (hv6 : ∀ q < 1024, v6 q = ind (¬q / 32 = 0)) (ha : ∀ q < 1024, ad q = win k (tb h hρ r q) + (1280 + (400 + 4 * (q % 32))))
    (hT : ∀ q < 1024, Ts q = w0T s1 s2 s3 s4 s5 (q % 32) (v1 q) (v2 q) (v3 q) (v4 q) (v5 q) (v6 q) (ad q) (Nx q)) (hNx : ∀ q < 1024, ∃ K, Nx q = .act (.bar site) K)
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → Off2 (blk h hρ r) M M' → (∀ w < 32, Holds4 M' (blk h hρ r) (400 + 4 * w) (cuH H (64 * w + 64))) →
      (∀ q < 1024, Ts q = (Nx q).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin (n + 1) b M Ts := by
  let lg (q : Nat) : List Eff := if q < 32 then [.put (wd (blk h hρ r) (400 + 4 * q)) (cuH H (64 * q + 64))] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q < 32 ∧ e = .put (wd (blk h hρ r) (400 + 4 * q)) (cuH H (64 * q + 64)) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hcu {m : Nat} (hm : m ≤ 2048) : cuH H m ≤ 2 ^ 20 := (cuH_mono H hm).trans hs
  have hNe {q : Nat} (hq : q < 1024) : (Nx q).rests ∧ (Nx q).halts := by obtain ⟨K, e⟩ := hNx q hq; rw [e]; exact ⟨rfl, rfl⟩
  have hNf {q : Nat} (hq : q < 1024) {M1 : Mem} {I1 R A : Loc → Prop} {r0 : Nat} : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r0 (Nx q) := by obtain ⟨K, e⟩ := hNx q hq; rw [e]; exact .inl rfl
  refine Cta.phase (B := B + 9) (R := fun q l => q < 32 ∧ l ∈ wd (blk h hρ r) (400 + 4 * q)) (A := fun _ => False) (fun q es T => q < 1024 ∧ es = lg q ∧ T = Nx q) hpl (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl' hs' hO hput htick => ?_
  · rw [hT q hq, hv6 q hq, ha q hq]
    refine Free.br' (fun hb => ?_) fun _ => hNf hq
    have hb := not_not.1 (ind_eq.1 hb)
    refine .inr (.inl ⟨trivial, fun a _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => .inr (.inl ⟨st_intoR h hρ (o := 400 + 4 * (q % 32)) rfl (by simp; omega) (by simp) (by simp) fun i hi l hl => ⟨by omega, ?_⟩, fun _ _ => hNf hq⟩)⟩)
    obtain rfl : i = 0 := by simpa using hi
    rwa [show q % 32 = q by omega] at hl
  · by_cases hw0 : w = 0
    swap
    · refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = lg q ∧ T = Nx q) (n := B + 8) (fun q hq => ?_) fun q es T hT => by rw [hT.2.2]; exact (hNe hT.1).2
      have hq1 : 32 * w + q < 1024 := by omega
      beta_reduce
      rw [hT _ hq1, hv6 _ hq1]
      unfold w0T
      rw [br_yes (by omega)]
      exact .stop ⟨hq1, by simp only [lg]; rw [ite_eq_right (by omega)], rfl⟩ (hNe hq1).1
    subst hw0
    let Dm (m : Nat) : Nat := cuH H (64 * min m 32)
    refine .run (n := B + 8) (fun q es T => es = [] ∧ (q < 32 → T = sc s1 1 q (v1 q) (cuH H (64 * q + 64) - cuH H (64 * q)) fun x => sc s2 2 q (v2 q) x fun x => sc s3 4 q (v3 q) x fun x => sc s4 8 q (v4 q) x fun x => sc s5 16 q (v5 q) x fun x =>
        .act (.st (.sp .shared) 4 (ad q) [x]) fun _ => Nx q)) (fun q hq => ?_) fun es Ts' hP => ?_
    · have hq1 : q < 1024 := by omega
      beta_reduce
      rw [Nat.mul_zero, Nat.zero_add, hT _ hq1, hv6 _ hq1]
      unfold w0T
      rw [br_not (by omega), show q % 32 = q by omega]
      have hc1 := hcu (show 64 * q + 64 ≤ 2048 by omega)
      refine Lw.ldR h hρ (n := B + 7) (o := 400 + 4 * q) (m := 1) (x := fun _ => cuH H (64 * q + 64) - cuH H (64 * q)) (by have := ha q hq1; rwa [show q % 32 = q by omega] at this) (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ⟨⟨?_, (fun h => by cases h), id, by simp, fun t' ht' hne hr' => ?_⟩, by simp⟩) ?_
      · obtain rfl : i = 0 := by omega
        exact hW q hq
      · exact (F.wd (i := 400 + 4 * q + 4 * i) (by omega) (by omega) l hl).2
      · exact wd_disj (o := 400 + 4 * q + 4 * i) (o' := 400 + 4 * t') (by omega) l hl hr'.2
      · exact .stop ⟨rfl, fun _ => rfl⟩ rfl
    · refine Ww.scan5 (n := B + 3) (w := 0) (D := Dm) (x0 := fun q => cuH H (64 * q + 64) - cuH H (64 * q)) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (K := fun q x => .act (.st (.sp .shared) 4 (ad q) [x]) fun _ => Nx q)
        (fun a b hab => cuH_mono H (by omega)) (fun m => by have := hcu (show 64 * min m 32 ≤ 2048 by omega); simp only [Dm]; omega) (fun q hq => by have := (hP q hq).2; rw [Nat.mul_zero, Nat.zero_add] at this ⊢; exact this hq) (fun q hq => ?_) (fun q hq => ?_) fun T5 h5 => ?_
      · simp only [Dm]
        rw [show min (32 * 0 + q + 1) 32 = q + 1 by omega, show min (32 * 0 + q) 32 = q by omega, Nat.mul_succ]
      · have := hv q (by omega); rwa [show q % 32 = q by omega] at this
      refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = lg q ∧ T = Nx q) (n := B + 2) (fun q hq => ?_) fun q es T hT => by rw [hT.2.2]; exact (hNe hT.1).2
      have hq1 : q < 1024 := by omega
      have e : Dm (32 * 0 + q + 1) - Dm (32 * 0) = cuH H (64 * q + 64) := by
        simp only [Dm]
        rw [show min (32 * 0 + q + 1) 32 = q + 1 by omega, show min (32 * 0) 32 = 0 by omega, Nat.mul_zero, cuH_zero, Nat.mul_succ]; rfl
      rw [h5 q hq, e, (hP q hq).1, Nat.mul_zero, Nat.zero_add]
      have hc1 := hcu (show 64 * q + 64 ≤ 2048 by omega)
      refine Lw.stR h hρ (n := B + 1) (o := 400 + 4 * q) (by have := ha q hq1; rwa [show q % 32 = q by omega] at this) (by simp; omega) (by simp) (by simp) (.stop ⟨hq1, ?_, rfl⟩ (hNe hq1).1)
      simp only [lg]; rw [ite_eq_left hq]
      simp [Nat.mod_eq_of_lt (show cuH H (64 * q + 64) < 2 ^ 32 by omega)]; omega
  · rw [hP.2.1]; intro e he
    obtain ⟨_, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => (F.wd (by omega) (by omega) l hl).1⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).2.1] at hx; rw [(hP q' hq').2.1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine .inr ⟨⟨site, fun q hq => by rw [(hP q hq).2.2]; exact hNx q hq⟩, fun Ts'' hT'' => next M' Ts'' hpl' (fun l hl => hs' l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun w hw j hj => ?_) fun q hq => by rw [hT'' q hq, (hP q hq).2.2]⟩
    · rw [(hP q hq).2.1] at hx
      obtain ⟨_, rfl⟩ := mem hx
      obtain ⟨j, hj, e⟩ := wd_mem.1 hl'; exact hl _ (by omega) (by omega) e
    · exact hput w (by omega) (wd (blk h hρ r) (400 + 4 * w)) (cuH H (64 * w + 64)) (by rw [(hP _ (by omega)).2.1]; simp only [lg]; rw [ite_eq_left (by omega)]; exact .head _) j (sr (blk h hρ r) (400 + 4 * w + j)) (by simp [wd, hj])

/-- What the finder leaves: the bin `x`, how many lie above, how many in it. -/
structure Mg2 (c : Nat) (H : Nat → Nat) (x : Nat) (M : Mem) : Prop where
  w0 : Holds4 M c 384 x
  w1 : Holds4 M c 388 (cuH H 2048 - cuH H (x + 1))
  w2 : Holds4 M c 392 (H x)
  w3 : Holds4 M c 396 0

set_option maxHeartbeats 1000000 in
/-- **The bin at the margin.** -/
theorem mgn2k {Nx : Nat → Tree} {site x rm : Nat} {i1 i0 : Nat → Nat} (hr : r < 8) (F : Fr2 (blk h hρ r) o rd O) (hpl : ∀ l, O l → (M l).plain) (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hx : x < 2048) (hb : IsBin (cuH H) rm x) (hW : ∀ w < 32, Holds4 M (blk h hρ r) (400 + 4 * w) (cuH H (64 * w + 64)))
    (hv6 : ∀ q < 1024, v6 q = ind (q / 32 = 0)) (ha : ∀ q < 1024, 32 ≤ q → ad q = win k (tb h hρ r q) + (1280 + (396 + 4 * (q / 32)))) (hi : ∀ q < 1024, i1 q = 2 * q + 1 ∧ i0 q = 2 * q)
    (hT : ∀ q < 1024, Ts q = mgT (win k (tb h hρ r q)) (v6 q) (ad q) rm (H (2 * q)) (H (2 * q + 1)) (cuH H (2 * q + 2) - cuH H (64 * (q / 32))) (i1 q) (i0 q) (Nx q)) (hNx : ∀ q < 1024, ∃ K, Nx q = .act (.bar site) K)
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → Off2 (blk h hρ r) M M' → Mg2 (blk h hρ r) H x M' → (∀ q < 1024, Ts q = (Nx q).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 4) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 4) Fin (n + 1) b M Ts := by
  let vF (i : Nat) : Nat := if i = 0 then x else if i = 1 then cuH H 2048 - cuH H (x + 1) else if i = 2 then H x else 0
  let lg (q : Nat) : List Eff := if q = x / 2 then (List.range 4).map fun i => .put (wd (blk h hρ r) (384 + 4 * i)) (vF i) else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = x / 2 ∧ ∃ i < 4, e = .put (wd (blk h hρ r) (384 + 4 * i)) (vF i) := by
    simp only [lg] at he; split at he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he; exact ⟨‹_›, i, List.mem_range.1 hi, rfl⟩
    · cases he
  have hcu {m : Nat} (hm : m ≤ 2048) : cuH H m ≤ cuH H 2048 := cuH_mono H hm
  have hNe {q : Nat} (hq : q < 1024) : (Nx q).rests ∧ (Nx q).halts := by obtain ⟨K, e⟩ := hNx q hq; rw [e]; exact ⟨rfl, rfl⟩
  have hNf {q : Nat} (hq : q < 1024) {M1 : Mem} {I1 R A : Loc → Prop} {r0 : Nat} : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r0 (Nx q) := by obtain ⟨K, e⟩ := hNx q hq; rw [e]; exact .inl rfl
  refine Cta.phase (B := B + 4) (R := fun _ l => ∃ i < 4, l ∈ wd (blk h hρ r) (384 + 4 * i)) (A := fun _ => False) (fun q es T => q < 1024 ∧ es = lg q ∧ T = Nx q) hpl (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl' hs' hO hput htick => ?_
  · rw [hT q hq]
    have hst {a b c e : Nat} : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => ∃ i < 4, l ∈ wd (blk h hρ r) (384 + 4 * i)) (fun _ => False) [] (0 + 1024 * 0) 0 (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1664) [a, b, c, e]) fun _ => Nx q) :=
      .inr (.inl ⟨st_intoR h hρ (o := 384) (by omega) (by simp) (by simp) (by simp) fun i hi l hl => ⟨i, hi, hl⟩, fun _ _ => hNf hq⟩)
    have hfn {T y : Nat} : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => ∃ i < 4, l ∈ wd (blk h hρ r) (384 + 4 * i)) (fun _ => False) [] (0 + 1024 * 0) 0 (fnT (win k (tb h hρ r q)) rm (H (2 * q)) (H (2 * q + 1)) (cuH H (2 * q + 2) - cuH H (64 * (q / 32))) (i1 q) (i0 q) T y (Nx q)) :=
      Free.br' (fun _ => hst) fun _ => Free.br' (fun _ => hst) fun _ => hNf hq
    exact .inr (.inl ⟨trivial, fun a _ => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => hfn⟩)) fun _ => hfn⟩)
  · refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = lg q ∧ T = Nx q) (n := B + 3) (fun q hq => ?_) fun q es T hT => by rw [hT.2.2]; exact (hNe hT.1).2
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    beta_reduce
    rw [hT _ hq1, hv6 _ hq1]
    have hrdw {i : Nat} (h1 : 400 ≤ i) (h2 : i + 4 ≤ 528) : ∀ l ∈ wd (blk h hρ r) i, rd l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q' → ¬∃ i < 4, l ∈ wd (blk h hρ r) (384 + 4 * i) := fun l hl =>
      ⟨(F.wd (by omega) h2 l hl).2, (fun h => by cases h), id, by simp, fun _ _ _ ⟨i', hi', hl'⟩ => wd_disj (o := i) (o' := 384 + 4 * i') (by omega) l hl hl'⟩
    have hfin : Lw (eb h hρ r) M (fun t l => rd l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 4, l ∈ wd (blk h hρ r) (384 + 4 * i)) q' (fun es T => q' < 1024 ∧ es = lg q' ∧ T = Nx q') (B + 1) []
        (fnT (win k (tb h hρ r q')) rm (H (2 * q')) (H (2 * q' + 1)) (cuH H (2 * q' + 2) - cuH H (64 * (q' / 32))) (i1 q') (i0 q') (cuH H 2048) (cuH H (64 * (q' / 32))) (Nx q')) := by
      have c0 := cuH_mono H (show 64 * (q' / 32) ≤ 2 * q' + 2 by omega)
      have c1 := hcu (show 2 * q' + 2 ≤ 2048 by omega)
      have c2 : cuH H (2 * q' + 2) = cuH H (2 * q') + H (2 * q') + H (2 * q' + 1) := by rw [cuH_succ, cuH_succ]
      have e0 : AluOp.apply (.add 32) [cuH H (2 * q' + 2) - cuH H (64 * (q' / 32)), cuH H (64 * (q' / 32))] = cuH H (2 * q' + 2) := by rw [a_add]; omega
      have e1 : AluOp.apply (.sub 32) [cuH H 2048, cuH H (2 * q' + 2)] = cuH H 2048 - cuH H (2 * q' + 2) := sb_eq c1 (by omega)
      have e2 : AluOp.apply (.add 32) [cuH H 2048 - cuH H (2 * q' + 2), H (2 * q' + 1)] = cuH H 2048 - cuH H (2 * q' + 1) := by rw [a_add, cuH_succ H (2 * q')]; omega
      have e3 : AluOp.apply (.add 32) [cuH H 2048 - cuH H (2 * q' + 1), H (2 * q')] = cuH H 2048 - cuH H (2 * q') := by rw [a_add, cuH_succ H (2 * q')]; omega
      have u {y : Nat} (hy : IsBin (cuH H) rm y) : y = x := bin_unique (fun a b hab => cuH_mono H hab) hy hb
      have cs1 := cuH_succ H (2 * q')
      unfold fnT
      dsimp only
      rw [e0, e1, e2, e3, (hi q' hq1).1, (hi q' hq1).2, a_geu, a_ltu, ind_or, a_geu, a_ltu, ind_or]
      have hput {y a c : Nat} (hyx : y = x) (hq : q' = x / 2) (ha : a = cuH H 2048 - cuH H (y + 1)) (hc : c = H y) (hal : a < 2 ^ 32) (hcl : c < 2 ^ 32) : Lw (eb h hρ r) M (fun t l => rd l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 4, l ∈ wd (blk h hρ r) (384 + 4 * i)) q' (fun es T => q' < 1024 ∧ es = lg q' ∧ T = Nx q') (B + 1) []
          (.act (.st (.sp .shared) 4 (win k (tb h hρ r q') + 1664) [y, a, c, 0]) fun _ => Nx q') := by
        subst hyx
        refine Lw.stR h hρ (n := B) (o := 384) (by omega) (by simp) (by simp) (by simp) (.stop ⟨hq1, ?_, rfl⟩ (hNe hq1).1)
        simp only [lg]; rw [ite_eq_left hq]
        simp only [show ([y, a, c, 0] : List Nat).length = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.nil_append]
        simp [vF, ← ha, ← hc, Nat.mod_eq_of_lt hal, Nat.mod_eq_of_lt hcl]; omega
      refine Lw.br' (fun hc => ?_) fun hc => Lw.br' (fun hc' => ?_) fun hc' => ?_
      · have hc := ind_eq.1 hc
        have hbn : IsBin (cuH H) rm (2 * q' + 1) := by unfold IsBin; rw [show 2 * q' + 1 + 1 = 2 * q' + 2 from rfl]; omega
        have := u hbn
        exact hput this (by omega) rfl rfl (by omega) (by omega)
      · have hc' := ind_eq.1 hc'
        have hbn : IsBin (cuH H) rm (2 * q') := by unfold IsBin; omega
        have := u hbn
        exact hput this (by omega) rfl rfl (by omega) (by omega)
      · have hc := ind_ne.1 hc; have hc' := ind_ne.1 hc'
        refine .stop ⟨hq1, ?_, rfl⟩ (hNe hq1).1
        simp only [lg]; rw [ite_eq_right]
        intro e
        unfold IsBin at hb
        obtain h2 | h2 : x = 2 * q' ∨ x = 2 * q' + 1 := by omega
        · subst h2; omega
        · subst h2; rw [show 2 * q' + 1 + 1 = 2 * q' + 2 from rfl] at hb; omega
    have c1 := hcu (show 64 * (q' / 32) ≤ 2048 by omega)
    refine Lw.ldR h hρ (n := B + 2) (o := 400 + 4 * 31) (m := 1) (x := fun _ => cuH H 2048) (by omega) (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ⟨hrdw (by omega) (by omega) l hl, by simp⟩) ?_
    · obtain rfl : i = 0 := by omega
      exact hW 31 (by omega)
    rw [show (List.range 1).map (fun _ => cuH H 2048) = [cuH H 2048] from rfl, List.getD_cons_zero]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      refine Lw.ldR h hρ (n := B + 1) (o := 400 + 4 * (q' / 32 - 1)) (m := 1) (x := fun _ => cuH H (64 * (q' / 32))) (by rw [ha q' hq1 (by omega)]; omega) (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ⟨hrdw (by omega) (by omega) l hl, by simp⟩) hfin
      obtain rfl : i = 0 := by omega
      have := hW (q' / 32 - 1) (by omega)
      rwa [show 64 * (q' / 32 - 1) + 64 = 64 * (q' / 32) by omega] at this
    · have hc := ind_ne.1 hc
      rw [hc, Nat.mul_zero, cuH_zero] at hfin
      rw [hc, Nat.mul_zero, cuH_zero]
      exact hfin.mono (by omega)
  · rw [hP.2.1]; intro e he
    obtain ⟨_, i, hi, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => (F.wd (by omega) (by omega) l hl).1⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).2.1] at hx; rw [(hP q' hq').2.1] at hy
      obtain ⟨_, i, hi, rfl⟩ := mem hx; obtain ⟨_, i', hi', rfl⟩ := mem hy
      by_cases he : i = i'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · have get (i : Nat) (hi : i < 4) : Holds4 M' (blk h hρ r) (384 + 4 * i) (vF i) := fun j hj => hput (x / 2) (by omega) (wd (blk h hρ r) (384 + 4 * i)) (vF i) (by rw [(hP _ (by omega)).2.1]; simp only [lg, ite_true]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) j (sr (blk h hρ r) (384 + 4 * i + j)) (by simp [wd, hj])
    refine .inr ⟨⟨site, fun q hq => by rw [(hP q hq).2.2]; exact hNx q hq⟩, fun Ts'' hT'' => next M' Ts'' hpl' (fun l hl => hs' l fun ⟨q, hq, x, hx, hl'⟩ => ?_) ⟨get 0 (by omega), get 1 (by omega), get 2 (by omega), get 3 (by omega)⟩ fun q hq => by rw [hT'' q hq, (hP q hq).2.2]⟩
    rw [(hP q hq).2.1] at hx
    obtain ⟨_, i, hi, rfl⟩ := mem hx
    obtain ⟨j, hj, e⟩ := wd_mem.1 hl'; exact hl _ (by omega) (by omega) e
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.mgn2k
