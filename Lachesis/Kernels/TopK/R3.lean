import Kernels.TopK.R2

/-! # RESCAN1's counts for a bin that is not probed: the block's part of the row's scores, from the global memory -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable {t : Thread k} {c : RsP}
/-- A round's digit: its place, its mask, the mask of the digits above. -/
def shG (i : Nat) : Nat := AluOp.selp.apply [21, AluOp.selp.apply [10, 0, AluOp.apply (.setp .eq 32 false) [i, 1]], AluOp.apply (.setp .eq 32 false) [i, 0]]
def msG (i : Nat) : Nat := AluOp.selp.apply [2047, 1023, AluOp.apply (.setp .lt 32 false) [i, 2]]
def mkG (i : Nat) : Nat := AluOp.selp.apply [0, AluOp.selp.apply [4292870144, 4294966272, AluOp.apply (.setp .eq 32 false) [i, 1]], AluOp.apply (.setp .eq 32 false) [i, 0]]
/-- What the text reckons of the part's length `n` and the thread's number. -/
def m4e (n : Nat) : Nat := ((AluOp.and 32).apply [n, 4294967292])
def r45e (t : Thread k) (n : Nat) : Nat := (AluOp.add 32).apply [m4e n, v2938 k t]
def r50e (t : Thread k) (n : Nat) : Nat := (AluOp.sub 32).apply [(AluOp.add 32).apply [(AluOp.max 32 false).apply [(AluOp.add 32).apply [(AluOp.add 32).apply [m4e n, v2 k t], 1024], n], v2152 k t], m4e n]
def r53e (t : Thread k) (n : Nat) : Nat := (AluOp.and 32).apply [(AluOp.add 32).apply [(AluOp.shr 32 false).apply [r50e t n, 10], 1], 7]
def r54e (t : Thread k) (n : Nat) : Nat := (AluOp.and 32).apply [(AluOp.add 32).apply [(AluOp.shr 32 false).apply [r50e t n, 10], 1], 3]
def r27e (t : Thread k) (bs : Nat) : Nat := (AluOp.add 64).apply [bs, v56 k t]
/-- A turn: a score with the pivot's digits is counted by its next. -/
def glE (w mk p sh ms : Nat) (_ K : Nat) (X : Tree) : Tree := br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.and 32) [K, mk], p]) (.act (.atom (.alu (.add 32)) (dis 32 (AluOp.apply (.add 32) [w + 1280, AluOp.apply (.shl 32) [AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, sh], ms], 2]]) 528) 1) fun _ => X) X
/-- The trees of a round's loops, by their lines. -/
def gT98 (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 j : Nat) : Tree := rsA t c i p rm c1 c2 (T14198 (t := t) F (T12956 (t := t) F m)) (shG i) (msG i) (mkG i) j c.nl
def gT00 (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 m' j : Nat) : Tree := rsA t c i p rm c1 c2 (T14200 (t := t) F (T12956 (t := t) F m) m') (shG i) (msG i) (mkG i) j c.nl
def gT27 (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 : Nat) : Tree := rsA t c i p rm c1 c2 (T14327 (t := t) F (T12956 (t := t) F m)) (shG i) (msG i) (mkG i) c.nl
def gT91 (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 j : Nat) : Tree := rsA t c i p rm c1 c2 (T14491 (t := t) F (T12956 (t := t) F m)) (shG i) (msG i) (mkG i) j c.nl
def gT72 (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 j : Nat) : Tree := rsA t c i p rm c1 c2 (T14572 (t := t) F (T12956 (t := t) F m)) (shG i) (msG i) (mkG i) j c.nl
def gZ (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 : Nat) : Tree := rsA t c i p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl
def adG (bs j : Nat) : Nat := (AluOp.add 64).apply [bs, (AluOp.mulWide 32 false).apply [j, 2]]
/-- One vector's way at any address, two of its scores in each word. -/
def qdT (E : Nat → Nat → Tree → Tree) (a i : Nat) (X : Tree) : Tree := .act (.ld (.sp .global) 4 2 a) fun v =>
  E i (kx (AluOp.apply (.shl 32) [v.getD 0 0, 16])) (E (i + 1) (kx (AluOp.apply (.and 32) [v.getD 0 0, 4294901760])) (E (i + 2) (kx (AluOp.apply (.shl 32) [v.getD 1 0, 16])) (E (i + 3) (kx (AluOp.apply (.and 32) [v.getD 1 0, 4294901760])) X)))
/-- The round's loops from their beginning. -/
def glT (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 : Nat) : Tree := br (AluOp.apply (.setp .ge 32 false) [v54 k t, m4e c.n])
  (br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.and 32) [r45e t c.n, 4096], 0]) (qdT (glE (win k t) (mkG i) p (shG i) (msG i)) (dis 64 (r27e t c.bs) 0) 0 (gT98 t F m c i p rm c1 c2 (v76 k t)))
    (gT98 t F m c i p rm c1 c2 (v54 k t))) (gT27 t F m c i p rm c1 c2)
set_option maxRecDepth 100000 in
theorem T12969_gl (F m i p rm c1 c2 u : Nat) : ∃ X, rsA t c i p rm c1 c2 (T12969 (t := t) F (T12956 (t := t) F m)) (nz1 i) u c.nl = br (AluOp.apply (.not 1) [c.pb]) X (br u (glT t F m c i p rm c1 c2) (gZ t F m c i p rm c1 c2)) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
theorem gT98_eq (F m i p rm c1 c2 j : Nat) : gT98 t F m c i p rm c1 c2 j = br (AluOp.apply (.setp .lt 32 false) [r45e t c.n, 4096]) (gT00 t F m c i p rm c1 c2 F j) (gT27 t F m c i p rm c1 c2) := rfl
set_option maxRecDepth 100000 in
theorem gT00_eq (F m i p rm c1 c2 m' j : Nat) : gT00 t F m c i p rm c1 c2 (m' + 1) j = .tau (qdT (glE (win k t) (mkG i) p (shG i) (msG i)) (dis 64 (adG c.bs j) 0) 0 (qdT (glE (win k t) (mkG i) p (shG i) (msG i)) (dis 64 (adG c.bs j) 8192) 0
    (br (AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [j, 8192], m4e c.n]) (gT27 t F m c i p rm c1 c2) (gT00 t F m c i p rm c1 c2 m' (AluOp.apply (.add 32) [j, 8192]))))) := rfl
set_option maxRecDepth 100000 in
theorem gT27_eq (F m i p rm c1 c2 : Nat) : ∃ X, gT27 t F m c i p rm c1 c2 = br (AluOp.apply (.setp .ge 32 false) [AluOp.apply (.add 32) [m4e c.n, v2 k t], c.n]) (br (AluOp.apply (.setp .lt 32 false) [r50e t c.n, 7168]) X (gT91 t F m c i p rm c1 c2 (AluOp.apply (.add 32) [m4e c.n, v2 k t]))) (gZ t F m c i p rm c1 c2) := ⟨_, rfl⟩
set_option maxRecDepth 100000 in
theorem gT91_eq (F m i p rm c1 c2 j : Nat) : ∃ X, gT91 t F m c i p rm c1 c2 j = br (AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [r53e t c.n, 4294967295], 3]) X (gT72 t F m c i p rm c1 c2 j) := by
  unfold gT91 gT72 rsA T14491; exact ⟨_, rfl⟩
set_option maxRecDepth 100000 in
theorem gT72_eq (F m i p rm c1 c2 j : Nat) : ∃ X, gT72 t F m c i p rm c1 c2 j = br (AluOp.apply (.setp .eq 32 false) [r54e t c.n, 1]) X (.act (.ld (.sp .global) 2 1 (dis 64 (adG c.bs j) 0)) fun a => glE (win k t) (mkG i) p (shG i) (msG i) 0 (k16 (a.getD 0 0)) (gZ t F m c i p rm c1 c2)) := ⟨_, rfl⟩
end

/-! ## A thread's visits of the block's part, in fours, and the rest -/

/-- The first `j` of the vectors of thread `q`; all it visits. -/
def gvv (n q j : Nat) : List Nat := ((List.range j).filter fun e => 4 * q + 4096 * e < m4 n).flatMap fun e => [4 * q + 4096 * e, 4 * q + 4096 * e + 1, 4 * q + 4096 * e + 2, 4 * q + 4096 * e + 3]
def gvs (n q : Nat) : List Nat := gvv n q 16 ++ if m4 n + q < n then [m4 n + q] else []
theorem gvv_mem {n q j i : Nat} : i ∈ gvv n q j ↔ ∃ e < j, 4 * q + 4096 * e < m4 n ∧ ∃ r < 4, i = 4 * q + 4096 * e + r := by
  unfold gvv; simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, ⟨he, h1⟩, h2⟩; exact ⟨e, he, h1, i - (4 * q + 4096 * e), by omega, by omega⟩
  · rintro ⟨e, he, h1, r, hr, rfl⟩; exact ⟨e, ⟨he, h1⟩, by omega⟩
theorem gvv_step {n q j : Nat} (h1 : 4 * q + 4096 * j < m4 n) : gvv n q (j + 1) = gvv n q j ++ [4 * q + 4096 * j, 4 * q + 4096 * j + 1, 4 * q + 4096 * j + 2, 4 * q + 4096 * j + 3] := by
  unfold gvv; rw [List.range_succ, List.filter_append, List.flatMap_append, List.filter_cons_of_pos (by simpa using h1)]; simp
theorem gvv_end {n q j : Nat} (h1 : ¬4 * q + 4096 * j < m4 n) : ∀ m, gvv n q (j + m) = gvv n q j
  | 0 => rfl
  | m + 1 => by
    rw [← gvv_end h1 m]; unfold gvv
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.filter_cons_of_neg (by simp; omega)]; simp
theorem gvs_mem {n q i : Nat} (hn : n ≤ 65536) (hq : q < 1024) : i ∈ gvs n q ↔ i < n ∧ (if i < m4 n then i / 4 % 1024 = q else i - m4 n = q) := by
  unfold gvs
  rw [List.mem_append, gvv_mem]
  constructor
  · rintro (⟨e, he, h1, r, hr, rfl⟩ | h)
    · refine ⟨by omega, ?_⟩; rw [ite_eq_left (by omega)]; omega
    · split at h
      · rw [List.mem_singleton.1 h]; refine ⟨by omega, ?_⟩; rw [ite_eq_right (by omega)]; omega
      · cases h
  · rintro ⟨h1, h2⟩
    split at h2
    · exact .inl ⟨i / 4096, by omega, by omega, i % 4, by omega, by omega⟩
    · right; rw [ite_eq_left (by omega), List.mem_singleton]; omega
theorem gvs_cover {n : Nat} (hn : n ≤ 65536) : Cover n (gvs n) := by
  have nd (q : Nat) (hq : q < 1024) : (gvs n q).Nodup := by
    refine List.nodup_append.2 ⟨?_, by split <;> simp, fun a h1 b h2 e => ?_⟩
    · unfold gvv
      refine List.nodup_flatMap.2 ⟨fun e _ => by simp, ?_⟩
      refine (List.nodup_range.filter _).imp fun {a b} hab x h1 h2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2; omega
    · obtain ⟨e', he, h3, r, hr, rfl⟩ := gvv_mem.1 h1
      split at h2
      · rw [List.mem_singleton.1 h2] at e; omega
      · cases h2
  refine ⟨nd, (List.perm_ext_iff_of_nodup (List.nodup_flatMap.2 ⟨fun q hq => nd q (List.mem_range.1 hq), ?_⟩) List.nodup_range).2 fun i => ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab x h1 h2 => ?_) (List.nodup_range (n := 1024))
    have h1 := (gvs_mem hn (List.mem_range.1 ha)).1 h1; have h2 := (gvs_mem hn (List.mem_range.1 hb)).1 h2
    by_cases h : x < m4 n <;> simp only [h, ↓reduceIte] at h1 h2 <;> omega
  · rw [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨q, hq, h⟩; exact ((gvs_mem hn (List.mem_range.1 hq)).1 h).1
    · intro h
      by_cases h' : i < m4 n
      · exact ⟨i / 4 % 1024, List.mem_range.2 (by omega), (gvs_mem hn (by omega)).2 ⟨h, by rw [ite_eq_left h']⟩⟩
      · exact ⟨i - m4 n, List.mem_range.2 (by omega), (gvs_mem hn (by omega)).2 ⟨h, by rw [ite_eq_right h']⟩⟩

/-- `T` goes over `n` vectors, from the `j`-th on, to `Z`, in `s` steps of its own. -/
inductive Vc (E : Nat → Nat → Tree → Tree) (ad : Nat → Nat) (Z : Tree) : Nat → Nat → Nat → Tree → Prop
  | done {j} : Vc E ad Z 0 0 j Z
  | tau {s n j T} (h : Vc E ad Z s n j T) : Vc E ad Z (s + 1) n j (.tau T)
  | vec {s n j X} (h : Vc E ad Z s n (j + 1) X) : Vc E ad Z s (n + 1) j (qdT E (ad j) 0 X)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q : Nat}
include h hρ

theorem val_st {L i : Nat} (hr : r < 8) (hL : 16384 < L) (hi : i < ln L r) : val k d ρ L (st L r + i) = sco k d ρ (st L r + i) ∧ st L r + i < L := by
  have := ln_end (r := r) hr hL
  unfold val; rw [ite_eq_left (by omega)]; exact ⟨rfl, by omega⟩

/-- One vector, its four turns. -/
theorem Lw.qd {E : Nat → Nat → Tree → Tree} {g : Nat → Nat → List Eff} {L i a j0 c n0 : Nat} {es : List Eff} {X : Tree} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hoff : Off k g) (hes : ∀ e ∈ es, ∀ l ∈ e.locs, ¬Given k l)
    (hi : i + 3 < ln L r) (hi4 : i % 4 = 0) (ha : a = sbase k ρ + 2 * (TopK.st L r + i)) (hE : ∀ p < ln L r, ∀ n es j X, (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ g p x) X) → Lw (eb h hρ r) M rd q Q (n + c) es (E j (kp k d ρ L r p) X))
    (hX : ∀ x0 < 2 ^ 32, ∀ x1 < 2 ^ 32, ∀ x2 < 2 ^ 32, ∀ x3 < 2 ^ 32, Lw (eb h hρ r) M rd q Q n0 (es ++ g i x0 ++ g (i + 1) x1 ++ g (i + 2) x2 ++ g (i + 3) x3) X) :
    Lw (eb h hρ r) M rd q Q (n0 + (4 * c + 1)) es (qdT E a j0 X) := by
  have hs8 : TopK.st L r % 8 = 0 := by unfold TopK.st; omega
  have v (e : Nat) (he : e < 4) := val_st h hρ (d := d) (r := r) (i := i + e) hr hL2.1 (by omega)
  have w (e : Nat) (he : e < 4) : ek (sco k d ρ (TopK.st L r + i + e)) = kp k d ρ L r (i + e) := by unfold kp; rw [(v e he).1, Nat.add_assoc]
  have s0 := sco_lt k d ρ (TopK.st L r + i); have s1 := sco_lt k d ρ (TopK.st L r + i + 1); have s2 := sco_lt k d ρ (TopK.st L r + i + 2); have s3 := sco_lt k d ρ (TopK.st L r + i + 3)
  have hw3 := (v 3 (by omega)).2
  rw [show n0 + (4 * c + 1) = n0 + c + c + c + c + 1 by ring]
  refine Lw.sco4 h hρ (c := blk h hρ r) (i := TopK.st L r + i) hM (fun l hl => ⟨hrd l hl, fun e he hc => hes e he l hc hl⟩) (by omega) (by omega) ha ?_
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [sh_ek, hi_ek, sh_ek, hi_ek, show (sco k d ρ (TopK.st L r + i) + 65536 * sco k d ρ (TopK.st L r + i + 1)) % 65536 = sco k d ρ (TopK.st L r + i) by omega, show (sco k d ρ (TopK.st L r + i) + 65536 * sco k d ρ (TopK.st L r + i + 1)) / 65536 % 65536 = sco k d ρ (TopK.st L r + i + 1) by omega,
    show (sco k d ρ (TopK.st L r + i + 2) + 65536 * sco k d ρ (TopK.st L r + i + 3)) % 65536 = sco k d ρ (TopK.st L r + i + 2) by omega, show (sco k d ρ (TopK.st L r + i + 2) + 65536 * sco k d ρ (TopK.st L r + i + 3)) / 65536 % 65536 = sco k d ρ (TopK.st L r + i + 3) by omega, w 1 (by omega), w 2 (by omega), w 3 (by omega),
    show ek (sco k d ρ (TopK.st L r + i)) = kp k d ρ L r i from w 0 (by omega)]
  exact hE i (by omega) _ _ _ _ fun x0 h0 => hE (i + 1) (by omega) _ _ _ _ fun x1 h1 => hE (i + 2) (by omega) _ _ _ _ fun x2 h2 => hE (i + 3) (by omega) _ _ _ _ fun x3 h3 => hX x0 h0 x1 h1 x2 h2 x3 h3

/-- A thread's vectors, run. -/
theorem Vc.run {E : Nat → Nat → Tree → Tree} {g : Nat → Nat → List Eff} {ad : Nat → Nat} {Z : Tree} {L c n0 : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hoff : Off k g)
    (hE : ∀ p < ln L r, ∀ n es j X, (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ g p x) X) → Lw (eb h hρ r) M rd q Q (n + c) es (E j (kp k d ρ L r p) X)) (ha : ∀ j, 4 * q + 4096 * j < m4 (ln L r) → ad j = sbase k ρ + 2 * (st L r + (4 * q + 4096 * j))) :
    ∀ {s n j : Nat} {T : Tree}, Vc E ad Z s n j T → (∀ e, 4 * q + 4096 * e < m4 (ln L r) ↔ e < j + n) → ∀ es, Vs g (gvv (ln L r) q j) es → (∀ es, Vs g (gvv (ln L r) q (j + n)) es → Lw (eb h hρ r) M rd q Q n0 es Z) → Lw (eb h hρ r) M rd q Q (n0 + (s + (4 * c + 1) * n)) es T := by
  intro s n j T hT
  induction hT with
  | done => intro _ es hs hZ; exact (hZ es hs).mono (by omega)
  | @tau s n j T _ ih => intro hN es hs hZ; exact (Lw.tau (ih hN es hs hZ)).mono (by omega)
  | @vec s n j X _ ih =>
    intro hN es hs hZ
    have h1 : 4 * q + 4096 * j < m4 (ln L r) := (hN j).2 (by omega)
    refine Lw.mono (n := n0 + (s + (4 * c + 1) * n) + (4 * c + 1)) (Lw.qd h hρ (i := 4 * q + 4096 * j) hr hL hL2 hM hrd hoff (Vs.off h hρ hoff hs) (by omega) (by omega) (ha j h1) hE fun x0 h0 x1 h1' x2 h2 x3 h3 => ?_) (by ring_nf; omega)
    refine ih (fun e => (hN e).trans (by omega)) _ ?_ (by rwa [show j + 1 + n = j + (n + 1) by omega])
    have fr {i' : Nat} (h' : 4 * q + 4096 * j ≤ i') : i' ∉ gvv (ln L r) q j := fun hc => by obtain ⟨e, he, _, r', hr', rfl⟩ := gvv_mem.1 hc; omega
    have t0 := hs.step (fr le_rfl) h0
    have t1 := t0.step (i := 4 * q + 4096 * j + 1) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fr (by omega), by omega⟩) h1'
    have t2 := t1.step (i := 4 * q + 4096 * j + 2) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨fr (by omega), by omega⟩, by omega⟩) h2
    have t3 := t2.step (i := 4 * q + 4096 * j + 3) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨⟨fr (by omega), by omega⟩, by omega⟩, by omega⟩) h3
    rw [gvv_step h1]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using t3

omit h hρ in
theorem Vc.free {e : Env Reg Loc} {M1 : Mem} {I1 R A : Loc → Prop} {B0 r0 : Nat} {E : Nat → Nat → Tree → Tree} {ad : Nat → Nat} {Z : Tree} (hE : ∀ j K X, Free e M1 I1 R A [] B0 r0 X → Free e M1 I1 R A [] B0 r0 (E j K X)) (hZ : Free e M1 I1 R A [] B0 r0 Z) :
    ∀ {s n j : Nat} {T : Tree}, Vc E ad Z s n j T → Free e M1 I1 R A [] B0 r0 T := by
  intro s n j T hT
  induction hT with
  | done => exact hZ
  | tau _ ih => exact ih
  | vec _ ih => exact .inr (.inl ⟨trivial, fun _ _ => hE _ _ _ (hE _ _ _ (hE _ _ _ (hE _ _ _ ih)))⟩)
end

/-! ## The loops of a round are such visits -/

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat} {c : RsP}
include h hρ

theorem sb43 (hs : 0 < stride k) : v43 k (tb h hρ r q) = sbase k ρ := by
  have := (s43 h (tb h hρ r q) hs).1
  rwa [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at this
/-- Where the part's scores begin. -/
theorem bsA_val {L : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) : bsA (tb h hρ r q) (st L r) = sbase k ρ + 2 * st L r := by
  have hst := st_le hr hL2.1
  have hle := (len_le h hρ).1
  have hse := scores_end h hρ
  have hsl := ln_end (r := r) hr hL2.1
  have hp := (sg_pos hr hL2.1).2
  rw [bsA, sb43 h hρ (by omega), a_mulWide, a_add64]; omega
/-- What a round's arguments are, of the part's numbers. -/
theorem gl_nums {L n bs : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hn : n = ln L r) (hsb : bs = sbase k ρ + 2 * st L r) :
    m4e n = m4 (ln L r) ∧ (4 * q < m4 (ln L r) → r45e (tb h hρ r q) n = m4 (ln L r) - 4 * q - 1 ∧ r27e (tb h hρ r q) bs = sbase k ρ + 2 * (st L r + 4 * q)) ∧ (∀ j < ln L r, adG bs j = sbase k ρ + 2 * (st L r + j)) ∧ (m4 (ln L r) + q < ln L r → r50e (tb h hρ r q) n = 1023 ∧ r53e (tb h hρ r q) n = 1 ∧ r54e (tb h hρ r q) n = 1) := by
  subst hn
  have hln := ln_le (r := r) hL2.2
  have hst := st_le hr hL2.1
  have hle := (len_le h hρ).1
  have hse := scores_end h hρ
  have e1 : m4e (ln L r) = m4 (ln L r) := by unfold m4e; rw [a_and, show 4294967292 = (2 ^ 30 - 1) * 2 ^ 2 from rfl, and_mid]; omega
  have hsl := ln_end (r := r) hr hL2.1
  have hpos : 0 < ln L r := by have := (sg_pos hr hL2.1).1; unfold sg at this; omega
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have e4 : AluOp.apply (.shl 32) [q, 2] = 4 * q := by rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
  have nt (x : Nat) : AluOp.apply (.not 32) [x] = 2 ^ 32 - 1 - x % 2 ^ 32 := rfl
  have mw {x : Nat} (hx : x < 2 ^ 32) : (AluOp.mulWide 32 false).apply [x, 2] = 2 * x := by rw [a_mulWide]; omega
  refine ⟨e1, fun h4 => ⟨?_, ?_⟩, fun j hj => ?_, fun h5 => ?_⟩
  · have : r45e (tb h hρ r q) (ln L r) = AluOp.apply (.add 32) [m4e (ln L r), AluOp.apply (.not 32) [AluOp.apply (.shl 32) [v2 k (tb h hρ r q), 2]]] := rfl
    rw [this, h2, e1, e4, nt, a_add]; omega
  · have : r27e (tb h hρ r q) bs = (AluOp.add 64).apply [bs, (AluOp.mulWide 32 false).apply [AluOp.apply (.shl 32) [v2 k (tb h hρ r q), 2], 2]] := rfl
    rw [this, h2, hsb, e4, mw (by omega), a_add64]; omega
  · unfold adG; rw [hsb, mw (by omega), a_add64]; omega
  · have mx {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.max 32 false) [x, y] = max x y := by
      simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq]
      split <;> omega
    have e50 : r50e (tb h hρ r q) (ln L r) = 1023 := by
      have : r50e (tb h hρ r q) (ln L r) = AluOp.apply (.sub 32) [AluOp.apply (.add 32) [AluOp.apply (.max 32 false) [AluOp.apply (.add 32) [AluOp.apply (.add 32) [m4e (ln L r), v2 k (tb h hρ r q)], 1024], ln L r], AluOp.apply (.not 32) [v2 k (tb h hρ r q)]], m4e (ln L r)] := rfl
      have a1 : AluOp.apply (.add 32) [AluOp.apply (.add 32) [m4e (ln L r), q], 1024] = m4 (ln L r) + q + 1024 := by rw [e1, a_add, a_add]; omega
      have a2 : AluOp.apply (.add 32) [max (m4 (ln L r) + q + 1024) (ln L r), 2 ^ 32 - 1 - q % 2 ^ 32] = m4 (ln L r) + 1023 := by rw [a_add]; omega
      rw [this, h2, a1, mx (by omega) (by omega), nt, a2, e1]
      exact (sb_eq (x := m4 (ln L r) + 1023) (y := m4 (ln L r)) (by omega) (by omega)).trans (by omega)
    refine ⟨e50, ?_, ?_⟩
    · have : r53e (tb h hρ r q) (ln L r) = AluOp.apply (.and 32) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [r50e (tb h hρ r q) (ln L r), 10], 1], 7] := rfl
      rw [this, e50]; decide +kernel
    · have : r54e (tb h hρ r q) (ln L r) = AluOp.apply (.and 32) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [r50e (tb h hρ r q) (ln L r), 10], 1], 3] := rfl
      rw [this, e50]; decide +kernel

/-- The thread's last visit, where there is one. -/
def rsT (E : Nat → Nat → Tree → Tree) (a : Nat) (b : Prop) [Decidable b] (Z : Tree) : Tree := if b then .act (.ld (.sp .global) 2 1 a) fun v => E 0 (k16 (v.getD 0 0)) Z else Z
theorem gT27_val {F m i p rm c1 c2 L : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hn : c.n = ln L r) (hsb : c.bs = sbase k ρ + 2 * st L r) :
    gT27 (tb h hρ r q) F m c i p rm c1 c2 = rsT (glE (win k (tb h hρ r q)) (mkG i) p (shG i) (msG i)) (sbase k ρ + 2 * (st L r + (m4 (ln L r) + q))) (m4 (ln L r) + q < ln L r) (gZ (tb h hρ r q) F m c i p rm c1 c2) := by
  have hln := ln_le (r := r) hL2.2
  have hst := st_le hr hL2.1
  have hle := (len_le h hρ).1
  have hse := scores_end h hρ
  have hsl := ln_end (r := r) hr hL2.1
  obtain ⟨e1, -, e4, e5⟩ := gl_nums h hρ (r := r) (q := q) hr hq hL hL2 hn hsb
  obtain ⟨X, eX⟩ := gT27_eq (t := tb h hρ r q) (c := c) F m i p rm c1 c2
  have e2 : AluOp.apply (.add 32) [m4e c.n, v2 k (tb h hρ r q)] = m4 (ln L r) + q := by rw [show v2 k (tb h hρ r q) = q from th_val h hq, e1, a_add]; omega
  rw [hn] at e5 eX
  rw [hn] at e2
  rw [eX, e2, a_geu]
  unfold rsT
  by_cases hc : m4 (ln L r) + q < ln L r
  · obtain ⟨n1, n2, n3⟩ := e5 hc
    obtain ⟨Y, eY⟩ := gT91_eq (t := tb h hρ r q) (c := c) F m i p rm c1 c2 (m4 (ln L r) + q)
    obtain ⟨W, eW⟩ := gT72_eq (t := tb h hρ r q) (c := c) F m i p rm c1 c2 (m4 (ln L r) + q)
    rw [hn] at eY eW
    rw [ite_eq_left hc, br_zero (by rw [ind_eq]; omega), n1, br_pos (by rw [a_ltu, ind_ne]; decide), eY, n2, br_pos (by decide +kernel), eW, n3, br_pos (by decide +kernel), e4 _ (by omega), dis0 (by omega)]
  · rw [ite_eq_right hc, br_pos (by rw [ind_ne]; omega)]

set_option maxRecDepth 100000 in
/-- A thread's vectors, as the text goes over them: one alone if their number is odd, then two and two. -/
theorem gl_vc {F m i p rm c1 c2 L : Nat} (hF : 9 ≤ F) (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hn : c.n = ln L r) (hsb : c.bs = sbase k ρ + 2 * st L r) :
    ∃ s N, s ≤ 8 ∧ N ≤ 16 ∧ (∀ e, 4 * q + 4096 * e < m4 (ln L r) ↔ e < 0 + N) ∧ Vc (glE (win k (tb h hρ r q)) (mkG i) p (shG i) (msG i)) (fun j => sbase k ρ + 2 * (st L r + (4 * q + 4096 * j))) (gT27 (tb h hρ r q) F m c i p rm c1 c2) s N 0 (glT (tb h hρ r q) F m c i p rm c1 c2) := by
  have hln := ln_le (r := r) hL2.2
  have hst := st_le hr hL2.1
  have hle := (len_le h hρ).1
  have hse := scores_end h hρ
  have hsl := ln_end (r := r) hr hL2.1
  obtain ⟨e1, e23, e4, -⟩ := gl_nums h hρ (r := r) (q := q) hr hq hL hL2 hn hsb
  have e5 : v54 k (tb h hρ r q) = 4 * q := by rw [v54, show v2 k (tb h hρ r q) = q from th_val h hq, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
  obtain ⟨N, hN⟩ : ∃ N, N = (m4 (ln L r) - 4 * q + 4095) / 4096 := ⟨_, rfl⟩
  have hNe : ∀ e, 4 * q + 4096 * e < m4 (ln L r) ↔ e < 0 + N := fun e => by omega
  have hdis {j x : Nat} (hj : 4 * q + 4096 * j < m4 (ln L r)) (hx : x = sbase k ρ + 2 * (st L r + (4 * q + 4096 * j))) : dis 64 x 0 = sbase k ρ + 2 * (st L r + (4 * q + 4096 * j)) := by rw [hx]; exact dis0 (by omega)
  -- the pairs
  have prs : ∀ (w j F' : Nat), j + 2 * (w + 1) = N → w + 1 ≤ F' → Vc (glE (win k (tb h hρ r q)) (mkG i) p (shG i) (msG i)) (fun j => sbase k ρ + 2 * (st L r + (4 * q + 4096 * j))) (gT27 (tb h hρ r q) F m c i p rm c1 c2) (w + 1) (2 * (w + 1)) j (gT00 (tb h hρ r q) F m c i p rm c1 c2 F' (4 * q + 4096 * j)) := by
    intro w
    induction w with
    | zero => ?_
    | succ w ih => ?_
    all_goals
      intro j F' hj hF'
      obtain ⟨F', rfl⟩ : ∃ F'', F' = F'' + 1 := ⟨F' - 1, by omega⟩
      have p1 := (hNe j).2 (by omega); have p2 := (hNe (j + 1)).2 (by omega)
      have a1 : dis 64 (adG c.bs (4 * q + 4096 * j)) 0 = sbase k ρ + 2 * (st L r + (4 * q + 4096 * j)) := hdis p1 (e4 _ (by omega))
      have a2 : dis 64 (adG c.bs (4 * q + 4096 * j)) 8192 = sbase k ρ + 2 * (st L r + (4 * q + 4096 * (j + 1))) := by rw [e4 _ (by omega)]; exact (disp (j := 8192) (by omega)).trans (by omega)
      have a3 : AluOp.apply (.add 32) [4 * q + 4096 * j, 8192] = 4 * q + 4096 * (j + 2) := by rw [a_add]; omega
      rw [gT00_eq, a1, a2, a3, e1, a_ltu]
    · rw [br_zero (by rw [ind_eq]; have := hNe (j + 2); omega)]
      exact .tau (.vec (.vec .done))
    · rw [br_pos (by rw [ind_ne]; have := hNe (j + 2); omega)]
      exact .tau (.vec (.vec (ih (j + 2) F' (by omega) (by omega))))
  have bit {x : Nat} : (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.and 32) [x, 4096], 0] = 0) ↔ x / 4096 % 2 = 0 := by
    rw [a_ne, ind_eq, a_and, show 4096 = (2 ^ 1 - 1) * 2 ^ 12 from rfl, and_mid]; omega
  by_cases h0 : 4 * q < m4 (ln L r)
  swap
  · refine ⟨0, 0, by omega, by omega, fun e => by omega, ?_⟩
    unfold glT
    rw [e5, e1, a_geu, br_pos (by rw [ind_ne]; omega)]
    exact .done
  obtain ⟨h45, e3⟩ := e23 h0
  unfold glT
  rw [e5, e1, a_geu, br_zero (by rw [ind_eq]; omega), h45]
  by_cases hodd : N % 2 = 1
  · rw [br_zero (bit.2 (by omega)), e3, dis0 (by omega), gT98_eq, h45, show v76 k (tb h hρ r q) = 4 * q + 4096 * (0 + 1) by rw [v76, e5, a_or, Nat.or_comm, show 4096 = 1 * 2 ^ 12 from rfl, or_add (by omega)]; omega, a_ltu]
    have hv {s n : Nat} {X : Tree} (hX : Vc (glE (win k (tb h hρ r q)) (mkG i) p (shG i) (msG i)) (fun j => sbase k ρ + 2 * (st L r + (4 * q + 4096 * j))) (gT27 (tb h hρ r q) F m c i p rm c1 c2) s n (0 + 1) X) :
        Vc (glE (win k (tb h hρ r q)) (mkG i) p (shG i) (msG i)) (fun j => sbase k ρ + 2 * (st L r + (4 * q + 4096 * j))) (gT27 (tb h hρ r q) F m c i p rm c1 c2) s (n + 1) 0 (qdT (glE (win k (tb h hρ r q)) (mkG i) p (shG i) (msG i)) (sbase k ρ + 2 * (st L r + 4 * q)) 0 X) := .vec hX
    by_cases h1 : N = 1
    · refine ⟨0, 1, by omega, by omega, fun e => (hNe e).trans (by omega), hv ?_⟩
      rw [br_pos (by rw [ind_ne]; omega)]; exact .done
    · obtain ⟨w, hw⟩ : ∃ w, N = 0 + 1 + 2 * (w + 1) := ⟨(N - 3) / 2, by omega⟩
      refine ⟨w + 1, 2 * (w + 1) + 1, by omega, by omega, fun e => (hNe e).trans (by omega), hv ?_⟩
      rw [br_zero (by rw [ind_eq]; omega)]; exact prs w (0 + 1) F (by omega) (by omega)
  · rw [br_pos (fun e => by have := bit.1 e; omega), gT98_eq, h45, a_ltu, br_zero (by rw [ind_eq]; omega)]
    obtain ⟨w, hw⟩ : ∃ w, N = 0 + 2 * (w + 1) := ⟨(N - 2) / 2, by omega⟩
    refine ⟨w + 1, 2 * (w + 1), by omega, by omega, fun e => (hNe e).trans (by omega), ?_⟩
    have := prs w 0 F (by omega) (by omega)
    simpa using this
end

/-- A round's place `s` and width `w` in the key: the second's 10 and 11, the third's 0 and 10. -/
def dgS (i : Nat) : Nat := if i = 1 then 10 else 0
def dgW (i : Nat) : Nat := if i = 1 then 11 else 10
theorem gl_dig {i w x : Nat} (hi : i = 1 ∨ i = 2) (hw : w + 1280 + 2 ^ 24 ≤ 2 ^ 32) (hx : x < 2 ^ 32) : AluOp.apply (.and 32) [x, mkG i] = x / 2 ^ (dgS i + dgW i) * 2 ^ (dgS i + dgW i) ∧
    dis 32 (AluOp.apply (.add 32) [w + 1280, AluOp.apply (.shl 32) [AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [x, shG i], msG i], 2]]) 528 = w + (1280 + (528 + 4 * (x / 2 ^ dgS i % 2 ^ dgW i))) := by
  have k1 : mkG 1 = (2 ^ 11 - 1) * 2 ^ 21 := by decide +kernel
  have k2 : mkG 2 = (2 ^ 22 - 1) * 2 ^ 10 := by decide +kernel
  have k3 : shG 1 = 10 ∧ shG 2 = 0 ∧ msG 1 = 2 ^ 11 - 1 ∧ msG 2 = 2 ^ 10 - 1 := by decide +kernel
  have am (y m : Nat) : AluOp.apply (.and 32) [y, 2 ^ m - 1] = y % 2 ^ m % 2 ^ 32 := by rw [a_and, Nat.and_two_pow_sub_one_eq_mod]
  have ad {y : Nat} (hy : y < 2048) : dis 32 (AluOp.apply (.add 32) [w + 1280, AluOp.apply (.shl 32) [y, 2]]) 528 = w + (1280 + (528 + 4 * y)) := (bg_adr (y := 0) (x := y) hw (by omega) (by omega)).2.2
  rcases hi with rfl | rfl
  · refine ⟨by rw [k1, a_and, and_mid]; simp only [dgS, dgW]; norm_num; omega, ?_⟩
    rw [k3.1, k3.2.2.1, a_shr, show Nat.min (10 % 2 ^ 32) 32 = 10 from rfl, Nat.shiftRight_eq_div_pow, am, Nat.mod_eq_of_lt hx, ad (by omega)]
    simp only [dgS, dgW, ite_true]; omega
  · refine ⟨by rw [k2, a_and, and_mid]; simp only [dgS, dgW]; norm_num; omega, ?_⟩
    rw [k3.2.1, k3.2.2.2, a_shr, show Nat.min (0 % 2 ^ 32) 32 = 0 from rfl, Nat.shiftRight_eq_div_pow, am, Nat.mod_eq_of_lt hx, ad (by omega)]
    simp only [dgS, dgW]; norm_num; omega

/-- The scores that a round counts: those with the pivot's digits so far; and where. -/
noncomputable def cd3 (k : KLaunch) (d : KDecoded) (ρ L r i pv p : Nat) : Prop := kp k d ρ L r p / 2 ^ (dgS i + dgW i) * 2 ^ (dgS i + dgW i) = pv
instance (ρ L r i pv p : Nat) : Decidable (cd3 k d ρ L r i pv p) := by unfold cd3; infer_instance
noncomputable def fd3 (k : KLaunch) (d : KDecoded) (ρ L r i p : Nat) : Nat := kp k d ρ L r p / 2 ^ dgS i % 2 ^ dgW i
/-- The table of a round for a bin that is not probed. -/
noncomputable def H3t (k : KLaunch) (d : KDecoded) (ρ L r i pv t : Nat) : Nat := num (ln L r) fun p => cd3 k d ρ L r i pv p ∧ fd3 k d ρ L r i p = t
theorem fd3_lt {ρ L r i p : Nat} : fd3 k d ρ L r i p < 2048 := by
  unfold fd3 dgW; split <;> omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat} {c : RsP}
include h hρ

theorem kp_lt {L p : Nat} : kp k d ρ L r p < 2 ^ 32 := ek_lt val_lt

theorem Lw.glE1 {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L i pv p n j : Nat} {es : List Eff} {X : Tree} (hr : r < 8) (hi : i = 1 ∨ i = 2) (hpv : pv < 2 ^ 32) (hh : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (528 + 4 * t) x)
    (hX : ∀ y < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ gc (blk h hρ r) 528 (cd3 k d ρ L r i pv) (fd3 k d ρ L r i) p y) X) :
    Lw (eb h hρ r) M rd q Q (n + 1) es (glE (win k (tb h hρ r q)) (mkG i) pv (shG i) (msG i) j (kp k d ρ L r p) X) := by
  have hw := win_r h hρ (q := q) hr
  have hK := kp_lt h hρ (d := d) (r := r) (L := L) (p := p)
  have hf := fd3_lt (k := k) (d := d) (ρ := ρ) (L := L) (r := r) (i := i) (p := p)
  obtain ⟨d1, d2⟩ := gl_dig (w := win k (tb h hρ r q)) hi (by omega) hK
  have hle : kp k d ρ L r p / 2 ^ (dgS i + dgW i) * 2 ^ (dgS i + dgW i) ≤ kp k d ρ L r p := Nat.div_mul_le_self _ _
  unfold gc at hX
  unfold glE
  rw [d1, d2, a_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hpv]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc : cd3 k d ρ L r i pv p := not_not.1 (ind_eq.1 hc)
    simp only [ite_eq_left hc] at hX
    exact Lw.atomR h hρ (o := 528 + 4 * fd3 k d ρ L r i p) rfl (by omega) (by omega) (hh _ hf) fun y hy => hX y hy
  · have hc : ¬cd3 k d ρ L r i pv p := ind_ne.1 hc
    simp only [ite_eq_right hc, List.append_nil] at hX
    exact (hX 0 (by decide)).mono (by omega)
theorem Free.glA {M1 : Mem} {I1 R A : Loc → Prop} {i pv r' j K : Nat} {X : Tree} (hr : r < 8) (hi : i = 1 ∨ i = 2) (hA : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), A l) (hX : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' X) :
    Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (glE (win k (tb h hρ r q)) (mkG i) pv (shG i) (msG i) j K X) := by
  have hw := win_r h hρ (q := q) hr
  refine Free.br' (fun _ => ?_) fun _ => hX
  have hms : msG i ≤ 2047 := by rcases hi with rfl | rfl <;> decide +kernel
  have hx : AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, shG i], msG i] ≤ 2047 := by rw [a_and]; exact (Nat.mod_le _ _).trans (Nat.and_le_right.trans hms)
  rw [(bg_adr (y := 0) (x := AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, shG i], msG i]) (w := win k (tb h hρ r q)) (by omega) (by omega) hx).2.2]
  exact .inr (.inl ⟨atom_intoR h hρ (o := 528 + 4 * AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, shG i], msG i]) rfl (by omega) (by omega) fun l hl => ⟨hA _ (by omega) l hl, by simp⟩, fun _ _ => hX⟩)

theorem Lw.rsT1 {E : Nat → Nat → Tree → Tree} {g : Nat → Nat → List Eff} {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L i a c n0 : Nat} {es : List Eff} {Z : Tree} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hes : ∀ e ∈ es, ∀ l ∈ e.locs, ¬Given k l)
    (ha : a = sbase k ρ + 2 * (TopK.st L r + i)) (hE : ∀ p < ln L r, ∀ n es j X, (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ g p x) X) → Lw (eb h hρ r) M rd q Q (n + c) es (E j (kp k d ρ L r p) X))
    (h1 : i < ln L r → ∀ x < 2 ^ 32, Lw (eb h hρ r) M rd q Q n0 (es ++ g i x) Z) (h2 : ¬i < ln L r → Lw (eb h hρ r) M rd q Q n0 es Z) : Lw (eb h hρ r) M rd q Q (n0 + c + 1) es (rsT E a (i < ln L r) Z) := by
  unfold rsT
  split
  · rename_i hi
    obtain ⟨v1, v2⟩ := val_st h hρ (d := d) hr hL2.1 hi
    refine Lw.sco1 h hρ (c := blk h hρ r) (i := TopK.st L r + i) hM (fun l hl => ⟨hrd l hl, fun e he hc => hes e he l hc hl⟩) (by omega) ha ?_
    beta_reduce
    rw [List.getD_cons_zero, k16_eq (sco_lt _ _ _ _), ← v1]
    exact hE i hi _ _ _ _ (h1 hi)
  · rename_i hi
    exact (h2 hi).mono (by omega)
omit h hρ in
theorem Free.rsT1 {e : Env Reg Loc} {M1 : Mem} {I1 R A : Loc → Prop} {B0 r0 a : Nat} {b : Prop} [Decidable b] {E : Nat → Nat → Tree → Tree} {Z : Tree} (hE : ∀ j K X, Free e M1 I1 R A [] B0 r0 X → Free e M1 I1 R A [] B0 r0 (E j K X)) (hZ : Free e M1 I1 R A [] B0 r0 Z) : Free e M1 I1 R A [] B0 r0 (rsT E a b Z) := by
  unfold rsT; split
  · exact .inr (.inl ⟨trivial, fun _ _ => hE _ _ _ hZ⟩)
  · exact hZ

theorem gc_off {o K : Nat} {cnd : Nat → Prop} [DecidablePred cnd] {f : Nat → Nat} (hf : ∀ p, f p < K) : Off k (gc (blk h hρ r) o cnd f) := fun p y e he l hl hg => by
  unfold gc at he; split at he
  · rw [List.mem_singleton.1 he] at hl
    obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hg
  · cases he

/-- **A later round's count for a bin that is not probed.** -/
theorem cnt3 {F m L i pv rm c1 c2 B n b : Nat} {cf : Nat → RsP} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 9 ≤ F) (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i = 1 ∨ i = 2) (hpv : pv < 2 ^ 32)
    (hc : ∀ q < 1024, (cf q).n = ln L r ∧ (cf q).bs = sbase k ρ + 2 * st L r ∧ (cf q).pb = 0) (hM : ∀ l, Given k l → M l = mem0 k d l) (hpl : ∀ l, O l → (M l).plain) (hOt : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), O l ∧ rd l) (hrd : ∀ l, Given k l → rd l) (h0 : ∀ t < 2048, Holds4 M (blk h hρ r) (528 + 4 * t) 0)
    (hT : ∀ q < 1024, Ts q = rsA (tb h hρ r q) (cf q) i pv rm c1 c2 (T12969 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) (nz1 i) (cl1 0 i) (cf q).nl)
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → (∀ l, (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → M' l = M l) → (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (H3t k d ρ L r i pv t)) →
      (∀ q < 1024, Ts q = (rsA (tb h hρ r q) (cf q) i pv rm c1 c2 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) (cf q).nl).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 91) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 91) Fin (n + 1) b M Ts := by
  have hln := ln_le (r := r) hL2.2
  let Te (q : Nat) : Tree := gZ (tb h hρ r q) F m (cf q) i pv rm c1 c2
  have hTe {q : Nat} : ∃ K, Te q = .act (.bar 7784) K := rs_arr0
  have hcl : cl1 0 i = 0 := by rcases hi with rfl | rfl <;> decide +kernel
  have hT' (q : Nat) (hq : q < 1024) : Ts q = glT (tb h hρ r q) F m (cf q) i pv rm c1 c2 := by
    obtain ⟨X, e⟩ := T12969_gl (t := tb h hρ r q) (c := cf q) F m i pv rm c1 c2 (cl1 0 i)
    rw [hT q hq, e, br_pos (by rw [(hc q hq).2.2]; decide +kernel), hcl, br_zero rfl]
  refine Cta.count h hρ (B := B + 90) (N := n) (o := 528) (K := 2048) (n := ln L r) (V := gvs (ln L r)) (gvs_cover hln) (by omega) (cnd := cd3 k d ρ L r i pv) (f := fd3 k d ρ L r i) (fun p _ _ => fd3_lt) (by omega)
    hpl (fun _ _ h => by cases h) hOt h0 (fun q T => T = Te q) (fun q T e => by obtain ⟨K, e'⟩ := hTe (q := q); rw [e, e']; exact rfl) (.inl ⟨rfl, rfl⟩) (fun q hq => ?_) (fun q hq rd' hrd' => ?_) fun M' Ts' hpl' hs hh hP => ?_
  · obtain ⟨c1', c3', _⟩ := hc q hq
    obtain ⟨s, N, _, _, _, hv⟩ := gl_vc h hρ (c := cf q) (F := F) (m := m) (i := i) (p := pv) (rm := rm) (c1 := c1) (c2 := c2) hF hr hq hL hL2 c1' c3'
    rw [hT' q hq]
    have hE : ∀ j K X, Free (eb h hρ r q) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ t < 2048, l ∈ wd (blk h hρ r) (528 + 4 * t)) [] (0 + 1024 * 0) 0 X → Free (eb h hρ r q) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ t < 2048, l ∈ wd (blk h hρ r) (528 + 4 * t)) [] (0 + 1024 * 0) 0 (glE (win k (tb h hρ r q)) (mkG i) pv (shG i) (msG i) j K X) :=
      fun j K X hX => Free.glA h hρ hr hi (fun t ht l hl => ⟨t, ht, hl⟩) hX
    refine hv.free hE ?_
    rw [gT27_val h hρ hr hq hL hL2 c1' c3']
    refine Free.rsT1 hE ?_
    obtain ⟨K, e⟩ := hTe (q := q); rw [show gZ (tb h hρ r q) F m (cf q) i pv rm c1 c2 = Te q from rfl, e]; exact Free.bar
  · obtain ⟨c1', c3', _⟩ := hc q hq
    obtain ⟨s, N, hs8, hN16, hNe, hv⟩ := gl_vc h hρ (c := cf q) (F := F) (m := m) (i := i) (p := pv) (rm := rm) (c1 := c1) (c2 := c2) hF hr hq hL hL2 c1' c3'
    rw [hT' q hq]
    have hoff : Off k (gc (blk h hρ r) 528 (cd3 k d ρ L r i pv) (fd3 k d ρ L r i)) := gc_off h hρ (K := 2048) fun p => fd3_lt
    have hrg : ∀ l, Given k l → rd' q l := fun l hl => hrd' l (hrd l hl) (fun h => by cases h) fun t _ hl' => by
      obtain ⟨_, _, rfl⟩ := wd_mem.1 hl'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
    have hE : ∀ p < ln L r, ∀ n es j X, (∀ x < 2 ^ 32, Lw (eb h hρ r) M rd' q (fun es T => Vs (gc (blk h hρ r) 528 (cd3 k d ρ L r i pv) (fd3 k d ρ L r i)) (gvs (ln L r) q) es ∧ T = Te q) n (es ++ gc (blk h hρ r) 528 (cd3 k d ρ L r i pv) (fd3 k d ρ L r i) p x) X) →
        Lw (eb h hρ r) M rd' q (fun es T => Vs (gc (blk h hρ r) 528 (cd3 k d ρ L r i pv) (fd3 k d ρ L r i)) (gvs (ln L r) q) es ∧ T = Te q) (n + 1) es (glE (win k (tb h hρ r q)) (mkG i) pv (shG i) (msG i) j (kp k d ρ L r p) X) :=
      fun p _ n es j X hX => Lw.glE1 h hρ hr hi hpv (fun t ht => ⟨0, by decide, h0 t ht⟩) hX
    have hTr : (Te q).rests := by obtain ⟨K, e⟩ := hTe (q := q); rw [e]; exact rfl
    have hend : gvv (ln L r) q (0 + N) = gvv (ln L r) q 16 := by
      obtain ⟨m', hm'⟩ : ∃ m', 16 = 0 + N + m' := ⟨16 - N, by omega⟩
      rw [hm']; exact (gvv_end (fun h' => by have := (hNe (0 + N)).1 h'; omega) m').symm
    refine (hv.run h hρ (n0 := 2) hr hL hL2 hM hrg hoff hE (fun j _ => rfl) hNe [] Vs.nil fun es hes => ?_).mono (by omega)
    rw [gT27_val h hρ hr hq hL hL2 c1' c3', show 2 = 0 + 1 + 1 from rfl]
    rw [hend] at hes
    refine Lw.rsT1 h hρ hr hL hL2 hM hrg (Vs.off h hρ hoff hes) rfl hE (fun hi' x hx => .stop ⟨?_, rfl⟩ hTr) fun hi' => .stop ⟨?_, rfl⟩ hTr
    · unfold gvs; rw [ite_eq_left hi']
      exact hes.step (fun hc => by obtain ⟨e, _, h1, r', _, h2⟩ := gvv_mem.1 hc; omega) hx
    · unfold gvs; rw [ite_eq_right hi', List.append_nil]; exact hes
  · exact .inr ⟨⟨7784, fun q hq => by rw [hP q hq]; exact hTe⟩, fun Ts'' hT'' => next M' Ts'' hpl' hs hh fun q hq => by rw [hT'' q hq, hP q hq]; rfl⟩

set_option maxRecDepth 100000 in
/-- **From a round's end to the next one's cleared table.** -/
theorem clr3 {F m i p rm c1 c2 x B n b : Nat} {cf : Nat → RsP} {H : Nat → Nat} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 2 ≤ F) (hr : r < 8) (hi : i < 2) (hc : ∀ q < 1024, (cf q).pb = 0) (hx : x < 2048) (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hb : IsBin (cuH H) rm x)
    (hM : Mg2 (blk h hρ r) H x M) (hpl : ∀ l, O l → (M l).plain) (hOt : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), O l) (hrd : ∀ l, l ∈ wd (blk h hρ r) 384 ∨ l ∈ wd (blk h hρ r) 388 → rd l)
    (hT : ∀ q < 1024, Ts q = (rsA (tb h hρ r q) (cf q) i p rm c1 c2 (T14731 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (m + 1))) (cf q).nl).next [])
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → (∀ l, (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → M' l = M l) → (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) 0) →
      (∀ q < 1024, Ts q = rsA (tb h hρ r q) (cf q) (i + 1) (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 0 i], p]) (rm - (cuH H 2048 - cuH H (x + 1))) c1 c2 (T12969 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) (nz1 (i + 1)) (cl1 0 (i + 1)) (cf q).nl) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 7) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 7) Fin (n + 1) b M Ts := by
  have hcl : cl1 0 (i + 1) = 0 := by interval_cases i <;> decide +kernel
  let Te (q : Nat) : Tree := .act (.bar 6088) fun _ => rsA (tb h hρ r q) (cf q) (i + 1) (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 0 i], p]) (rm - (cuH H 2048 - cuH H (x + 1))) c1 c2 (T12969 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) (nz1 (i + 1)) (cl1 0 (i + 1)) (cf q).nl
  have hN {q p' rm' : Nat} (hq : q < 1024) : rsN (tb h hρ r q) F (m + 1) (cf q) i p' rm' c1 c2 = rsA (tb h hρ r q) (cf q) (i + 1) p' rm' c1 c2 (T12956 (t := tb h hρ r q) F (m + 1)) (cf q).nl := by
    unfold rsN; rw [hc q hq, ite_eq_right (by simp; omega)]
  refine Cta.clr h hρ (site := 6088) (B := B + 6) (PT := fun q T => T = Te q) hpl hOt (fun q hq => ?_) (fun q hq rd' hrd' => ?_) (fun q T e => ⟨_, e⟩) fun M' Ts' Ts'' hp' hs' h0 hP => next M' Ts'' hp' hs' h0 fun q hq => by rw [(hP q hq).2, (hP q hq).1]; rfl
  · rw [hT q hq]
    refine Free.rsE (by rw [hc q hq]; decide) (by omega) fun p' rm' => ?_
    rw [hN hq]
    exact Free.clB h hρ hr hq hF (by rw [hc q hq]; exact hcl) fun i hi l hl => ⟨i, hi, hl⟩
  · rw [hT q hq]
    refine Lw.rsE h hρ (n := 5) (H := H) (x := x) hr (by rw [hc q hq]; decide) (by omega) hx hs hrm hb hM (fun l hl => ⟨hrd' l (hrd l hl) fun t _ => ?_, by simp⟩) ?_ |>.mono (by omega)
    · rcases hl with hl | hl
      · exact wd_disj (o := 384) (o' := 528 + 4 * t) (by omega) l hl
      · exact wd_disj (o := 388) (o' := 528 + 4 * t) (by omega) l hl
    rw [hN hq, hc q hq]
    refine Lw.clB h hρ (n := 0) hr hq hF (by rw [hc q hq]; exact hcl) (.stop ⟨rfl, ?_⟩ rfl)
    rw [hc q hq]
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.cnt3
#print axioms Lachesis.TopK.clr3
