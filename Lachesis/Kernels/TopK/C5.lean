import Kernels.TopK.C4

/-! # A long row's third phase: each block counts its staged scores -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- A pair's coarse bins: of the lower score, of the higher. -/
def cl (K : Nat) : Nat := K / 64 % 1024
def ch (K : Nat) : Nat := K / 2 ^ 22

def cb (e K : Nat) : Nat := if e = 0 then cl K else ch K

/-- The vectors of a stage of `m` scores that thread `q` visits, from the `j`-th: a word holds two scores, and `E e j u K` is the turn of the `e`-th, of the word `u` and the pair's key `K`. -/
def v8G (E : Nat → Nat → Nat → Nat → Tree → Tree) (a0 q m : Nat) (X : Tree) : Nat → Nat → Tree
  | 0, _ => X
  | n + 1, j => br (ind (m ≤ 2 * q + 2048 * j)) (.act (.ld (.sp .shared) 4 1 (a0 + 4096 * j)) fun u => .act (.pick cvF (cvI (u.getD 0 0))) fun x =>
      E 0 j (u.getD 0 0) (ky (x.getD 0 0)) (br (ind (m ≤ 2 * q + 2048 * j + 1)) (E 1 j (u.getD 0 0) (ky (x.getD 0 0)) (v8G E a0 q m X n (j + 1))) (v8G E a0 q m X n (j + 1)))) X
/-- Its turn in the count. -/
def hT (z : Nat) (e _j _u K : Nat) (X : Tree) : Tree := .act (.atom (.alu (.add 32)) (z + (528 + 4 * cb e K)) 1) fun _ => X
abbrev v8T (z a0 q m : Nat) (X : Tree) : Nat → Nat → Tree := v8G (hT z) a0 q m X

theorem cl_adr {z K : Nat} (hz : z + 156416 ≤ 2 ^ 32) (hK : K < 2 ^ 32) : dis 32 (AluOp.apply (.add 32) [z, AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 4], 4092]]) 528 = z + (528 + 4 * cl K) ∧
    dis 32 (AluOp.apply (.add 32) [z, AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 20], 4092]]) 528 = z + (528 + 4 * ch K) := by
  unfold cl ch
  rw [a_shr, a_shr, Nat.mod_eq_of_lt hK, show Nat.min (4 % 2 ^ 32) 32 = 4 from rfl, show Nat.min (20 % 2 ^ 32) 32 = 20 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, a_and, a_and, show 4092 = (2 ^ 10 - 1) * 2 ^ 2 from rfl, and_mid, and_mid, a_add, a_add]
  constructor
  · rw [Nat.mod_eq_of_lt (show K / 2 ^ 4 / 2 ^ 2 % 2 ^ 10 * 2 ^ 2 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
    exact (disp (j := 528) (by omega)).trans (by omega)
  · rw [Nat.mod_eq_of_lt (show K / 2 ^ 20 / 2 ^ 2 % 2 ^ 10 * 2 ^ 2 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
    exact (disp (j := 528) (by omega)).trans (by omega)
/-- One vector, as the text says it. -/
def vS (r1 r2 r3 off m m1 a : Nat) (X Y : Tree) : Tree :=
  br (AluOp.apply (.setp .ge 32 false) [r1, m]) (.act (.ld (.sp .shared) 4 1 (dis 32 a off)) fun u => .act (.pick cvF (cvI (u.getD 0 0))) fun x => .act (.atom (.alu (.add 32)) (dis 32 (AluOp.apply (.add 32) [r2, AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [ky (x.getD 0 0), 4], 4092]]) 528) 1) fun _ =>
    br (AluOp.apply (.setp .ge 32 false) [r1, m1]) (.act (.atom (.alu (.add 32)) (dis 32 (AluOp.apply (.add 32) [r3, AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [ky (x.getD 0 0), 20], 4092]]) 528) 1) fun _ => X) X) Y

section
variable {t : Thread k}
set_option maxRecDepth 100000 in
theorem T1863_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i m m1 a : Nat} : T1863 (t := t) F rc L s n g i m m1 a = vS (v1343 k t) (v50 k t) (v50 k t) 21120 m m1 a (T1894 (t := t) F rc L s n g i m m1 a) (T2080 (t := t) F rc L s n g i) := by
  unfold T1863; rfl
set_option maxRecDepth 100000 in
theorem T1894_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i m m1 a : Nat} : T1894 (t := t) F rc L s n g i m m1 a = vS (v1344 k t) (v50 k t) (v50 k t) 25216 m m1 a (T1925 (t := t) F rc L s n g i m m1 a) (T2080 (t := t) F rc L s n g i) := by
  unfold T1894; rfl
set_option maxRecDepth 100000 in
theorem T1925_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i m m1 a : Nat} : T1925 (t := t) F rc L s n g i m m1 a = vS (v1345 k t) (v50 k t) (v50 k t) 29312 m m1 a (T1956 (t := t) F rc L s n g i m m1 a) (T2080 (t := t) F rc L s n g i) := by
  unfold T1925; rfl
set_option maxRecDepth 100000 in
theorem T1956_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i m m1 a : Nat} : T1956 (t := t) F rc L s n g i m m1 a = vS (v1346 k t) (v50 k t) (v50 k t) 33408 m m1 a (T1987 (t := t) F rc L s n g i m m1 a) (T2080 (t := t) F rc L s n g i) := by
  unfold T1956; rfl
set_option maxRecDepth 100000 in
theorem T1987_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i m m1 a : Nat} : T1987 (t := t) F rc L s n g i m m1 a = vS (v1347 k t) (v50 k t) (v50 k t) 37504 m m1 a (T2018 (t := t) F rc L s n g i m m1 a) (T2080 (t := t) F rc L s n g i) := by
  unfold T1987; rfl
set_option maxRecDepth 100000 in
theorem T2018_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i m m1 a : Nat} : T2018 (t := t) F rc L s n g i m m1 a = vS (v1348 k t) (v50 k t) (v50 k t) 41600 m m1 a (T2049 (t := t) F rc L s n g i m m1 a) (T2080 (t := t) F rc L s n g i) := by
  unfold T2018; rfl
set_option maxRecDepth 100000 in
theorem T2049_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i m m1 a : Nat} : T2049 (t := t) F rc L s n g i m m1 a = vS (v1349 k t) (v50 k t) (v50 k t) 45696 m m1 a (T2080 (t := t) F rc L s n g i) (T2080 (t := t) F rc L s n g i) := by
  unfold T2049; rfl
set_option maxRecDepth 100000 in
theorem T1816_eq {F m L s n g i : Nat} : T1816 (t := t) F (m + 1) L s n g i = .tau (.act (.ld (.sp .local) 4 1 (dis 64 (AluOp.apply (.add 64) [v11 k t, AluOp.apply (.mulWide 32 false) [i, 4]]) 0)) fun a => .act (.poll (dis 32 (AluOp.apply (.add 32) [v50 k t, AluOp.apply (.shl 32) [i, 3]]) 0) (AluOp.apply (.and 32) [a.getD 0 0, 1])) fun _ =>
    .act (.st (.sp .local) 4 (dis 64 (AluOp.apply (.add 64) [v11 k t, AluOp.apply (.mulWide 32 false) [i, 4]]) 0) [AluOp.apply (.add 32) [a.getD 0 0, 1]]) fun _ =>
      let e := AluOp.apply (.min 32 false) [AluOp.apply (.sub 32) [n, AluOp.apply (.shl 32) [i, 14]], 16384]
      let b := AluOp.apply (.add 32) [AluOp.apply (.madLo 32) [i, 32760, AluOp.apply (.add 32) [v50 k t, AluOp.apply (.shl 32) [i, 3]]], v54 k t]
      vS (v1342 k t) (v50 k t) (v50 k t) 17024 e (AluOp.apply (.add 32) [e, 4294967295]) b (T1863 (t := t) F (T1816 (t := t) F m) L s n g i e (AluOp.apply (.add 32) [e, 4294967295]) b) (T2080 (t := t) F (T1816 (t := t) F m) L s n g i)) := rfl
theorem T2080_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i : Nat} : T2080 (t := t) F rc L s n g i = br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [i, 1], g]) (T2083 (t := t) F L s n g) (rc L s n g (AluOp.apply (.add 32) [i, 1])) := rfl
end

/-- The vector, plainly. -/
theorem vS_eq {q r1 z a0 a m m1 off j n : Nat} {X Y : Tree} (hr1 : r1 = 2 * q + 2048 * j) (hq : q < 1024) (hj : j < 8) (hm : 0 < m ∧ m ≤ 16384) (hm1 : m1 = m - 1) (hz : z + 156416 ≤ 2 ^ 32) (ho : dis 32 a off = a0 + 4096 * j) (hX : X = v8T z a0 q m Y n (j + 1)) :
    vS r1 z z off m m1 a X Y = v8T z a0 q m Y (n + 1) j := by
  subst hX
  unfold vS
  rw [v8T, v8G, ho, a_geu, a_geu, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show r1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show m1 < 2 ^ 32 by omega), hr1,
    show ind (m1 ≤ 2 * q + 2048 * j) = ind (m ≤ 2 * q + 2048 * j + 1) from ind_iff (by omega)]
  refine congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun x => ?_))) rfl
  rw [(cl_adr hz (ky_lt _)).1, (cl_adr hz (ky_lt _)).2]
  rfl

/-- A stage's vectors but the first. -/
theorem vecs3_eq {t : Thread k} {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L s n g i m m1 a a0 q : Nat} (hq : q < 1024) (h19 : v2 k t = q) (hm : 0 < m ∧ m ≤ 16384) (hm1 : m1 = m - 1) (hz : win k t + 1280 + 156416 ≤ 2 ^ 32) (ha : a0 = a + 17024) (ha2 : a0 + 32768 ≤ 2 ^ 32) :
    T1863 (t := t) F rc L s n g i m m1 a = v8T (win k t + 1280) a0 q m (T2080 (t := t) F rc L s n g i) 7 1 := by
  have h42 : v1342 k t = 2 * q := by rw [v1342, h19, a_shl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl]; omega
  have ho (j : Nat) (hj : j < 8) : AluOp.apply (.or 32) [v1342 k t, 2048 * j] = 2 * q + 2048 * j := by
    rw [h42, a_or, Nat.or_comm, Nat.mul_comm 2048 j, show 2048 = 2 ^ 11 from rfl, or_add (by omega)]; omega
  have hd (j : Nat) (hj : j < 8) : dis 32 a ((17024 + 4096 * j : Nat) : Int) = a0 + 4096 * j := by rw [disp (by omega)]; omega
  rw [T1863_eq, T1894_eq, T1925_eq, T1956_eq, T1987_eq, T2018_eq, T2049_eq]
  refine vS_eq (ho 1 (by omega)) hq (by omega) hm hm1 hz (hd 1 (by omega)) ?_
  refine vS_eq (ho 2 (by omega)) hq (by omega) hm hm1 hz (hd 2 (by omega)) ?_
  refine vS_eq (ho 3 (by omega)) hq (by omega) hm hm1 hz (hd 3 (by omega)) ?_
  refine vS_eq (ho 4 (by omega)) hq (by omega) hm hm1 hz (hd 4 (by omega)) ?_
  refine vS_eq (ho 5 (by omega)) hq (by omega) hm hm1 hz (hd 5 (by omega)) ?_
  refine vS_eq (ho 6 (by omega)) hq (by omega) hm hm1 hz (hd 6 (by omega)) ?_
  exact vS_eq (ho 7 (by omega)) hq (by omega) hm hm1 hz (hd 7 (by omega)) rfl

/-! ## What a thread visits -/

/-- The places that thread `q` visits of a vector, of a stage from its `j`-th vector on, and of `s` stages: each stage is begun by a mark. -/
def pos3 (n i q j : Nat) : List Nat := if 16384 * i + 2048 * j + 2 * q < n then (16384 * i + 2048 * j + 2 * q) :: (if 16384 * i + 2048 * j + 2 * q + 1 < n then [16384 * i + 2048 * j + 2 * q + 1] else []) else []
def st3 (n i q j : Nat) : List Nat := (List.range (8 - j)).flatMap fun e => pos3 n i q (j + e)
def vh (s n q : Nat) : List Nat := (List.range s).flatMap fun i => (65536 + i) :: st3 n i q 0

theorem pos3_mem {n i q j p : Nat} : p ∈ pos3 n i q j ↔ p < n ∧ ∃ e < 2, p = 16384 * i + 2048 * j + 2 * q + e := by
  unfold pos3
  split
  · split
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => h.elim (fun h => ⟨by omega, 0, by omega, h⟩) fun h => ⟨by omega, 1, by omega, h⟩, fun ⟨_, e, he, h⟩ => by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => ⟨by omega, 0, by omega, h⟩, fun ⟨_, e, he, h⟩ => by omega⟩
  · simp only [List.not_mem_nil, false_iff]; rintro ⟨_, e, he, h⟩; omega
theorem st3_mem {n i q j p : Nat} : p ∈ st3 n i q j ↔ p < n ∧ ∃ e < 8 - j, ∃ e' < 2, p = 16384 * i + 2048 * (j + e) + 2 * q + e' := by
  unfold st3; simp only [List.mem_flatMap, List.mem_range, pos3_mem]
  exact ⟨fun ⟨e, h1, h2, h3⟩ => ⟨h2, e, h1, h3⟩, fun ⟨h2, e, h1, h3⟩ => ⟨e, h1, h2, h3⟩⟩
set_option maxRecDepth 100000 in
theorem vh_mem {s n q p : Nat} : p ∈ vh s n q ↔ ∃ i < s, p = 65536 + i ∨ p < n ∧ ∃ e < 8, ∃ e' < 2, p = 16384 * i + 2048 * e + 2 * q + e' := by
  unfold vh; simp only [List.mem_flatMap, List.mem_range, List.mem_cons, st3_mem, Nat.zero_add, Nat.sub_zero]
theorem pos3_nodup (n i q j : Nat) : (pos3 n i q j).Nodup := by
  unfold pos3; split
  · split <;> simp
  · exact .nil
theorem st3_nodup {n i q j : Nat} (hq : q < 1024) : (st3 n i q j).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun e _ => pos3_nodup _ _ _ _, List.pairwise_lt_range.imp fun {a b} hab x h1 h2 => ?_⟩
  obtain ⟨_, _, _, rfl⟩ := pos3_mem.1 h1; obtain ⟨_, _, _, h⟩ := pos3_mem.1 h2; omega
set_option maxRecDepth 100000 in
theorem vh_nodup {s n q : Nat} (hq : q < 1024) (hs : s ≤ 4) (hn : n ≤ 65536) : (vh s n q).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i hi => List.nodup_cons.2 ⟨fun h => ?_, st3_nodup hq⟩, List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab x h1 h2 => ?_⟩
  · obtain ⟨h1, _⟩ := st3_mem.1 h; omega
  · have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
    rcases List.mem_cons.1 h1 with rfl | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
    · omega
    · obtain ⟨h2, _⟩ := st3_mem.1 h2; omega
    · obtain ⟨h1, _⟩ := st3_mem.1 h1; omega
    · obtain ⟨h1, _, _, _, _, rfl⟩ := st3_mem.1 h1; obtain ⟨_, _, _, _, _, h⟩ := st3_mem.1 h2; omega
set_option maxRecDepth 100000 in
/-- All threads together visit each place once. -/
theorem vh_perm {s n : Nat} (hs : s ≤ 4) (hn : n ≤ 16384 * s) : ((List.range 1024).flatMap fun q => (vh s n q).filter (· < 65536)).Perm (List.range n) := by
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun p => ?_
  · refine List.nodup_flatMap.2 ⟨fun q hq => (vh_nodup (List.mem_range.1 hq) hs (by omega)).filter _, ?_⟩
    refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab x h1 h2 => ?_
    have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
    simp only [List.mem_filter, vh_mem, decide_eq_true_eq] at h1 h2
    obtain ⟨⟨i, hi, h1⟩, h3⟩ := h1; obtain ⟨⟨i', hi', h2⟩, _⟩ := h2
    rcases h1 with h1 | ⟨_, _, _, _, _, h1⟩ <;> rcases h2 with h2 | ⟨_, _, _, _, _, h2⟩ <;> omega
  · simp only [List.mem_flatMap, List.mem_range, List.mem_filter, vh_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, ⟨i, hi, h1 | ⟨h1, _⟩⟩, h3⟩ <;> omega
    · intro hp
      exact ⟨p % 2048 / 2, by omega, ⟨p / 16384, by omega, .inr ⟨hp, p % 16384 / 2048, by omega, p % 2, by omega, by omega⟩⟩, by omega⟩
set_option maxRecDepth 100000 in
theorem num_vh {s n : Nat} (hs : s ≤ 4) (hn : n ≤ 16384 * s) (P : Nat → Prop) [DecidablePred P] : ((List.range 1024).map fun q => ((vh s n q).filter fun p => p < 65536 ∧ P p).length).sum = num n P := by
  unfold num
  rw [← ((vh_perm hs hn).filter _).length_eq, List.filter_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun p _ => ?_
  by_cases h1 : p < 65536 <;> by_cases h2 : P p <;> simp [h1, h2]
end Lachesis.TopK
