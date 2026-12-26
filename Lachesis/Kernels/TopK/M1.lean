import Kernels.TopK.Id
import Kernels.TopK.Shm

/-! # The first phase of a middle row: zeros and loads -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem Free.br' {e : Env Reg Loc} {M0 Inp R A x B r w} {T0 T1 : Tree} (h0 : w = 0 → Free e M0 Inp R A x B r T0) (h1 : w ≠ 0 → Free e M0 Inp R A x B r T1) : Free e M0 Inp R A x B r (br w T0 T1) := by
  unfold br; split
  · exact h0 ‹_›
  · exact h1 ‹_›
theorem Free.st' {e : Env Reg Loc} {M0 Inp R A x B r sp w a vs} {K : List Nat → Tree} (hi : (Act.st sp w a vs).into e R) (h : ∀ as, Free e M0 Inp R A x B r (K as)) : Free e M0 Inp R A x B r (.act (.st sp w a vs) K) :=
  .inr (.inl ⟨hi, fun as _ => h as⟩)

/-- The zeros of the first phase, thread by thread. -/
def zeros (c q : Nat) : List Eff := (List.range 4).map (fun i => .put (wd c (288 + 16 * q + 4 * i)) 0) ++ if q = 0 then [.put (wd c 0) 0, .put (wd c 128) 0] else []

theorem zeros_mem {c q : Nat} {x : Eff} (hx : x ∈ zeros c q) : ∃ o, x = .put (wd c o) 0 ∧ (o = 0 ∨ o = 128 ∨ 288 + 16 * q ≤ o ∧ o < 288 + 16 * q + 16 ∧ o % 4 = 0) ∧ (o < 288 → q = 0) := by
  unfold zeros at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    exact ⟨_, rfl, by omega, by omega⟩
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, rfl, by omega, by omega⟩
      · exact ⟨_, rfl, by omega, by omega⟩
    · cases hx

theorem zeros_agree {c q q' : Nat} {x y : Eff} (hx : x ∈ zeros c q) (hy : y ∈ zeros c q') (hq : q < 1024) (hq' : q' < 1024) : Agree x y := by
  obtain ⟨o, rfl, h1, _⟩ := zeros_mem hx
  obtain ⟨o', rfl, h1', _⟩ := zeros_mem hy
  by_cases ho : o = o'
  · subst ho; exact .inr ⟨rfl, rfl⟩
  · exact .inl (wd_disj (by omega))

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem mid0 : Mid k d ρ (blk h hρ 0) (mem0 k d) where
  given _ _ := rfl
  plain l hl := by
    rcases hl with ⟨v, u, o, rfl⟩ | hm
    · unfold mem0
      rw [ite_eq_left (by trivial), ite_eq_right (not_given h (ρ := ρ) (c := blk h hρ 0) (.inl ⟨v, u, o, rfl⟩))]; trivial
    · rw [mem0_mine h hm]; trivial

theorem middle {q F : Nat} (hq : q < 1024) (hL : 2048 < length k ρ ∧ length k ρ ≤ 16384 ∧ len k ρ = length k ρ ∧ 0 < stride k) :
    ∃ K, T0 (k := k) (t := th h (blk h hρ 0) q) F = .act (.ld (.sp .global) 4 1 (dis 64 (v21 k (th h (blk h hρ 0) q)) 0)) K ∧
      K [length k ρ] = .act (.st (.sp .shared) 4 (1280 + (288 + 16 * q)) [0, 0, 0, 0]) fun _ => if q = 0 then .act (.st (.sp .shared) 4 (1280 + 0) [0]) fun _ => .act (.st (.sp .shared) 4 (1280 + 128) [0]) fun _ => T62 (t := th h (blk h hρ 0) q) F (length k ρ) (length k ρ)
        else T62 (t := th h (blk h hρ 0) q) F (length k ρ) (length k ρ) := by
  have h31 : length k ρ < 2 ^ 31 := by omega
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  unfold T0
  refine ⟨_, rfl, ?_⟩
  have h46 : v31 k (th h (blk h hρ 0) q) = 0 := by
    rw [v31, v0, a_ne, rk0 h hρ, ind_eq]; omega
  have h52 : v52 k (th h (blk h hρ 0) q) = ind (¬q = 0) := by
    rw [v52, v2, a_ne, hv]; congr 1; simp; omega
  have h51 : dis 32 (v51 k (th h (blk h hρ 0) q)) 288 = 1280 + (288 + 16 * q) := by
    simp only [v51, v50, v49, v2, a_shl, a_add, win0 h _ (rk0 h hρ), hv]
    norm_num
    rw [Nat.mod_eq_of_lt (by omega)]
    exact (disp (j := 288) (by omega)).trans (by omega)
  have hm : AluOp.apply (.max 32 true) [length k ρ, 0] = length k ρ := by
    simp only [AluOp.apply, Cmp.on, Cmp.test]
    rw [toInt_small h31]; simp [toInt]; split <;> omega
  simp only [List.getD_cons_zero, c_gt h31 (show 2048 < 2 ^ 31 by omega), c_gt h31 (show 16384 < 2 ^ 31 by omega), br_ind, h46, h52, h51, win0 h _ (rk0 h hρ), hm]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), br_zero rfl]
  simp only [ite_not]

/-- The memory when the histogram begins. -/
structure Zeroed (k : KLaunch) (d : KDecoded) (ρ c : Nat) (M : Mem) : Prop extends Mid k d ρ c M where
  hist : ∀ b < 4096, Holds4 M c (288 + 4 * b) 0
  above : Holds4 M c 0 0
  equal : Holds4 M c 128 0

theorem mid1 {n F B : Nat} (hL : 2048 < length k ρ ∧ length k ρ ≤ 16384 ∧ len k ρ = length k ρ ∧ 0 < stride k)
    (next : ∀ M Ts, Zeroed k d ρ (blk h hρ 0) M → (∀ q < 1024, ∃ a1 a2 a3 a4 a5 a6 a7 a8, (∀ i < 8, Duo k d ρ (length k ρ) (4 * q + 4096 * (i / 2) + 2 * (i % 2)) ([a2, a1, a4, a3, a6, a5, a8, a7].getD i 0)) ∧ Ts q = (T193 (t := th h (blk h hρ 0) q) F (length k ρ) (length k ρ) a1 a2 a3 a4 a5 a6 a7 a8).next []) → Solo h hρ (B + 24) n 1 M Ts) :
    Solo h hρ (B + 24) (n + 1) 0 (mem0 k d) (fun q => T0 (t := th h (blk h hρ 0) q) F) := by
  have hz {q : Nat} {l : Loc} : (∃ x ∈ zeros (blk h hρ 0) q, l ∈ x.locs) → Own0 k ρ (blk h hρ 0) l := fun ⟨x, hx, hl⟩ => by
    obtain ⟨o, rfl, -⟩ := zeros_mem hx; exact wd_own hl
  refine Solo.phase h hρ (R := fun q l => ∃ x ∈ zeros (blk h hρ 0) q, l ∈ x.locs) (A := fun _ => False) (B := B + 24)
    (fun q es T => es = zeros (blk h hρ 0) q ∧ ∃ a1 a2 a3 a4 a5 a6 a7 a8, (∀ i < 8, Duo k d ρ (length k ρ) (4 * q + 4096 * (i / 2) + 2 * (i % 2)) ([a2, a1, a4, a3, a6, a5, a8, a7].getD i 0)) ∧ T = T193 (t := th h (blk h hρ 0) q) F (length k ρ) (length k ρ) a1 a2 a3 a4 a5 a6 a7 a8) (mid0 h hρ) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) ?_ (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM hs hput htick => ?_
  · -- value-free
    obtain ⟨K, h1, h2⟩ := middle h hρ (F := F) hq hL
    beta_reduce
    rw [h1]
    refine .inr (.inl ⟨trivial, fun as ha => ?_⟩)
    rw [told_len h _ ha, show rw_ k (th h (blk h hρ 0) q).1 = ρ from blk_row h hρ 0, h2]
    refine Free.st' (st_into h hρ rfl (by simp <;> omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 (by simpa using hi), rfl⟩), hl⟩) fun _ => ?_
    split
    · refine Free.st' (st_into h hρ rfl (by simp) (by simp) (by simp) fun i hi l hl => ⟨.put (wd _ 0) 0, List.mem_append_right _ (by rw [ite_eq_left ‹_›]; exact .head _), ?_⟩) fun _ => Free.st' (st_into h hρ rfl (by simp) (by simp) (by simp) fun i hi l hl => ⟨.put (wd _ 128) 0, List.mem_append_right _ (by rw [ite_eq_left ‹_›]; exact .tail _ (.head _)), ?_⟩) fun _ => id62 _ _ _ _ _ _ _ _ _ _
      all_goals
        obtain rfl : i = 0 := by simpa using hi
        exact hl
    · exact id62 _ _ _ _ _ _ _ _ _ _
  · -- the run
    refine Ww.lanes (P := (fun q es T => es = zeros (blk h hρ 0) q ∧ ∃ a1 a2 a3 a4 a5 a6 a7 a8, (∀ i < 8, Duo k d ρ (length k ρ) (4 * q + 4096 * (i / 2) + 2 * (i % 2)) ([a2, a1, a4, a3, a6, a5, a8, a7].getD i 0)) ∧ T = T193 (t := th h (blk h hρ 0) q) F (length k ρ) (length k ρ) a1 a2 a3 a4 a5 a6 a7 a8)) (n := B + 23) (fun q hq => ?_) fun q es T hT => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hT⟩ := hT; rw [hT]; exact rfl
    have hq' : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    obtain ⟨K, h1, h2⟩ := middle h hρ (F := F) hq' hL
    obtain ⟨fps, g1, g2, g3⟩ := h.load_len (th h (blk h hρ 0) q') (blk_row h hρ 0 (d := d)).symm
    have hrd (l : Loc) (hl : Given k l) : (Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 0 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q' → ¬∃ x ∈ zeros (blk h hρ 0) t', l ∈ x.locs) ∧ ∀ x ∈ zeros (blk h hρ 0) q', l ∉ x.locs :=
      ⟨⟨rd0_given h hl, fun _ _ => id, id, by simp, fun t' _ _ hx => not_given h (hz hx) hl⟩, fun x hx hl' => not_given h (hz ⟨x, hx, hl'⟩) hl⟩
    beta_reduce
    rw [h1]
    refine .ld (n := B + 22) (vs := [length k ρ]) g1 g2 (fun fp hf l hl => ⟨(hrd l (g3 fp hf l hl)).1, by simp⟩) ?_
    rw [h2]
    refine Lw.stS h hρ (n := B + 21) rfl (by simp <;> omega) (by simp) (by simp <;> omega) ?_
    have e0 : (List.range [0, 0, 0, 0].length).map (fun i => Eff.put (wd (blk h hρ 0) (288 + 16 * q' + 4 * i)) ([0, 0, 0, 0].getD i 0 % 2 ^ 32)) = (List.range 4).map fun i => .put (wd (blk h hρ 0) (288 + 16 * q' + 4 * i)) 0 := by
      simp [show List.range 4 = [0, 1, 2, 3] from rfl]
    rw [e0]
    have go := loads_all h hρ (M := mem0 k d) (rd := fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 0 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ x ∈ zeros (blk h hρ 0) t', l ∈ x.locs)
      (Q := fun es T => es = zeros (blk h hρ 0) q' ∧ ∃ a1 a2 a3 a4 a5 a6 a7 a8, (∀ i < 8, Duo k d ρ (length k ρ) (4 * q' + 4096 * (i / 2) + 2 * (i % 2)) ([a2, a1, a4, a3, a6, a5, a8, a7].getD i 0)) ∧ T = T193 (t := th h (blk h hρ 0) q') F (length k ρ) (length k ρ) a1 a2 a3 a4 a5 a6 a7 a8) hq' hL (fun _ _ => rfl) hrd (F := F) (N := length k ρ) fun a1 a2 a3 a4 a5 a6 a7 a8 hd => ⟨rfl, a1, a2, a3, a4, a5, a6, a7, a8, hd, rfl⟩
    split
    · refine Lw.stS h hρ (n := B + 20) rfl (by simp) (by simp) (by simp) (Lw.stS h hρ (n := B + 19) rfl (by simp) (by simp) (by simp) ?_)
      convert go.mono (show 16 ≤ B + 19 by omega) using 1
      simp [zeros, ‹q' = 0›]
    · convert go.mono (show 16 ≤ B + 21 by omega) using 1
      simp [zeros, ‹¬q' = 0›]
  · rintro q hq es T ⟨rfl, -⟩ x hx
    refine ⟨?_, fun l hl => hz ⟨x, hx, hl⟩⟩
    obtain ⟨o, rfl, -⟩ := zeros_mem hx; exact wd_nodup
  · refine ⟨fun q hq q' hq' _ x hx y hy => ?_, fun q hq => ?_⟩
    · rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      exact zeros_agree hx hy hq hq'
    · rw [(hP q hq).1]
      exact List.pairwise_of_forall_mem_list fun x hx y hy => zeros_agree hx hy hq hq
  · right
    refine ⟨⟨191, fun q hq => ?_⟩, fun Ts'' hT => next M' Ts'' ⟨hM, fun b hb => ?_, ?_, ?_⟩ fun q hq => ?_⟩
    · obtain ⟨-, _, _, _, _, _, _, _, _, _, hT⟩ := hP q hq; rw [hT]; unfold T193; exact ⟨_, rfl⟩
    · have hx : .put (wd (blk h hρ 0) (288 + 4 * b)) 0 ∈ es (b / 4) := by
        rw [(hP (b / 4) (by omega)).1]
        exact List.mem_append_left _ (List.mem_map.2 ⟨b % 4, List.mem_range.2 (by omega), by congr 2; omega⟩)
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · have hx : .put (wd (blk h hρ 0) 0) 0 ∈ es 0 := by rw [(hP 0 (by omega)).1]; exact List.mem_append_right _ (.head _)
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · have hx : .put (wd (blk h hρ 0) 128) 0 ∈ es 0 := by rw [(hP 0 (by omega)).1]; exact List.mem_append_right _ (.tail _ (.head _))
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, hd, hT'⟩ := hP q hq
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, hd, by rw [hT q hq, hT']⟩
end
end Lachesis.TopK
