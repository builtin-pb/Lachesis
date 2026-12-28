import Kernels.TopK.H2
import Kernels.TopK.E1

/-! # Which way a block goes after the finder: told by what it finds, which neither way writes -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- The finder's words. -/
def Hd (c : Nat) (l : Loc) : Prop := ∃ o, 384 ≤ o ∧ o < 400 ∧ l = sr c o
omit [Behind] in
theorem Hd.wd {c o : Nat} {l : Loc} (ho : 384 ≤ o ∧ o ≤ 396) (hl : l ∈ wd c o) : Hd c l := by
  obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl; exact ⟨_, by omega, by omega, rfl⟩
omit [Behind] in
theorem Hd.off {c o : Nat} {l : Loc} (h : Hd c l) (ho : o + 4 ≤ 384 ∨ 400 ≤ o) : l ∉ TopK.wd c o := fun hl => by
  obtain ⟨o', h1, h2, rfl⟩ := h; obtain ⟨j, hj, e⟩ := wd_mem.1 hl; have := sr_inj e; omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q L b0 : Nat} {M : Mem}
include h hρ

/-- What the first load after the finder gives. -/
theorem hd3 (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hM : Fd3 k d h hρ L r b0 M) : ∀ i < 4, Holds4 M (blk h hρ r) (384 + 4 * i) (if i = 0 then b0 else if i = 1 then L - cs3 k d ρ L (b0 + 1) else if i = 2 then tot k d ρ L b0 else 0) ∧
    (if i = 0 then b0 else if i = 1 then L - cs3 k d ρ L (b0 + 1) else if i = 2 then tot k d ρ L b0 else 0) < 2 ^ 32 := fun i hi => by
  have h1 := cs3_le (k := k) (d := d) (ρ := ρ) (n := b0 + 1) hL2.1 (by omega)
  rw [cs3_succ] at h1
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · exact ⟨hM.w0, by simp; omega⟩
  · exact ⟨hM.w1, by simp; omega⟩
  · exact ⟨hM.w2, by simp; omega⟩
  · exact ⟨hM.w3, by simp⟩

theorem hd3_told {I1 : Loc → Prop} (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hM : Fd3 k d h hρ L r b0 M) (hI : ∀ l, Hd (blk h hρ r) l → I1 l) {as : List Nat} (ha : Act.told (eb h hρ r q) M I1 (.ld (.sp .shared) 4 4 (win k (tb h hρ r q) + 1664)) as) : as = [b0, L - cs3 k d ρ L (b0 + 1), tot k d ρ L b0, 0] := by
  have h1 := ha.2 _ (elems_r h hρ (m := 4) (o := 384) (by omega) (by omega) (by omega) (by omega)) fun fp hf l hl => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    have := List.mem_range.1 hi
    exact hI l (Hd.wd (by omega) hl)
  have h2 := mapM_some (l := List.range 4) (f := (M.word []) ∘ fun i => wd (blk h hρ r) (384 + 4 * i)) (g := fun i => if i = 0 then b0 else if i = 1 then L - cs3 k d ρ L (b0 + 1) else if i = 2 then tot k d ρ L b0 else 0) fun i hi => (hd3 h hρ hL2 hb0 hM i (List.mem_range.1 hi)).1.word (hd3 h hρ hL2 hb0 hM i (List.mem_range.1 hi)).2
  exact (h1 _ (by rw [List.mapM_map]; exact h2)).trans rfl

omit [Behind] in
theorem Zs.rs {l : Loc} (hq : q < 1024) (hl : Zs (blk h hρ r) q l) : Rs (blk h hρ r) l := by
  obtain ⟨i, hi, hl | hl⟩ := hl <;> obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl <;> exact ⟨_, by omega, rfl⟩

/-- **Whatever they are told**, the threads of either way store within the scatter's places. -/
theorem shown3 {F b : Nat} {Ts : Nat → Tree} {rd : Loc → Prop} (hrd : OwnR (blk h hρ r) rd) (hF : 2 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hM : Fd3 k d h hρ L r b0 M) (hT : ∀ q < 1024, Ts q = (T2172 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []) :
    Shown (eb h hρ r) (mem0 k d) (Given k) M rd (Dl k (blk h hρ r)) false b Ts (wd (blk h hρ r) 128) 0 64 M (Hd (blk h hρ r)) := by
  have hRs {l : Loc} {o : Nat} (ho : 17024 ≤ o ∧ o + 4 ≤ 148096 ∨ o + 4 ≤ 528) (hl : l ∈ wd (blk h hρ r) o) : ¬Rs (blk h hρ r) l := fun ⟨o', ho', e⟩ => by
    obtain ⟨j, hj, e'⟩ := wd_mem.1 hl; rw [e] at e'; have := sr_inj e'; omega
  have hp := (sg_pos hr hL2.1).1
  have h4 := sg_le (r := r) hL2.2
  refine .inr ⟨rfl, fun l => Rs (blk h hρ r) l ∨ l ∈ wd (blk h hρ r) 256, fun l hl h' => h'.elim (hRs (.inr (by omega)) hl) (wd_disj (by omega) l hl), fun q hq => ?_, fun l hl => ⟨fun h' => ?_, hl.off (by omega), ?_, (fun h => by cases h), ?_⟩⟩
  · rw [hT q hq, T2172_next']
    refine .inr (.inl ⟨trivial, fun a _ => Free.br' (fun _ => Free.br' (fun _ => ?_) fun _ => .inl rfl) fun _ => ?_⟩)
    · exact Free.up (by omega) (Free.lps h hρ (F := F) (L := L) hr hq hL2 (fun _ => .inl) (fun _ => .inr) F 0 hp)
    · exact Free.recH h hρ hF hr hq fun l hl => .inl (hl.rs h hρ hq)
  · obtain ⟨o, h1, h2, rfl⟩ := hl
    rcases h' with ⟨o', h3, e⟩ | h'
    · have := sr_inj e; omega
    · obtain ⟨_, _, e⟩ := wd_mem.1 h'; have := sr_inj e; omega
  · obtain ⟨o, h1, h2, rfl⟩ := hl
    exact hrd o (.inl (by omega))
  · obtain ⟨o, h1, h2, rfl⟩ := hl
    have := (hd3 h hρ hL2 hb0 hM ((o - 384) / 4) (by omega)).1 ((o - 384) % 4) (by omega)
    rw [show 384 + 4 * ((o - 384) / 4) + (o - 384) % 4 = o by omega] at this
    exact ⟨_, this⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.shown3
