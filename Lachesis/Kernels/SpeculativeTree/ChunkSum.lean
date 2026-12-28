import Kernels.SpeculativeTree.ChunkFloat
import Kernels.SpeculativeTree.CoarseSum

/-! # The two sum planes agree bit for bit

A lane u after k in-range shuffles has reduced the interval of length
4·2^k starting at its own tokens. Only lane zero of each warp publishes.
Thread zero keeps its own warp sum and adds the other 31 in order. -/

namespace Lachesis.SpeculativeTree.Chunk

variable {x : Batch} {b c : Nat} {d : Nat → Trace}

theorem sequential_le {f : Nat → Nat} (h : ∀ z, f z ≤ 0x7f800000) (n : Nat) :
    sequential f n ≤ 0x7f800000 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [sequential_succ]; exact (sum_word ih (h _)).1

theorem chunkSum_le (x : Batch) (b c : Nat) :
    chunkSum (weights x b) c ≤ 0x7f800000 :=
  sequential_le (fun _ => balanced_le (residual_le _ _ _) _ _) _

theorem sums {r : Nat → Nat} (hr : ∀ z, r z ≤ 0x7f800000)
    {f : Nat → Sweep} (start : ∀ u < 1024, (f u).Fits u (balanced r 2 (base c u)))
    (sent : ∀ u < 1024, ∀ i < 5, ∀ l : Fin 32,
      ∃ pc, ((f u).told i).ins l = some ⟨pc,(f (32*(u/32)+l.val)).step i % 2^32⟩)
    (i : Nat) (hi : i ≤ 5) (u : Nat) (hu : u < 1024) (hl : u%32+2^i ≤ 32) :
    (f u).step i = balanced r (i+2) (base c u) := by
  induction i generalizing u with
  | zero => exact (start u hu).start
  | succ i ih =>
    rw [pow_succ] at hl
    let l : Fin 32 := ⟨u%32+2^i,by have := Nat.two_pow_pos i; omega⟩
    have v : 32*(u/32)+l.val = u+2^i := by unfold l; simp only; omega
    obtain ⟨pc,hs⟩ := sent u hu i hi l
    rw [v] at hs
    have hg := (start u hu).down i hi l rfl _ hs
    have left := ih (by omega) u hu (by omega)
    have right := ih (by omega) (u+2^i) (by omega) (by omega)
    have h₁ := balanced_le hr (i+2) (base c u)
    have h₂ := balanced_le hr (i+2) (base c (u+2^i))
    rw [left,right,Nat.mod_eq_of_lt (show balanced r (i+2) (base c (u+2^i)) < 2^32 by omega)] at hg
    rw [(sum_word h₂ h₁).2.2 _ hg,(sum_word h₂ h₁).2.1]
    rw [show i+1+2 = i+2+1 by omega]
    conv_rhs => rw [balanced]
    rw [show base c (u+2^i) = base c u+2^(i+2) by rw [pow_add]; unfold base; omega]

theorem subtotal_sum (fits : ∀ u < 1024, (d u).Fits x b c u)
    (hm : Matched d) (s : Nat) (hs : s < 2) (w : Nat) (hw : w < 32) :
    (d (32*w)).subtotal s = balanced (weights x b) 7 (4096*c+128*w) := by
  let f (u : Nat) := if s = 0 then (d u).first else (d u).second
  have start : ∀ u < 1024, (f u).Fits u (balanced (weights x b) 2 (base c u)) := by
    intro u hu
    unfold f
    split
    · exact (fits u hu).first
    · exact (fits u hu).second
  have sent : ∀ u < 1024, ∀ i < 5, ∀ l : Fin 32,
      ∃ pc, ((f u).told i).ins l = some ⟨pc,(f (32*(u/32)+l.val)).step i % 2^32⟩ := by
    intro u hu i hi l
    unfold f
    interval_cases s
    · refine ⟨site i,?_⟩
      have hh := hm u hu i (by omega) (by interval_cases i <;> rfl) l
      interval_cases i <;> exact hh
    · refine ⟨site (7+i),?_⟩
      have hh := hm u hu (7+i) (by omega) (by interval_cases i <;> rfl) l
      interval_cases i <;> exact hh
  have a := sums (residual_le _ _ _) start sent 5 le_rfl (32*w) (by omega) (by omega)
  rw [show base c (32*w) = 4096*c+128*w by unfold base; omega] at a
  unfold f at a
  interval_cases s <;> exact a

theorem result_sum (fits : ∀ u < 1024, (d u).Fits x b c u)
    (hm : Matched d) (hs : Shared d) (s : Nat) (lt : s < 2) :
    (d 0).result s = chunkSum (weights x b) c := by
  let f := fun w => balanced (weights x b) 7 (4096*c+128*w)
  have hu : ∀ i, f i ≤ 0x7f800000 := fun i => balanced_le (residual_le _ _ _) _ _
  have hg := (fits 0 (by decide)).shared rfl s (by omega)
  rw [ite_eq_left lt] at hg
  have step : ∀ i < 32, ((d 0).collect s).acc i = sequential f (i+1) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hg.start,subtotal_sum fits hm s lt 0 (by decide),sequential_succ]
      exact (sum_zero (hu 0)).symm
    | succ i ih =>
      intro hi
      have hr := hs s (by omega) (i+1) (by omega) hi
      have small := hu (i+1)
      rw [subtotal_sum fits hm s lt (i+1) hi] at hr
      have hv : f (i+1) < 2^32 := by omega
      have h := hg.step i (by omega) _ hr
      change add.gives [_,f (i+1)%2^32%2^32] _ = true at h
      rw [ih (by omega),Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hv] at h
      rw [sequential_succ f (i+1)]
      exact (sum_word (sequential_le hu _) small).2.2 _ h
  rw [Trace.result,step 31 (by decide),Nat.mod_eq_of_lt
    ((sequential_le hu _).trans_lt (by decide : 0x7f800000 < 2^32))]
  rfl

end Lachesis.SpeculativeTree.Chunk
