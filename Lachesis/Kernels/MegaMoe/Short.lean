import Kernels.MegaMoe.Short6
import Kernels.MegaMoe.JobsR
import Kernels.MegaMoe.Places

/-! # A run ends

Every loop's visits are bounded: the loops over tasks by the rounds there are, the others by their counts, each for one entry; and a run is as long as its visits allow. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The lines before the loops, and the loops' heads: each comes again only by a line `K`, and is followed until then by the lines listed. -/
def betweens : List (Nat × Nat × List (Nat × Nat)) := [(257, len, [(258, 1170), (5923, 5929)]), (312, len, [(313, 1170), (5923, 5929)]), (394, len, [(395, 1170), (5923, 5929)]), (607, len, [(608, 616), (1125, 1170), (5923, 5924)]), (910, len, [(911, 1170), (5923, 5924)]), (1039, len, [(1040, 1170), (5923, 5924)]), (5453, len, [(5454, 5873), (5923, 5924)]), (398, 395, [(395, 396), (399, 1170), (5923, 5929)]), (633, 395, [(395, 396), (634, 852), (5924, 5929)]), (1471, 1372, [(1372, 1373), (1472, 1555)]), (1482, 1472, [(1372, 1473), (1483, 1555), (5873, 5924)]), (1752, 1681, [(1555, 1682), (1753, 1917)]), (2129, 2061, [(1941, 2062), (2130, 2331)]), (2467, 2439, [(2348, 2440), (2468, 2580)]), (3589, 2910, [(2910, 2911), (2980, 2985), (3590, 3613), (3625, 4924)]), (4222, 2910, [(2910, 2911), (2980, 2985), (4223, 4247), (4260, 4924)]), (4861, 2910, [(2910, 2911), (4862, 4886), (4899, 4924)]), (5581, 5454, [(5454, 5455), (5582, 5873), (5923, 5924)]), (4918, 2910, [(2910, 2911), (4919, 4924)]), (1264, 1270, [(1265, 1271)]), (1372, 1377, [(1373, 1378)]), (1681, 1686, [(1682, 1687)]), (2061, 2066, [(2062, 2067)]), (2439, 2444, [(2440, 2445)]), (2910, 2918, [(2911, 2919)])]
theorem betweens_ok : (betweens.all fun (F, K, S) => onceOk K [F] S) = true := by decide +kernel
/-- Who waits for a task at which line. -/
theorem waits_at : ([1377, 1686, 2066, 2444, 2918].all fun K => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt K).testBit (2 * w + r) || Nat.ble 4 w && !Nat.beq w 7 && Nat.beq (lpOf w r).K K) = true := by decide +kernel

namespace World
theorem len_never (t : Thread k) : ∀ i ≤ (W.runs t).length, cnt (W.st t) len i = 0 := fun i => by
  induction i with
  | zero => intro _; rfl
  | succ i ih => intro h; simp only [cnt, ih (by omega), ite_eq_right ((W.way t).pc_lt (show i < (W.runs t).length by omega)).ne]

theorem waits_bound (P : ∀ t i, W.Past t i) (t : Thread k) : ∀ K ∈ [1377, 1686, 2066, 2444, 2918], cnt (W.st t) K (W.runs t).length ≤ maxRounds := by
  intro K hK
  cases hn : cnt (W.st t) K (W.runs t).length with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨j, h1, h2, -⟩ := (W.way t).last_visit hn
    have h2 : W.pc t j = K := h2
    have h3 := role h1 (P t j) (by rw [h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hK; omega)
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 waits_at K hK) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [← h2, h3, h2] at h4
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', ble_dec, beq_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h4
    have := (rounds_bound le_rfl (P t _)).2 h4.1
    unfold rnd at this
    rw [show (lp t).K = K from h4.2, hn] at this; exact this

/-- **A run ends**: one number bounds the records of every thread, in every world that has all it issued. -/
theorem short (_ : Setup k d C) : ∃ n, ∀ W : World k d C, (k.prog d).Executes W.runs W.H → ∀ t, (W.runs t).length ≤ n := by
  generalize hc : Fintype.card (Thread k × Fin 2821) + 1 = B
  let R := 2 ^ 32 * 2 ^ 32 * 2 ^ 32 * 2 ^ 32
  refine ⟨(R + B * R) * 8000, fun W hx t => ?_⟩
  have P : ∀ t i, W.Past t i := fun t i m _ => W.done_of hx t m
  have on : ∀ (t : Thread k), ∀ x ∈ betweens, ∀ i ≤ (W.runs t).length, cnt (W.st t) x.1 i ≤ cnt (W.st t) x.2.1 i + 1 := fun t x h i hi => (W.way t).once_le (List.all_eq_true.1 betweens_ok x h) hi
  have wb := waits_bound P
  have h4918 : ∀ (u : Thread k), ∀ m ≤ (W.runs u).length, cnt (W.st u) 4918 m < 2821 := fun u m hm => by
    have h1 := on u (4918, 2910, _) (by unfold betweens; find) _ le_rfl
    have h2 := on u (2910, 2918, _) (by unfold betweens; find) _ le_rfl
    have h3 := wb u 2918 (by simp)
    have h4 := (W.way u).cnt_mono (K := 4918) hm
    unfold maxRounds at h3
    simp only at h1 h2; omega
  have hp := polls P h4918 t
  rw [hc] at hp
  have lz := len_never (W := W) t _ le_rfl
  have on := fun x h => on t x h _ le_rfl
  simp only [betweens, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, lz] at on
  have cl := count_loops W t
  have ol := once_loops P (told_all_right W) t
  have wb := wb t
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at cl ol wb
  have s1 := scans P t
  have s2 := out_turns P t
  have s3 := pulls P (told_lanes W) t
  have rb := (rounds_bound le_rfl (P t (W.runs t).length)).1
  unfold maxRounds at rb wb
  have hb : cnt (W.st t) 1482 (W.runs t).length ≤ 2 ^ 32 * 2821 + 1 := by omega
  have hp := hp.trans (Nat.mul_le_mul_left B hb)
  refine (W.way t).ranked.trans (Nat.mul_le_mul_right _ ?_)
  simp only [sumC, hds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, R]
  omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.short
