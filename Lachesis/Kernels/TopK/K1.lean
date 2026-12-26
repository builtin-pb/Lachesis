import Kernels.TopK.H9
import Kernels.TopK.E7

/-! # Phases whose stores are known beforehand; the endings' variables and loops -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- **A phase in which thread `q` stores just `lg q`** and comes to `Z q`. -/
theorem Cta.fixed {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rdU O D : Loc → Prop} {first : Bool} {B N b : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts Z : Nat → Tree} {lg : Nat → List Eff} (R : Nat → Loc → Prop)
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hlg : ∀ q < 1024, ∀ x ∈ lg q, ∃ fp v, x = .put fp v ∧ fp.Nodup ∧ ∀ l ∈ fp, O l) (ag : ∀ q < 1024, ∀ q' < 1024, ∀ x ∈ lg q, ∀ y ∈ lg q', Agree x y)
    (hZ : ∀ q < 1024, (Z q).halts) (free : ∀ q < 1024, Free (e q) M0 Inp (R q) (fun _ => False) [] (0 + 1024 * 0) 0 (Ts q))
    (run : ∀ q < 1024, Lw e M (fun t l => rdU l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) q (fun es T => es = lg q ∧ T = Z q) B [] (Ts q))
    (next : ∀ M', (∀ l, O l → (M' l).plain) → (∀ l, (∀ q < 1024, ∀ x ∈ lg q, l ∉ x.locs) → M' l = M l) → (∀ q < 1024, ∀ fp v, .put fp v ∈ lg q → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) → ∀ Ts', (∀ q < 1024, Ts' q = Z q) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta e M0 Inp rdU O D first (B + 1) Fin N (b + 1) M' Ts'') :
    Cta e M0 Inp rdU O D first (B + 1) Fin (N + 1) b M Ts := by
  refine Cta.phase (R := R) (A := fun _ => False) (fun q es T => q < 1024 ∧ es = lg q ∧ T = Z q) hO (fun l _ => hD l) (fun _ h => h.elim) free (fun w hw => ?_) (fun q hq es T hP x hx => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl hs hO' hput htick => ?_
  · refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = lg q ∧ T = Z q) (n := B) (fun q hq => ?_) fun q es T hT => by rw [hT.2.2]; exact hZ q hT.1
    have hq1 : 32 * w + q < 1024 := by omega
    exact Lw.imp (fun es T hT => ⟨hq1, hT⟩) (run _ hq1)
  · rw [hP.2.1] at hx; obtain ⟨fp, v, rfl, h1, h2⟩ := hlg q hq x hx; exact ⟨h1, h2⟩
  · have ag' {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).2.1] at hx; rw [(hP q' hq').2.1] at hy; exact ag q hq q' hq' x hx y hy
    exact ⟨fun q hq q' hq' _ x hx y hy => ag' hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag' hq hq hx hy⟩
  · exact next M' hpl (fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => hl q hq x (by rw [← (hP q hq).2.1]; exact hx) hl') (fun q hq fp v hx => hput q hq fp v (by rw [(hP q hq).2.1]; exact hx)) Ts' fun q hq => (hP q hq).2.2

/-- The endings' own variables: the counts, where a block's part begins, how many are above in all; for the listed way, which blocks' lists are whole, and whether all are. -/
def nmK : String := "_ZZN4vllm11cooperative17candidate_offsetsILj8EEENS0_23ClusterCandidateOffsetsEjjE6counts"
def nmQ : String := "_ZZN4vllm11cooperative17candidate_offsetsILj8EEENS0_23ClusterCandidateOffsetsEjjE13packed_offset"
def nmT : String := "_ZZN4vllm11cooperative17candidate_offsetsILj8EEENS0_23ClusterCandidateOffsetsEjjE11total_above"
def nmR : String := "_ZZN4vllm11cooperative11cluster_allILj8EEEbbE7rank_ok"
def nmO : String := "_ZZN4vllm11cooperative11cluster_allILj8EEEbbE6all_ok"
theorem namesK : [nmK, nmQ, nmT, nmR, nmO, nmP, nmA, nmE, nmC, srVar.name].Nodup := by unfold nmK nmQ nmT nmR nmO nmP nmA nmE nmC; decide +kernel
theorem shLoc_K {al c o : Nat} (ho : o < 32) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1024 + o) = some (.byte nmK (some (c, none)) o) := shLoc_var (i := 0) (v := var nmK .shared 1024 32 4) (by decide +kernel) (by decide +kernel) ho hal ha
theorem shLoc_Q {al c o : Nat} (ho : o < 4) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1056 + o) = some (.byte nmQ (some (c, none)) o) := shLoc_var (i := 1) (v := var nmQ .shared 1056 4 4) (by decide +kernel) (by decide +kernel) ho hal ha
theorem shLoc_T {al c o : Nat} (ho : o < 4) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1060 + o) = some (.byte nmT (some (c, none)) o) := shLoc_var (i := 2) (v := var nmT .shared 1060 4 4) (by decide +kernel) (by decide +kernel) ho hal ha
theorem shLoc_R {al c o : Nat} (ho : o < 32) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1064 + o) = some (.byte nmR (some (c, none)) o) := shLoc_var (i := 3) (v := var nmR .shared 1064 32 4) (by decide +kernel) (by decide +kernel) ho hal ha
theorem shLoc_O {al c o : Nat} (ho : o < 4) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1096 + o) = some (.byte nmO (some (c, none)) o) := shLoc_var (i := 4) (v := var nmO .shared 1096 4 4) (by decide +kernel) (by decide +kernel) ho hal ha
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.fixed
