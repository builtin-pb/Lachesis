import Kernels.FA4Backward.Contract
import Proofs.Kit.Sample

/-! # A concrete 8192 by 8192 call with 64 query heads

Zero input bytes, separate allocations and opaque tensor map handles 0 through 6.
The witness concerns launch admission, independent of the accuracy tests. -/

namespace Lachesis.Backward
open Front
set_option maxHeartbeats 2000000

private def buffers : List Buffer :=
  [.q,.k,.v,.o,.g,.lse,.dot,.log₂,.accum .q,.accum .k,.accum .v,.result .q,.result .k,.result .v]

private theorem listed (x : Buffer) : x ∈ buffers := by
  cases x <;> try decide
  all_goals rename_i d; cases d <;> decide

private def c : Call := ⟨1,8,8192,8192,fun x => 0x7f0000000000 + 2^30 * buffers.idxOf x⟩

private def allocs : List Alloc := buffers.map fun x => ⟨c.base x, c.bytes x, fun _ => some 0⟩

private def arg (x : Buffer) (fields : List (Nat × Nat)) :=
  c.base x + (fields.map fun p => p.2 * 256 ^ p.1).sum

private def tensor (x : Buffer) :=
  arg x [(8,8192),(12,128),(24,128),(32,8192),(40,512),(48,8192*8192)]

private def scratch (x : Buffer) := arg x [(24,c.stride x),(32,c.plane x)]

private def pre : KLaunch where
  arch := Env.b300
  grid := (256,16,1)
  block := (256,1,1)
  cluster := (1,1,1)
  dyn := 0
  allocs := allocs
  leader := fun _ _ _ => 0
  policy := fun _ => false
  args := [tensor .o, tensor .g, scratch .dot, arg .lse [(16,8192),(24,32768),(32,524288)],
    scratch .log₂, scratch (.accum .q),0,0,0,0,0]

private def main : KLaunch := { pre with
  grid := (64,16,1)
  block := (512,1,1)
  cluster := (2,1,1)
  dyn := 231424
  maps := c.maps
  mapOf := fun i => (c.maps[i]?).map Prod.snd
  args := [8192,0,8192,0,0,scratch .log₂,scratch .dot,0,0,0,0,scratch (.accum .q),
    scratch (.accum .v),scratch (.accum .k),0,1,2,3,4,5,6,0,0,0,0,0,0,0x3e0293ee,0,0,0,0,0] }

private def post (x : Grad) : KLaunch := { pre with
  grid := if x = .q then (256,16,1) else (64,8,1)
  block := (128,1,1)
  dyn := 32768
  args := [arg (.accum x) [(24,c.plane (.accum x)),(32,c.stride (.accum x))],
    arg (.result x) ([(12,8192),(20,128),(24,8192*c.channels x*128)] ++
      if x = .q then [(32,128),(40,8192),(48,512)] else [(32,1024),(40,128)]),
    Call.postScale x,0,0,0,0,0,0] }

private theorem memory : c.Memory pre := by
  have all : ∀ x, c.base x ≠ 0 ∧ 16 ∣ c.base x ∧ pre.Buffer (c.base x) (c.bytes x) := by
    suffices ∀ x ∈ buffers, c.base x ≠ 0 ∧ 16 ∣ c.base x ∧ pre.Buffer (c.base x) (c.bytes x)
      from fun x => this x (listed x)
    unfold KLaunch.Buffer
    decide +kernel
  refine ⟨all, ?_, ?_, ?_⟩
  · suffices ∀ x ∈ buffers, ∀ y ∈ buffers, x ≠ y →
        Apart (c.base x) (c.bytes x) (c.base y) (c.bytes y)
      from fun x y _ => this x (listed x) y (listed y)
    unfold Apart
    decide +kernel
  · intro x _
    obtain ⟨A, hm, hlo, hhi⟩ := (all x).2.2
    refine ⟨A, hm, hlo, hhi, ?_⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hm
    exact fun _ _ => rfl
  · intro x _ j hj
    obtain ⟨A, hm, hlo, hhi⟩ := (all (.accum x)).2.2
    refine ⟨A, hm, by omega, by omega, ?_⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hm
    intro i hi
    have : i = 0 := by omega
    subst i
    rfl

private def job (i : Nat) (d : KDecoded) (ℓ : KLaunch) : Launched :=
  { d, ℓ, prereqs := List.range i }

private theorem invocation (a m q k : KDecoded) :
    Invocation c (job 0 a pre) (job 1 m main) (job 2 q (post .q)) (job 3 k (post .k)) (job 4 k (post .v)) where
  sizes := by constructor <;> decide +kernel
  stream := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  common := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  memory := memory
  pre := by
    change c.Prepare pre
    constructor
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · rfl
    · decide +kernel
    · intro i x h
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    · decide +kernel
    · unfold Call.scratch; decide +kernel
  main := by
    change c.Main main
    constructor
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · rfl
    · decide +kernel
    · unfold Call.scratch; decide +kernel
    · unfold Call.scratch; decide +kernel
    · rfl
  dq := by change c.Finish (post .q) .q; constructor <;> first | rfl | decide +kernel
  dk := by change c.Finish (post .k) .k; constructor <;> first | rfl | decide +kernel
  dv := by change c.Finish (post .v) .v; constructor <;> first | rfl | decide +kernel

private def start (i : Nat) := (allocs[i]?).elim (fun _ => none) (·.init)

/-- The five launches of the call, from the texts' decodes. -/
def real : List KDecoded → Launches
  | [a,m,q,k] => ⟨[job 0 a pre,job 1 m main,job 2 q (post .q),job 3 k (post .k),job 4 k (post .v)],start⟩
  | _ => ⟨[],start⟩

theorem recorded_call (a m q k : KDecoded)
    (ha : pre.checkAdmits a = true) (hm : main.checkAdmits m = true)
    (hq : (post .q).checkAdmits q = true) (hk : (post .k).checkAdmits k = true)
    (hv : (post .v).checkAdmits k = true)
    (va : ∀ v ∈ a.V.vars, v.space ≠ .global) (vm : ∀ v ∈ m.V.vars, v.space ≠ .global)
    (vq : ∀ v ∈ q.V.vars, v.space ≠ .global) (vk : ∀ v ∈ k.V.vars, v.space ≠ .global) :
    (real [a,m,q,k]).Admits [a,m,q,k] ∧ Contract (real [a,m,q,k]) [a,m,q,k] := by
  refine ⟨⟨by simp [real], fun j hj => ?_, fun i j h => ?_⟩, ⟨_,_,_,_,_,_,rfl,rfl,rfl,invocation a m q k⟩⟩
  · have ini : ∀ (i : Nat) (A : Alloc), allocs[i]? = some A → A.init = start i := by
      intro i A h
      unfold start
      rw [h]
      rfl
    simp only [real,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp [job], KLaunch.admits_of_check ha, va, ini, by simp [job]⟩
    · exact ⟨by simp [job], KLaunch.admits_of_check hm, vm, ini, by simp [job]⟩
    · exact ⟨by simp [job], KLaunch.admits_of_check hq, vq, ini, by simp [job]⟩
    · exact ⟨by simp [job], KLaunch.admits_of_check hk, vk, ini, by simp [job]⟩
    · exact ⟨by simp [job], KLaunch.admits_of_check hv, vk, ini, by simp [job]⟩
  · match i with
    | 0 | 1 | 2 | 3 | 4 => cases h; simp [real,job,List.range_succ]
    | _ + 5 => simp [real] at h

theorem example_call (a m q k : KDecoded)
    (ha : pre.checkAdmits a = true) (hm : main.checkAdmits m = true)
    (hq : (post .q).checkAdmits q = true) (hk : (post .k).checkAdmits k = true)
    (hv : (post .v).checkAdmits k = true)
    (va : ∀ v ∈ a.V.vars, v.space ≠ .global) (vm : ∀ v ∈ m.V.vars, v.space ≠ .global)
    (vq : ∀ v ∈ q.V.vars, v.space ≠ .global) (vk : ∀ v ∈ k.V.vars, v.space ≠ .global) :
    ∃ S, S.Admits [a,m,q,k] ∧ Contract S [a,m,q,k] :=
  ⟨_, recorded_call a m q k ha hm hq hk hv va vm vq vk⟩

end Lachesis.Backward
