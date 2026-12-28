import Kernels.FA4SplitContext.Schedule

/-! # A 256-query, 16,384-key call with uninitialized scratch and outputs -/

namespace Lachesis.FA4SplitContext
open Front

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

private def buffers : List Buffer :=
  [.q, .k, .v, .cuQ, .cuK, .counter, .blocks, .counts, .maps, .part, .logs, .out, .lse]

private theorem listed (x : Buffer) : x ∈ buffers := by cases x <;> decide

def ordinary : Call :=
  ⟨1, (256 * ·), (16384 * ·), fun x => 0x7f0000000000 + 2^28 * buffers.idxOf x⟩

theorem ordinary_schedule :
    ordinary.splits = 9 ∧ ordinary.grid = 144 ∧ ordinary.work = 512 ∧
    Call.quota ordinary.work = 64 ∧ ordinary.count 0 = 4 ∧ ordinary.tickets 1 = 64 := by
  decide +kernel

theorem quota_endpoints : Call.quota 127 = 15 ∧ Call.quota 8192 = 1024 := by
  decide +kernel

private def alloc (x : Buffer) : Alloc :=
  ⟨ordinary.base x, ordinary.bytes x, fun i => match x with
    | .q | .k | .v => some 0
    | .cuQ => some (if i = 5 then 1 else 0)
    | .cuK => some (if i = 5 then 64 else 0)
    | _ => none⟩

private def tensor (x : Buffer) (shape strides : List Nat) : Nat :=
  ordinary.base x + ((shape.zipIdx.map fun (n,j) => n * 2^(64+32*j)).sum) +
    ((strides.zipIdx.map fun (n,j) => n * 2^(64*((shape.length+1)/2+1+j))).sum)

private def prepare : KLaunch where
  arch := Env.b300
  grid := (1,1,1)
  block := (32,1,1)
  cluster := (1,1,1)
  dyn := 4
  allocs := buffers.map alloc
  args := [256,16384,0,tensor .cuQ [2] [],tensor .cuK [2] [],1,148,9,FA4Causal.power 7,128,FA4Causal.power 6,64,
    tensor .counter [1] [],tensor .blocks [1] [],tensor .counts [1] []]
  leader := fun _ _ _ => 0
  policy := fun _ => false

private def attend : KLaunch := { prepare with
  grid := (144,1,1)
  block := (512,1,1)
  dyn := 232448
  maps := ordinary.maps
  mapOf := fun y => (ordinary.maps[y]?).map Prod.snd
  args := [0,0,0,tensor .v [128,16384,16] [4096,256],tensor .maps [728,16] [16],
    tensor .part [256,128,16,9] [2048,128,524288],tensor .logs [256,16,9] [256,4096],
    tensor .cuQ [2] [],tensor .cuK [2] [],0,1,2,0x3e47c895,0,0,256,16,1,9,1280,
    tensor .cuQ [2] [],tensor .counts [1] [],ordinary.base .counter,9,tensor .counts [1] [],
    tensor .counter [1] []] }

private def merge : KLaunch := { prepare with
  grid := (512,1,1)
  block := (256,1,1)
  dyn := 17536
  args := [tensor .part [256,9,16] [2048,524288,128],tensor .logs [256,9,16] [4096,256],
    tensor .out [256,16] [2048,128],tensor .lse [256,16] [256],tensor .cuQ [2] [],
    tensor .counts [1] [],FA4Causal.power 8,256,FA4Causal.power 4,16,4096,1,0,tensor .cuQ [2] []] }

private def first (d : KDecoded) : Launched := { d, ℓ := prepare }
private def second (d : KDecoded) : Launched := { d, ℓ := attend, prereqs := [0] }
private def last (d : KDecoded) : Launched := { d, ℓ := merge, prereqs := [0,1] }

private theorem ordinary_host (p f a : KDecoded) :
    Host ordinary (first p) (second f) (last a) where
  stream := ⟨rfl,rfl,rfl⟩
  device := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  same := ⟨rfl,rfl⟩
  prepare := ⟨rfl,rfl,rfl,rfl⟩
  forward := ⟨rfl,rfl,rfl⟩
  combine := ⟨rfl,rfl,rfl,rfl⟩
  selection := by decide +kernel
  lengths := by
    refine ⟨rfl,rfl,fun b hb => ?_⟩
    change b < 1 at hb
    obtain rfl : b = 0 := by omega
    decide +kernel
  offsets := by
    intro b hb
    change b ≤ 1 at hb
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
      simp only [first] <;> decide +kernel
  arrays := by
    suffices h : ∀ x ∈ buffers, Call.alignment x ∣ ordinary.base x ∧
        prepare.Buffer (ordinary.base x) (ordinary.bytes x) from fun x => h x (listed x)
    unfold KLaunch.Buffer
    decide +kernel
  separate := by
    suffices h : ∀ x ∈ buffers, ∀ y ∈ buffers, x ≠ y →
        Apart (ordinary.base x) (ordinary.bytes x) (ordinary.base y) (ordinary.bytes y)
      from fun x y => h x (listed x) y (listed y)
    unfold Apart
    decide +kernel
  given := by
    intro x hx
    refine ⟨alloc x, List.mem_map.mpr ⟨x, listed x, rfl⟩, le_rfl, le_rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact fun _ _ => rfl
  values := by
    intro r hr h hh
    refine ⟨alloc .v, List.mem_map.mpr ⟨_, listed .v, rfl⟩, ?_, ?_, fun _ _ => rfl⟩
    · exact Nat.le_add_right _ _
    · change r < 16384 at hr
      change ordinary.base .v + (8192*r + 512*h) + 256 ≤ ordinary.base .v + (8192*16384-256)
      omega
  maps := rfl
  encodable := by
    intro b hb
    change b < 1 at hb
    obtain rfl : b = 0 := by omega
    exact ⟨2, by decide +kernel, rfl⟩
  schedulerArgs := by
    simp only [first]
    have h₇ : FA4Causal.Divides (prepare.arg 8) 128 := FA4Causal.power_divides 7 (by decide)
    have h₆ : FA4Causal.Divides (prepare.arg 10) 64 := FA4Causal.power_divides 6 (by decide)
    simp only [h₇, h₆, true_and]
    decide +kernel
  forwardArgs := by simp only [second]; decide +kernel
  combineArgs := by simp only [last]; decide +kernel

private def start (i : Nat) := (prepare.allocs[i]?).elim (fun _ => none) (·.init)

theorem ordinary_call (p f a : KDecoded)
    (hp : prepare.checkAdmits p = true) (hf : attend.checkAdmits f = true)
    (ha : merge.checkAdmits a = true)
    (vp : ∀ v ∈ p.V.vars, v.space ≠ .global) (vf : ∀ v ∈ f.V.vars, v.space ≠ .global)
    (va : ∀ v ∈ a.V.vars, v.space ≠ .global) :
    ∃ S, S.Admits [p,f,a] ∧ Contract S [p,f,a] := by
  refine ⟨⟨[first p, second f, last a], start⟩,
    ⟨by simp, fun j hj => ?_, fun i j h => ?_⟩, ⟨_,_,_,_,rfl,rfl,ordinary_host p f a⟩⟩
  · have sameStart : ∀ i A, prepare.allocs[i]? = some A → A.init = start i := by
      intro i A h
      simp [start, h]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · refine ⟨.head _, KLaunch.admits_of_check hp, vp, sameStart, by simp [first]⟩
    · refine ⟨.tail _ (.head _), KLaunch.admits_of_check hf, vf, sameStart, by simp [second]⟩
    · refine ⟨.tail _ (.tail _ (.head _)), KLaunch.admits_of_check ha, va, sameStart, by simp [last]⟩
  · match i with
    | 0 => cases h; simp [first]
    | 1 => cases h; simp [second,first]
    | 2 => cases h; simp [last,second,first]
    | _ + 3 => simp at h

end Lachesis.FA4SplitContext
