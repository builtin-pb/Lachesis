import Kernels.DeepSeekRouter.Contract
import Kernels.DeepSeekRouter.Text
import Proofs.Kit.Sample

/-! # Eight tokens, tiles of eight, on the two actual grids

An admission witness in each format. All input words are zero and all eleven
allocations are shared by the launches. -/

namespace Lachesis.Router
open Front

def texts (g : Gate) : List String :=
  [match g with | .fp32 => fp32 | .bf16 => bf16, cluster]

noncomputable def programs (g : Gate) : List KDecoded :=
  [match g with | .fp32 => fp32.program | .bf16 => bf16.program, cluster.program]

theorem decoded (g : Gate) :
    (texts g).mapM (decodeKernelText · (dependent := true)) = .ok (programs g) := by
  cases g <;> simp only [texts, List.mapM_cons, List.mapM_nil, fp32.decoded, bf16.decoded,
    cluster.decoded] <;> rfl

theorem marked (g : Gate) (d : KDecoded) (h : d ∈ programs g) :
    d.warned.unfused = 0 ∧ d.warned.guardedUni = 0 := by
  cases g <;> simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

private def buffers : List Arr :=
  [.scratch, .padded, .placeOf, .tokenAt, .batch, .limit, .tiles, .weight, .logits, .packed, .bias]

private theorem listed (x : Arr) : x ∈ buffers := by cases x <;> decide

private def argument (g : Gate) (main : Bool) : Nat :=
  let numbers : List (Nat × Nat) :=
    [(0, 1), (1, 1), (96, 8), (100, 256), (104, 3), (108, 8), (120, 256), (132, 8),
     (136, 8), (184, 0x102008), (188, 8), (192, 32), (196, 4), (200, 8), (204, 0x80000001),
     (208, 2), (212, 1), (216, g.scale), (220, 0x1e3ce508)]
  let addresses : List (Nat × Nat) := buffers.zipIdx.map fun (x, i) =>
    (x.offset, if x = Arr.scratch ∧ main = false then 0 else 0x7f0000000000 + 2 ^ 20 * i)
  ((numbers ++ addresses).map fun p => p.2 * 256 ^ p.1).sum

def sample (g : Gate) (main : Bool) : KLaunch where
  arch := Env.b300
  grid := (8, 1, 1)
  block := (256, 1, 1)
  cluster := (if main then 1 else 8, 1, 1)
  dyn := 0
  args := [argument g main]
  allocs := buffers.zipIdx.map fun (x, i) =>
    ⟨0x7f0000000000 + 2 ^ 20 * i, x.width g * (match x with
      | .scratch => 512 | .tokenAt => 513 | .logits => 2048 | .bias => 256
      | .padded | .tiles => 1 | _ => 64), fun _ => some 0⟩
  leader := fun _ _ _ => 0
  policy := fun _ => false

private def start (g : Gate) (i : Nat) :=
  ((sample g true).allocs[i]?).elim (fun _ => none) (·.init)

private theorem args_ok (g : Gate) (main : Bool) :
    Params g (sample g true) (sample g main) main := by
  constructor
  · cases main <;> cases g <;> decide +kernel
  · intro x
    cases main <;> cases x <;> cases g <;> decide +kernel
  all_goals cases main <;> cases g <;> decide +kernel

private def producer (g : Gate) (d : KDecoded) : Launched := { d, ℓ := sample g true }
private def consumer (g : Gate) (d : KDecoded) : Launched := { d, ℓ := sample g false, inFlight := [0] }

private theorem call_ok (g : Gate) (a b : KDecoded) :
    Call g (producer g a) (consumer g b) where
  stream := by exact ⟨rfl, rfl, rfl, rfl⟩
  device := by
    intro j h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, rfl, rfl, rfl⟩
    cases List.mem_singleton.mp h
    exact ⟨rfl, rfl, rfl, rfl⟩
  blocks := by
    intro j h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, rfl, rfl⟩
    cases List.mem_singleton.mp h
    exact ⟨rfl, rfl, rfl⟩
  main := by simp only [producer]; cases g <;> decide +kernel
  cluster := ⟨rfl, rfl⟩
  tokens := by change 1 ≤ rows (sample g true) ∧ rows (sample g true) ≤ 256; cases g <;> decide +kernel
  tactic := by simp only [producer]; cases g <;> decide +kernel
  selectArgs := args_ok g true
  clusterArgs := args_ok g false
  same := rfl
  arrays := by
    suffices h : ∀ x ∈ buffers, x.addr (sample g true) ≠ 0 ∧ x.width g ∣ x.addr (sample g true) ∧
        (sample g true).Buffer (x.addr (sample g true)) (x.bytes g (sample g true)) from fun x => h x (listed x)
    unfold KLaunch.Buffer
    cases g <;> decide +kernel
  separate := by
    let k := sample g true
    suffices h : ∀ x ∈ buffers, ∀ y ∈ buffers, x ≠ y → Apart (x.addr k) (x.bytes g k) (y.addr k) (y.bytes g k)
      from fun x y => h x (listed x) y (listed y)
    unfold Apart
    dsimp only [k]
    cases g <;> decide +kernel
  given := by
    intro x _
    obtain ⟨A, hm, hb⟩ := ((show ∀ z ∈ buffers, (sample g true).Buffer (z.addr (sample g true))
        (z.bytes g (sample g true)) by unfold KLaunch.Buffer; cases g <;> decide +kernel) x (listed x))
    refine ⟨A, hm, hb.1, hb.2, ?_⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
    exact fun _ _ => rfl

private theorem example_call (g : Gate) (a b : KDecoded)
    (ha : (sample g true).checkAdmits a = true) (hb : (sample g false).checkAdmits b = true)
    (va : ∀ v ∈ a.V.vars, v.space ≠ .global) (vb : ∀ v ∈ b.V.vars, v.space ≠ .global) :
    ∃ S, S.Admits [a, b] ∧ Contract g S [a, b] := by
  refine ⟨⟨[producer g a, consumer g b], start g⟩, ⟨by simp, fun j hj => ?_, fun i j h => ?_⟩,
    ⟨_, _, rfl, rfl, call_ok g a b⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · refine ⟨.head _, KLaunch.admits_of_check ha, va, fun i A h => ?_, by simp [producer]⟩
      change (sample g true).allocs[i]? = some A at h
      unfold start
      change A.init = ((sample g true).allocs[i]?).elim _ _
      rw [h]
      rfl
    · refine ⟨.tail _ (.head _), KLaunch.admits_of_check hb, vb, fun i A h => ?_, by simp [consumer]⟩
      change (sample g true).allocs[i]? = some A at h
      unfold start
      change A.init = ((sample g true).allocs[i]?).elim _ _
      rw [h]
      rfl
  · match i with
    | 0 => cases h; simp [producer]
    | 1 => cases h; simp [consumer, producer]
    | _ + 2 => simp at h

/-- Both actual producer and cluster pairs accept an eight-token call. -/
theorem real_is (g : Gate) : ∃ S, S.Admits (programs g) ∧ Contract g S (programs g) := by
  cases g <;> apply example_call <;> decide +kernel

end Lachesis.Router
#print axioms Lachesis.Router.real_is

#print axioms Lachesis.Router.decoded
#print axioms Lachesis.Router.marked
