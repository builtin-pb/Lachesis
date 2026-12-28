import Kernels.SpeculativeTree.Spec
import Proofs.Kit.Sample
import Kernels.SpeculativeTree.BufferWord

namespace Lachesis.SpeculativeTree
open Front

/-! ## A sampled Llama-3.1-8B-Instruct request

Three draft steps, top four, sixteen nodes. Coin 3/8 rejects 1 and takes 2.
At node 2 it misses 9, 10, 11, 12. Only token 128255 has residual weight.
This exercises the last, short chunk. -/

private def exampleTree : Tree where
  children
    | 0 => [1,2,3,4]
    | 1 => [5,6,7,8]
    | 2 => [9,10,11,12]
    | 3 => [13,14,15]
    | _ => []
  token := id
  prob p z :=
    if p = 0 then if 1 ≤ z ∧ z ≤ 4 then 0x3e800000 else 0
    else if p = 2 then if z = 9 then 0x3e800000 else if z = 128255 then 0x3f400000 else 0
    else if z = 0 then 0x3f800000 else 0

private def views : List Tensor :=
  [.metadata,.sums,.valid,.predict,.path,.count,.candidate,.index,.child,.sibling,
   .coins,.target,.draft,.finalCoin]

def exampleBatch : Batch where
  size := 1
  nodes := 16
  depth := 4
  vocab := 128256
  single := 0x3f800000
  acc := 0x3f800000
  ptr a := (views.idxOf a + 1) * 2^24
  tree _ := exampleTree
  coin _ i := if i = 16 then 0x3f000000 else 0x3ec00000

private def exampleWord (i : Nat) : Tensor → Option Nat
  | .metadata | .sums | .valid | .count => none
  | .predict | .draft => some 0
  | .path => some (2^32 - 1)
  | .candidate | .index => some i
  | .child => some ((exampleTree.children i).headD (2^64 - 1))
  | .sibling => some (if i ∈ [0,4,8,12,15] then 2^64 - 1 else i+1)
  | .coins => some (exampleBatch.coin 0 i)
  | .finalCoin => some (exampleBatch.coin 0 16)
  | .target => some (exampleTree.prob (i / exampleBatch.vocab) (i % exampleBatch.vocab))

private def allocation (a : Tensor) : Alloc :=
  ⟨exampleBatch.ptr a, exampleBatch.bytes a, fun k =>
    (exampleWord (k / a.width) a).map fun w => Fin.ofNat 256 (w / 256^(k % a.width))⟩

private def allocations : List Alloc := views.map allocation

def sample (dw dc df : KDecoded) : Launches where
  init m k := (allocations[if m < 3 then m else 3 + (Nat.unpair (m-3)).2]?).bind (·.init k)
  launches :=
    let a : KLaunch := {
      grid := (1,1,1), block := (32,1,1), dyn := 0, args := exampleBatch.walkArgs
      allocs := allocations, arch := Env.b300, leader := fun _ _ _ => 0, policy := fun _ => false }
    let b := { a with grid := (32,1,1), block := (1024,1,1), dyn := 2080, args := exampleBatch.chunkArgs }
    let c := { b with grid := (1,1,1), args := exampleBatch.finalArgs }
    [{ d := dw, ℓ := a, memory := memory 0 },
     { d := dc, ℓ := b, memory := memory 0, inFlight := [0] },
     { d := df, ℓ := c, memory := memory 0, inFlight := [0,1] }]

private theorem listed (a : Tensor) : a ∈ views := by cases a <;> decide

private theorem sample_holds {k : KLaunch} (hk : k.allocs = allocations) (a : Tensor)
    (i w : Nat) (hi : i < exampleBatch.length a) (hw : exampleWord i a = some w) :
    k.Holds (exampleBatch.addr a i) a.width w := by
  refine ⟨allocation a, hk ▸ List.mem_map.mpr ⟨a, listed a, rfl⟩, Nat.le_add_right .., ?_, ?_⟩
  · unfold Batch.addr
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  · intro j hj
    change (((exampleWord ((exampleBatch.ptr a + a.width*i - exampleBatch.ptr a + j) / a.width) a).map
      fun v => Fin.ofNat 256 (v / 256^((exampleBatch.ptr a + a.width*i - exampleBatch.ptr a + j) % a.width))).map
      Fin.val) = _
    have hp : 0 < a.width := Nat.zero_lt_of_lt hj
    rw [Nat.add_sub_cancel_left, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj, hw]
    rfl

private theorem host_word {k : KLaunch} {d : KDecoded} (ha : k.Admits d)
    {p w : Nat} (h : k.Holds p 4 w) (hw : w < 2^32) : w = k.word p :=
  (Nat.mod_eq_of_lt hw).symm.trans (word_of_holds ha h)

private theorem valid : exampleTree.Valid 16 128256 := by
  refine ⟨by decide +kernel, id, ?_⟩
  suffices h : ∀ p ∈ List.range 16, ∀ i ∈ exampleTree.children p,
      0 < i ∧ i < 16 ∧ p < i ∧ i < 128256 from
    fun p hp => h p (List.mem_range.mpr hp)
  decide +kernel

private theorem links {k : KLaunch} (hk : k.allocs = allocations) (p : Nat) (hp : p < 16) :
    exampleBatch.Links k 0 (exampleBatch.addr .child p) (exampleTree.children p) := by
  have child := sample_holds hk .child p ((exampleTree.children p).headD (2^64 - 1)) hp rfl
  have sib := sample_holds hk .sibling
  match p with
  | 0 | 1 | 2 =>
    exact ⟨child, sib _ _ (by decide) rfl, sib _ _ (by decide) rfl,
      sib _ _ (by decide) rfl, sib _ _ (by decide) rfl⟩
  | 3 => exact ⟨child, sib _ _ (by decide) rfl, sib _ _ (by decide) rfl, sib _ _ (by decide) rfl⟩
  | _ + 4 => exact child

private theorem sample_inputs {k : KLaunch} {d : KDecoded} (hk : k.allocs = allocations)
    (ha : k.Admits d) : exampleBatch.Inputs k where
  batch := by decide
  width := by decide
  depth := by decide
  thresholds := by decide
  buffers := by
    intro a
    exact ⟨by cases a <;> decide, by cases a <;> decide,
      allocation a, hk ▸ List.mem_map.mpr ⟨a, listed a, rfl⟩, le_rfl, le_rfl⟩
  vectors := by decide
  separate := by
    suffices h : ∀ a ∈ views, ∀ b ∈ views, a ≠ b →
        Apart (exampleBatch.ptr a) (exampleBatch.bytes a) (exampleBatch.ptr b) (exampleBatch.bytes b)
      from fun a b => h a (listed a) b (listed b)
    unfold Apart
    decide +kernel
  cache := by rw [hk]; rfl
  written := by
    intro a hat
    refine ⟨allocation a, hk ▸ List.mem_map.mpr ⟨a, listed a, rfl⟩, le_rfl, le_rfl, ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hat
    rcases hat with rfl | rfl | rfl <;> exact fun _ _ => rfl
  target := by
    intro b hb i hi z hz
    change b < 1 at hb
    obtain rfl : b = 0 := by omega
    change i < 16 at hi
    change z < 128256 at hz
    simp only [Batch.cell,Batch.row,Nat.zero_mul,Nat.zero_add]
    change exampleTree.prob i z = k.word (exampleBatch.addr .target (i * 128256 + z))
    refine host_word ha (sample_holds hk .target _ _ ?_ ?_) ?_
    · change i*128256 + z < 16*128256
      omega
    · change some (exampleTree.prob ((i*128256+z)/128256) ((i*128256+z)%128256)) = _
      rw [Nat.mul_comm i,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hz,Nat.add_zero,
        Nat.mul_add_mod,Nat.mod_eq_of_lt hz]
    · simp only [exampleTree]
      split_ifs <;> decide
  zero i hi := sample_holds hk .draft i _ hi rfl
  predict i hi := sample_holds hk .predict i _ hi rfl
  path i hi := sample_holds hk .path i _ hi rfl
  trees _ _ := valid
  indices i hi := sample_holds hk .index i _ hi rfl
  children := by
    intro b hb p hp
    change b < 1 at hb
    obtain rfl : b = 0 := by omega
    simp only [Batch.row,Nat.zero_mul,Nat.zero_add]
    exact links hk p hp
  labels := by
    intro b hb p hp i hi
    change b < 1 at hb
    obtain rfl : b = 0 := by omega
    simp only [Batch.row,Nat.zero_mul,Nat.zero_add]
    exact sample_holds hk .candidate i _ (valid.acyclic.choose_spec _ hp _ hi).2.1 rfl
  coins := by
    intro b hb i hi
    change b < 1 at hb
    obtain rfl : b = 0 := by omega
    simp only [Batch.row,Nat.zero_mul,Nat.zero_add]
    refine host_word ha (sample_holds hk .coins i _ hi rfl) ?_
    simp only [exampleBatch]
    split <;> decide
  finalCoin := by
    intro b hb
    change b < 1 at hb
    obtain rfl : b = 0 := by omega
    exact host_word ha (sample_holds hk .finalCoin 0 _ (by decide) rfl) (by decide)

private theorem initial (a b c : KDecoded) (j : Nat) (A : Alloc)
    (hj : allocations[j]? = some A) :
    A.init = (sample a b c).init (memory 0 j) := by
  have inv : (if memory 0 j < 3 then memory 0 j else 3 + (Nat.unpair (memory 0 j-3)).2) = j := by
    by_cases h : j < 3
    · simp [memory,h]
    · simp [memory,h,Nat.add_sub_of_le (Nat.le_of_not_lt h)]
  funext i
  simp only [sample,inv,hj,Option.bind_some]

theorem sample_call_of_check (a b c : KDecoded)
    (check : ∀ g ∈ (sample a b c).launches,
      g.ℓ.checkAdmits g.d = true ∧ ∀ v ∈ g.d.V.vars, v.space ≠ .global) :
    let S := sample a b c
    S.Admits [a,b,c] ∧ Stream S [a,b,c] 1 (fun _ => exampleBatch) := by
  refine ⟨⟨by simp [sample], fun g hg => ?_, fun i g hi => ?_⟩, rfl, fun j hj => ?_⟩
  · obtain ⟨had,hv⟩ := check g hg
    refine ⟨?_, KLaunch.admits_of_check had, hv, ?_, ?_⟩ <;>
      simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at hg <;>
      rcases hg with rfl | rfl | rfl <;> first | exact initial a b c | simp
  · match i with
    | 0 | 1 | 2 => cases hi; simp [sample]
    | _ + 3 => simp [sample] at hi
  · obtain rfl : j = 0 := by omega
    refine ⟨rfl, _, _, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ⟨rfl,rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl⟩, ?_⟩
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl <;> rfl
    · exact sample_inputs rfl (KLaunch.admits_of_check (check _ (.head _)).1)

end Lachesis.SpeculativeTree
