import Kernels.SpeculativeTree.LoopCore
import Kernels.SpeculativeTree.LoopFloat

/-! The two branches to rejection at PCs 70 and 75. -/

namespace Lachesis.SpeculativeTree.Loop
open Front Flow AllReduce
open Lachesis.Float (f32)
variable {L : Type} {e : Env Reg L} {allow : StepOut L → Prop} {T : Track e allow}
  {x : Batch} {b p j i a A k : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- PC 68 adds every weight. Only a strictly positive one reaches
the division, where the comparison uses the parent's own coin. -/
theorem choice (h : OfText e walkText.line 134 0)
    (hs : f32.ord x.single ∈ Set.Icc 0 0x3f800000)
    (ha : f32.ex false a = f32.ex false A)
    (P : T.Walk k k 68 0 (loaded x b p j i a) []) :
    let q := (x.tree b).prob p ((x.tree b).token i)
    let s := fp .add A q
    let test := below 0 q && (below (x.coin b p) (fp .div s x.acc) || !below q x.single)
    ∃ l w, l ≤ k+8 ∧ f32.ex false w = f32.ex false s ∧
      T.Walk k l (if test then 76 else 97) 0 (loaded x b p j i w) [] := by
  let q := (x.tree b).prob p ((x.tree b).token i)
  let s := fp .add A q
  let cut := fp .div s x.acc
  let c := x.coin b p
  obtain ⟨w,hw,P⟩ := P.any (ns := [a,q]) h rfl rfl rfl rfl
    (AluOp.exists_gives_f32 .add .rn false false _)
  have hsum : f32.ex false w = f32.ex false s := ex_fp hw ha rfl
  have P := P.alu (ns := [q,0]) h rfl rfl rfl rfl rfl (check_positive q)
  have P := P.branch (w := if below 0 q then 0 else 1) h rfl rfl rfl
  change ∃ l w, l ≤ k+8 ∧ f32.ex false w = f32.ex false s ∧
    T.Walk k l (if below 0 q && (below c cut || !below q x.single) then 76 else 97)
      0 (loaded x b p j i w) []
  cases hq : below 0 q with
  | false =>
    rw [hq] at P
    exact ⟨k+3,w,by omega,hsum,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  | true =>
    rw [hq] at P
    obtain ⟨y,hy,P⟩ := P.any (ns := [w,x.acc]) h rfl rfl rfl rfl
      (AluOp.exists_gives_f32 .div .rn false false _)
    have hd : f32.ex false y = f32.ex false cut := ex_fp hy hsum rfl
    have P := P.alu (ns := [c,y]) h rfl rfl rfl rfl rfl (check_coin c hd)
    have P := P.alu (ns := [q,x.single]) h rfl rfl rfl rfl rfl (check_single hs hq)
    have P := P.alu (ns := [if below q x.single then 1 else 0, if below c cut then 0 else 1])
      h rfl rfl rfl rfl rfl (reject_bit _ _ _ _)
    have P := P.branch (w := if below c cut || !below q x.single then 0 else 1) h rfl rfl rfl
    have P := P.keep (loaded x b p j i w) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    refine ⟨k+8,w,le_rfl,hsum,?_⟩
    cases e : below c cut || !below q x.single <;> rw [e] at P <;> exact P

/-- PC 106 increments the loop counter even on failure. The zero
continue flag forces the final branch to fall through. -/
theorem stopped_branch (h : OfText e walkText.line 134 0)
    (P : T.Walk k k 106 0 (stopped x b p j) []) :
    T.Walk k (k+4) 110 0 (afterLoop x b p j) [] := by
  let z := (j+1+1)%2^32
  let flag := ind (z%2^32 < x.depth%2^32)
  have P := P.alu (ns := [j+1,1]) (w := z) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns := [z,x.depth]) (w := flag) h rfl rfl rfl rfl rfl (a_ltu _ _)
  have hz : (AluOp.and 1).apply [0,flag] = 0 := by
    unfold flag ind
    split <;> rfl
  have P := P.alu (ns := [0,flag]) h rfl rfl rfl rfl rfl hz
  have P := P.branch (w := 0) h rfl rfl rfl
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Loop
