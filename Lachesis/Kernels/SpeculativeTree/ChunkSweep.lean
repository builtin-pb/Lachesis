import Kernels.SpeculativeTree.ChunkLocal
import Kernels.SpeculativeTree.ChunkShuffle

/-! # Warp reductions for the two chunk sum planes -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {x : Batch} {t : S.Thread} {T : LaneTrack x t}
  {i j a : Nat} {rs : List (Nat × Record)}

def swept (d : Sweep) (t : S.Thread) (j m pc : Nat) : List (Nat × Record) :=
  (List.range 5).map fun i =>
    (j+4*i,Dispatch.ballot (S:=S) t (m+i) (pc+4*i) (d.step i % 2^32) (d.told i))

private theorem pack {tid v₀ v₁ v₂ v₃ v₄ v₅ : Nat} {a b c d e : Told}
    (h₀ : Down tid 1 v₀ a v₁) (h₁ : Down tid 2 v₁ b v₂) (h₂ : Down tid 4 v₂ c v₃)
    (h₃ : Down tid 8 v₃ d v₄) (h₄ : Down tid 16 v₄ e v₅) :
    Sweep.Fits ⟨fun n => [a,b,c,d,e].getD n .all,
      fun n => [v₀,v₁,v₂,v₃,v₄,v₅].getD n 0⟩ tid v₀ := by
  refine ⟨rfl,?_⟩
  intro n hn
  interval_cases n
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

def before2 (x : Batch) (t : S.Thread) (a : Nat) : Regs :=
  [(99,a),(77,t.2.2.val%32),(104,1024+4*(t.2.2.val/32))] ++ tagged x t

def bank (x : Batch) (t : S.Thread) (a : Nat) : Regs :=
  [(167,ind (t.2.2.val%32 ≠ 0)),(99,a),(77,t.2.2.val%32),
    (104,1024+4*(t.2.2.val/32))] ++ copied x t

set_option maxHeartbeats 1600000 in
theorem first_sweep (p : T.Walk i j 74 0 (clamped x t) rs)
    (h : OfText (S.prog.env t) chunkText.line 293 0) :
    ∃ d : Sweep, d.Fits t.2.2.val (pair x t) ∧
      T.Walk i (j+26) 100 5 ((99,d.step 5)::(77,t.2.2.val%32)::copied x t)
        (rs ++ swept d t (j+7) 0 81) := by
  let z := off x t
  let r := weights x (batch x t)
  have hr : ∀ n, r n ≤ 0x7f800000 := residual_le _ _ _
  have q := add_step p.resume h rfl rfl rfl (hr z) (hr (z+1))
  have q := add_step q h rfl rfl rfl (hr (z+2)) (hr (z+3))
  have q := add_step q h rfl rfl rfl ((sum_word (hr z) (hr (z+1))).1)
    ((sum_word (hr (z+2)) (hr (z+3))).1)
  have q := q.alu (ns:=[t.2.2.val%32]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[1]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[31]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[full]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u0,v1,_,_,e0,q⟩ := down q h rfl rfl rfl rfl (v:=pair x t) (k:=1)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v1]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[2]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u1,v2,_,_,e1,q⟩ := down q h rfl rfl rfl rfl (v:=v1) (k:=2)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v2]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[4]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u2,v3,_,_,e2,q⟩ := down q h rfl rfl rfl rfl (v:=v2) (k:=4)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v3]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[8]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u3,v4,_,_,e3,q⟩ := down q h rfl rfl rfl rfl (v:=v3) (k:=8)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v4]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[16]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u4,v5,_,_,e4,q⟩ := down q h rfl rfl rfl rfl (v:=v4) (k:=16)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v5]) h rfl rfl rfl rfl rfl (a_mov _)
  exact ⟨_,pack e0 e1 e2 e3 e4,p.join (q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

set_option maxHeartbeats 1600000 in
theorem second_sweep (p : T.Walk i j 152 7 (bank x t a) rs)
    (h : OfText (S.prog.env t) chunkText.line 293 0) :
    ∃ d : Sweep, d.Fits t.2.2.val (pair x t) ∧
      T.Walk i (j+25) 177 12 ((192,d.step 5)::(167,ind (t.2.2.val%32 ≠ 0))::before2 x t a)
        (rs ++ swept d t (j+6) 7 158) := by
  let z := off x t
  let r := weights x (batch x t)
  have hr : ∀ n, r n ≤ 0x7f800000 := residual_le _ _ _
  have q := add_step p.resume h rfl rfl rfl (hr z) (hr (z+1))
  have q := add_step q h rfl rfl rfl (hr (z+2)) (hr (z+3))
  have q := add_step q h rfl rfl rfl ((sum_word (hr z) (hr (z+1))).1)
    ((sum_word (hr (z+2)) (hr (z+3))).1)
  have q := q.alu (ns:=[1]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[31]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[full]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u0,v1,_,_,e0,q⟩ := down q h rfl rfl rfl rfl (v:=pair x t) (k:=1)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v1]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[2]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u1,v2,_,_,e1,q⟩ := down q h rfl rfl rfl rfl (v:=v1) (k:=2)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v2]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[4]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u2,v3,_,_,e2,q⟩ := down q h rfl rfl rfl rfl (v:=v2) (k:=4)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v3]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[8]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u3,v4,_,_,e3,q⟩ := down q h rfl rfl rfl rfl (v:=v3) (k:=8)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v4]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[16]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨u4,v5,_,_,e4,q⟩ := down q h rfl rfl rfl rfl (v:=v4) (k:=16)
    rfl rfl rfl rfl (by decide)
  have q := q.alu (ns:=[v5]) h rfl rfl rfl rfl rfl (a_mov _)
  exact ⟨_,pack e0 e1 e2 e3 e4,p.join (q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

end Lachesis.SpeculativeTree.Chunk
