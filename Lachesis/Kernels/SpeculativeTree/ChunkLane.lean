import Kernels.SpeculativeTree.ChunkFloat

/-! # Subtract, clamp and tag four local words -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Flow
open Lachesis.Float

variable {a b c : Nat}
set_option maxRecDepth 4096

def gtZero : AluOp := .fsetp ⟨false,false,true,false⟩ f32 false 1

theorem positive (a : Nat) : gtZero.apply [a,0] = ind (below 0 a) := by
  have hc : (f32.ex false a).cmp (f32.ex false 0) =
      ((f32.ex false 0).cmp (f32.ex false a)).map Ordering.swap := by
    suffices ∀ x y : Ex, y.cmp x = (x.cmp y).map Ordering.swap from this _ _
    intro x y
    cases x <;> cases y <;> simp only [Ex.cmp,Option.map_none,Option.map_some,Option.some.injEq]
    · rename_i s t; cases s <;> cases t <;> rfl
    · split <;> rfl
    · split <;> rfl
    · rw [min_comm]; exact Std.OrientedCmp.eq_swap
  change (if (⟨false,false,true,false⟩ : Rel).holds ((f32.ex false a).cmp (f32.ex false 0))
    then 1 else 0) = _
  rw [hc,below]
  rcases (f32.ex false 0).cmp (f32.ex false a) with _|_|_|_ <;> rfl

theorem keep_positive (ha : a ≤ 0x7f800000) :
    AluOp.selp.apply [a,0,ind (below 0 a)] = a := by
  rw [a_sel_ind]
  split
  · rfl
  next h =>
    rcases ha.eq_or_lt with rfl|hlt
    · contradiction
    obtain ⟨fin,pos⟩ := unsigned_fin hlt
    rw [below_zero_iff fin,not_lt] at h
    have hzero : value a = 0 := le_antisymm h pos
    have e := add_exact (by decide : 0 < 0x7f800000) hlt (by decide : 0 < 0x7f800000)
      (by rw [hzero,add_zero])
    rw [sum_zero ha] at e
    exact e.symm

theorem tag (x : Batch) (b i : Nat) :
    AluOp.selp.apply [if i < x.vocab then i else 2^32-1,2^32-1,
      ind (below 0 (weights x b i))] = key (weights x b) i := by
  rw [a_sel_ind,key]
  by_cases h : i < x.vocab
  · rw [ite_eq_left h]
  rw [weights,residual,ite_eq_right h,ite_eq_right (by decide : ¬below 0 0),
    ite_eq_right (by decide : ¬below 0 0)]

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good} {lines : Nat → Flow.Line} {count : Nat}
  {i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)} {s t r w x y z : Nat}

theorem difference (p : T.Walk i j pc m b rs) (h : OfText e lines count 0)
    (hp : Nat.blt (pc+1) count = true)
    (hc : lines pc = (none,.alu (.flt .sub f32 1 .rn false false) r [.reg s,.reg t]))
    (hc' : lines (pc+1) =
      (none,.alu (.flt (.pick true false 2) f32 1 .rn false false) w [.reg r,.imm 0]))
    (hv : vals 0 b [.reg s,.reg t] = some [x,y])
    (hz : fp (.pick true false 2) (fp .sub x y) 0 = z) :
    ∃ q, T.Walk i (j+2) (pc+2) m ((w,z)::(r,q)::b) rs := by
  obtain ⟨q,hq,p⟩ := p.any h (Nat.blt_eq.mpr (Nat.lt_of_succ_lt (Nat.blt_eq.mp hp)))
    hc hv rfl (AluOp.exists_gives_f32 .sub .rn false false _)
  obtain ⟨v,hw,p⟩ := p.any (ns:=[q,0]) h hp hc' (by simp [vals,opd]) rfl
    (AluOp.exists_gives_f32 (.pick true false 2) .rn false false _)
  have he := (pick_gives (Loop.ex_fp hq rfl rfl) hw).trans hz
  rw [he] at p
  exact ⟨q,p⟩

theorem pick_again (p : T.Walk i j pc m b rs) (h : OfText e lines count 0)
    (hp : Nat.blt pc count = true)
    (hc : lines pc =
      (none,.alu (.flt (.pick true false 2) f32 1 .rn false false) w [.reg r,.imm 0]))
    (hv : b.lookup r = some a) (ha : a ≤ 0x7f800000) :
    T.Walk i (j+1) (pc+1) m ((w,a)::b) rs := by
  obtain ⟨v,hw,p⟩ := p.any (ns:=[a,0]) h hp hc (by simp [vals,opd,hv]) rfl
    (AluOp.exists_gives_f32 (.pick true false 2) .rn false false _)
  rw [(pick_gives rfl hw).trans (pick_id ha)] at p
  exact p

theorem add_step (p : T.Walk i j pc m b rs) (h : OfText e lines count 0)
    (hp : Nat.blt pc count = true)
    (hc : lines pc = (none,.alu add w [.reg s,.reg t]))
    (hv : vals 0 b [.reg s,.reg t] = some [x,y])
    (hx : x ≤ 0x7f800000) (hy : y ≤ 0x7f800000) :
    T.Walk i (j+1) (pc+1) m ((w,fp .add x y)::b) rs := by
  obtain ⟨v,hw,p⟩ := p.any h hp hc hv rfl (AluOp.exists_gives_f32 .add .rn false false _)
  rw [(sum_word hx hy).2.2 v hw] at p
  exact p

end Lachesis.SpeculativeTree.Chunk
