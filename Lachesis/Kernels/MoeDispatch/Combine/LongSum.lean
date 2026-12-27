import Kernels.MoeDispatch.Combine.LongLast

/-! # The end of the eight-input branch

No warp exchange executes. Zero rank bits and a source count below
seventeen skip both shuffle groups. Every lane stores a whole vector. -/

namespace Lachesis.Dispatch.Combine.Long
open Front Lachesis.Flow
open AllReduce (Track Record Location)

def ready (out : Nat → Nat) (p : Nat) : Regs :=
  [(539,p),(540,out 0),(541,out 1),(542,out 2),(543,out 3)]

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {m i n y a : Nat} {src : Nat → Nat → Nat}

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem sum (h : OfText e combineText.line Site.combineEnd 0)
    (hn : 2 < n) (hn' : n ≤ 8) (hs : padded n src) (ha : a < 896) (hy : y+16*a < 2^64)
    (p : T.Walk i i 337 m (loaded src ++ (197,16*a)::head n y a) []) :
    ∃ v, Packed n src v ∧
      T.Walk i (i+138) 559 m (ready v (y+16*a) ++ head n y a) [] := by
  obtain ⟨l,g,hg,p⟩ := sums h hn hs p
  have p := p.branch (w:=1) h rfl rfl rfl
  rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
  have p := p.alu (ns:=[n,17]) (w:=1) h rfl rfl rfl rfl rfl (by rw [a_ltu]; exact ind_one (by omega))
  have p := p.branch (w:=1) h rfl rfl rfl
  rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
  have p := p.alu (ns:=[16*a,14336]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by decide),toInt_small (by omega)]; exact ind_zero (by omega))
  have p := p.alu (ns:=[0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.alu (ns:=[16*a]) (w:=16*a) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have p := p.alu (ns:=[y,16*a]) (w:=y+16*a) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hy)
  obtain ⟨v₀,h₀,p⟩ := p.float (ns:=[g 0,l 0]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v₁,h₁,p⟩ := p.float (ns:=[g 1,l 1]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v₂,h₂,p⟩ := p.float (ns:=[g 2,l 2]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v₃,h₃,p⟩ := p.float (ns:=[g 3,l 3]) h rfl rfl rfl rfl (by decide)
  let v (k : Nat) := [v₀,v₁,v₂,v₃].getD k 0
  refine ⟨v,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  intro w hw
  refine ⟨_,_,(hg w hw).1,(hg w hw).2,?_⟩
  interval_cases w
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

end Lachesis.Dispatch.Combine.Long
#print axioms Lachesis.Dispatch.Combine.Long.sum
