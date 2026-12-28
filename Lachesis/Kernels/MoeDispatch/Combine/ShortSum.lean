import Kernels.MoeDispatch.Combine.Theory
import Kernels.MoeDispatch.Sites
import Kernels.AllReduce.Actions
import Proofs.Kit.Flow.Arith

/-! # The two-input branch of combine

Unpack each 32-bit word into two BF16 values before widening. The output
address is formed in the middle of these sums, by shifting the byte
offset right one bit and multiplying it by two again. -/

namespace Lachesis.Dispatch.Combine.Short
open Front Lachesis.Flow
open AllReduce (Track Record Location)

def head (n out a : Nat) : Regs :=
  [(11,14336),(82,out),(85,n),(87,16*a),(91,0),(93,4096)]

def loaded (src : Nat → Nat → Nat) : Regs :=
  [(98,src 0 0),(97,src 0 1),(96,src 0 2),(95,src 0 3),
   (102,src 1 0),(101,src 1 1),(100,src 1 2),(99,src 1 3)]

def ready (out : Nat → Nat) (p : Nat) : Regs :=
  [(151,p),(152,out 0),(153,out 1),(154,out 2),(155,out 3)]

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {m i n y a : Nat} {src : Nat → Nat → Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

theorem halve (ha : a < 896) : AluOp.apply (.shr 32 true) [16*a,1] = 8*a := by
  change ofInt 32 (toInt 32 (16*a) / 2) = _
  rw [toInt_small (by omega),show ((↑(16*a):Int)/2) = ↑(8*a) by omega]
  exact ofInt_nat (by omega)

theorem sum (h : OfText e combineText.line Site.combineEnd 0)
    (hn : n ≤ 2) (hs : padded n src) (ha : a < 896) (hy : y+16*a < 2^64)
    (p : T.Walk i i 136 m (loaded src ++ head n y a) []) :
    ∃ v, Packed n src v ∧
      T.Walk i (i+39) 175 m (ready v (y+16*a) ++ head n y a) [] := by
  have p := p.unpack (v:=src 0 0) h rfl rfl rfl
  obtain ⟨v111,h111,p⟩ := p.float (ns:=[bits (src 0 0) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 1 0) h rfl rfl rfl
  obtain ⟨v114,h114,p⟩ := p.float (ns:=[bits (src 1 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v115,h115,p⟩ := p.float (ns:=[v111,v114]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v116,h116,p⟩ := p.float (ns:=[bits (src 0 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v117,h117,p⟩ := p.float (ns:=[bits (src 1 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v118,h118,p⟩ := p.float (ns:=[v116,v117]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 0 1) h rfl rfl rfl
  obtain ⟨v121,h121,p⟩ := p.float (ns:=[bits (src 0 1) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 1 1) h rfl rfl rfl
  obtain ⟨v124,h124,p⟩ := p.float (ns:=[bits (src 1 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v125,h125,p⟩ := p.float (ns:=[v121,v124]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v126,h126,p⟩ := p.float (ns:=[bits (src 0 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v127,h127,p⟩ := p.float (ns:=[bits (src 1 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v128,h128,p⟩ := p.float (ns:=[v126,v127]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 0 2) h rfl rfl rfl
  obtain ⟨v131,h131,p⟩ := p.float (ns:=[bits (src 0 2) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 1 2) h rfl rfl rfl
  obtain ⟨v134,h134,p⟩ := p.float (ns:=[bits (src 1 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v135,h135,p⟩ := p.float (ns:=[v131,v134]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v136,h136,p⟩ := p.float (ns:=[bits (src 0 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v137,h137,p⟩ := p.float (ns:=[bits (src 1 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v138,h138,p⟩ := p.float (ns:=[v136,v137]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 0 3) h rfl rfl rfl
  obtain ⟨v141,h141,p⟩ := p.float (ns:=[bits (src 0 3) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 1 3) h rfl rfl rfl
  obtain ⟨v144,h144,p⟩ := p.float (ns:=[bits (src 1 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v145,h145,p⟩ := p.float (ns:=[v141,v144]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v146,h146,p⟩ := p.float (ns:=[bits (src 0 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v147,h147,p⟩ := p.float (ns:=[bits (src 1 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v148,h148,p⟩ := p.float (ns:=[v146,v147]) h rfl rfl rfl rfl (by decide)
  have p := p.alu (ns:=[16*a,1]) (w:=8*a) h rfl rfl rfl rfl rfl (halve ha)
  have p := p.alu (ns:=[8*a,2]) (w:=16*a) h rfl rfl rfl rfl rfl
    (by rw [mulWide32 _ (by omega) (by decide)]; omega)
  have p := p.alu (ns:=[y,16*a]) (w:=y+16*a) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hy)
  obtain ⟨v152,h152,p⟩ := p.float (ns:=[v118,v115]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v153,h153,p⟩ := p.float (ns:=[v128,v125]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v154,h154,p⟩ := p.float (ns:=[v138,v135]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v155,h155,p⟩ := p.float (ns:=[v148,v145]) h rfl rfl rfl rfl (by decide)
  let v (k : Nat) := [v152,v153,v154,v155].getD k 0
  refine ⟨v,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  intro w hw
  interval_cases w
  · exact ⟨_,_,short_sum hn hs (by decide) h111 h114 h115,
      short_sum hn hs (by decide) h116 h117 h118,h152⟩
  · exact ⟨_,_,short_sum hn hs (by decide) h121 h124 h125,
      short_sum hn hs (by decide) h126 h127 h128,h153⟩
  · exact ⟨_,_,short_sum hn hs (by decide) h131 h134 h135,
      short_sum hn hs (by decide) h136 h137 h138,h154⟩
  · exact ⟨_,_,short_sum hn hs (by decide) h141 h144 h145,
      short_sum hn hs (by decide) h146 h147 h148,h155⟩

end Lachesis.Dispatch.Combine.Short
