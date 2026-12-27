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
  [(11,14336),(80,out),(83,n),(85,16*a),(89,0),(91,4096)]

def loaded (src : Nat → Nat → Nat) : Regs :=
  [(96,src 0 0),(95,src 0 1),(94,src 0 2),(93,src 0 3),
   (100,src 1 0),(99,src 1 1),(98,src 1 2),(97,src 1 3)]

def ready (out : Nat → Nat) (p : Nat) : Regs :=
  [(149,p),(150,out 0),(151,out 1),(152,out 2),(153,out 3)]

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
  obtain ⟨v109,h109,p⟩ := p.float (ns:=[bits (src 0 0) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 1 0) h rfl rfl rfl
  obtain ⟨v112,h112,p⟩ := p.float (ns:=[bits (src 1 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v113,h113,p⟩ := p.float (ns:=[v109,v112]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v114,h114,p⟩ := p.float (ns:=[bits (src 0 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v115,h115,p⟩ := p.float (ns:=[bits (src 1 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v116,h116,p⟩ := p.float (ns:=[v114,v115]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 0 1) h rfl rfl rfl
  obtain ⟨v119,h119,p⟩ := p.float (ns:=[bits (src 0 1) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 1 1) h rfl rfl rfl
  obtain ⟨v122,h122,p⟩ := p.float (ns:=[bits (src 1 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v123,h123,p⟩ := p.float (ns:=[v119,v122]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v124,h124,p⟩ := p.float (ns:=[bits (src 0 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v125,h125,p⟩ := p.float (ns:=[bits (src 1 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v126,h126,p⟩ := p.float (ns:=[v124,v125]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 0 2) h rfl rfl rfl
  obtain ⟨v129,h129,p⟩ := p.float (ns:=[bits (src 0 2) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 1 2) h rfl rfl rfl
  obtain ⟨v132,h132,p⟩ := p.float (ns:=[bits (src 1 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v133,h133,p⟩ := p.float (ns:=[v129,v132]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v134,h134,p⟩ := p.float (ns:=[bits (src 0 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v135,h135,p⟩ := p.float (ns:=[bits (src 1 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v136,h136,p⟩ := p.float (ns:=[v134,v135]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 0 3) h rfl rfl rfl
  obtain ⟨v139,h139,p⟩ := p.float (ns:=[bits (src 0 3) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 1 3) h rfl rfl rfl
  obtain ⟨v142,h142,p⟩ := p.float (ns:=[bits (src 1 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v143,h143,p⟩ := p.float (ns:=[v139,v142]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v144,h144,p⟩ := p.float (ns:=[bits (src 0 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v145,h145,p⟩ := p.float (ns:=[bits (src 1 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v146,h146,p⟩ := p.float (ns:=[v144,v145]) h rfl rfl rfl rfl (by decide)
  have p := p.alu (ns:=[16*a,1]) (w:=8*a) h rfl rfl rfl rfl rfl (halve ha)
  have p := p.alu (ns:=[8*a,2]) (w:=16*a) h rfl rfl rfl rfl rfl
    (by rw [mulWide32 _ (by omega) (by decide)]; omega)
  have p := p.alu (ns:=[y,16*a]) (w:=y+16*a) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hy)
  obtain ⟨v150,h150,p⟩ := p.float (ns:=[v116,v113]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v151,h151,p⟩ := p.float (ns:=[v126,v123]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v152,h152,p⟩ := p.float (ns:=[v136,v133]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v153,h153,p⟩ := p.float (ns:=[v146,v143]) h rfl rfl rfl rfl (by decide)
  let v (k : Nat) := [v150,v151,v152,v153].getD k 0
  refine ⟨v,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  intro w hw
  interval_cases w
  · exact ⟨_,_,short_sum hn hs (by decide) h109 h112 h113,
      short_sum hn hs (by decide) h114 h115 h116,h150⟩
  · exact ⟨_,_,short_sum hn hs (by decide) h119 h122 h123,
      short_sum hn hs (by decide) h124 h125 h126,h151⟩
  · exact ⟨_,_,short_sum hn hs (by decide) h129 h132 h133,
      short_sum hn hs (by decide) h134 h135 h136,h152⟩
  · exact ⟨_,_,short_sum hn hs (by decide) h139 h142 h143,
      short_sum hn hs (by decide) h144 h145 h146,h153⟩

end Lachesis.Dispatch.Combine.Short
