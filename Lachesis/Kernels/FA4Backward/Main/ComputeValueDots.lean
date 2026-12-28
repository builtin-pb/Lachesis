import Kernels.FA4Backward.Main.Multiply

/-! # The actual packed answer of one paired multiplication

Keep the model's choice for every undefined dot product. When the
model prescribes a result, its 32-bit range makes the truncation
in the instruction immaterial. -/

namespace Lachesis.Backward.Main.Product
open Front Setup
open FA4Causal (tcKey Dots Eight)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {t : S.Thread} {p : Product t} {u : Told} {v : Pick}
  {j r n c i : Nat} {a b : Nat → Nat}

private theorem answer (p : Product t) (j : Nat) (u : Told) (i : Nat)
    (hi : i < (p.inputs j).length) : (p.answers j u)[i]? = some (u.unit j i) := by
  rw [answers,List.getElem?_map,List.getElem?_range hi,Option.map_some]

private theorem fits (p : Product t) (j : Nat) (u : Told) (v : Pick) :
    ∀ w ∈ p.words j u v, w < 2^32 := by
  intro w hw
  obtain ⟨⟨z,k⟩,_,rfl⟩ := List.mem_map.mp hw
  exact Nat.mod_lt _ (by decide)

private theorem operand (p : Product t) (a : Nat → Nat) :
    (⟨(List.range p.x.kind.k).map a,Numerics.operand_length.trans p.terms⟩ :
      {xs : List Nat // xs.length = tcKey.k}) =
      ⟨(List.range 16).map a,Numerics.operand_length⟩ := by
  apply Subtype.ext
  dsimp only
  rw [p.terms]
  rfl

theorem Ready.dots (h : p.Ready) (hr : r < p.x.m/2) (hn : n < 128)
    (ha : ∀ z < 16, (u.unit j 0).part 16 (16*r+z) = some (a z))
    (hb : ∀ z < 16, (u.unit j (1+n/64)).part 16 (16*(n%64)+z) = some (b z))
    (hc : (if p.x.accumulate then (u.unit j 3).part 32 (128*r+n) else some 0) = some c)
    (v : Pick) :
    Dots a b c (bits ((p.words j u v).foldr (fun w s => w+2^32*s) 0) (32*(128*r+n)) 32) := by
  have len : 3 ≤ (p.inputs j).length := by
    simp only [inputs,List.length_cons]
    omega
  have start : (if p.x.accumulate then (p.answers j u)[3]?.bind (·.part 32 (128*r+n))
        else some 0) = some c := by
    cases acc : p.x.accumulate with
    | false => rw [acc] at hc; exact hc
    | true =>
      rw [answer p j u 3 (by simp [inputs,acc])]
      rw [acc] at hc
      exact hc
  have out := h.layout.outs (h:=j) (f:=p.dot) hr hn
    (answer p j u 0 (by omega)) (answer p j u (1+n/64) (by omega)) ha hb start
  intro z hz
  have item : (p.x.outs p.dot (p.answers j u) 2 j)[128*r+n]? = some (some z) := by
    refine out.trans ?_
    simp only [dot,operand p a,operand p b,hz]
  have small := Mma.word_of_out h.arithmetic (List.mem_of_getElem? item)
  refine bits_pack _ (fits p j u v) _ _ ?_
  simp only [words,List.getElem?_map,List.getElem?_zipIdx,item,Option.map_some,
    Option.getD_some,Nat.mod_eq_of_lt small]

end Lachesis.Backward.Main.Product
#print axioms Lachesis.Backward.Main.Product.Ready.dots
