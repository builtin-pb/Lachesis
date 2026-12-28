import Kernels.FA4SplitContext.CombinePartial

/-! # A unique final number excludes leftover bytes

A missing byte would leave its low bit free in Ends. Toggling that
bit would give a second final number with the same specified parts.
-/

namespace Lachesis.FA4SplitContext
open Front Exec
variable {S : Launches} {c : Call} {p f a : Launched}
  {H : History c S p f a} {addr n i : Nat} {v : Nat}
  {w : H.E} {l : Option Nat × Loc}

private theorem toggle (v i j : Nat) (neq : j ≠ i) :
    bits (v ^^^ 2^(8*i)) (8*j) 8 = bits v (8*j) 8 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_xor]
  by_cases small : k < 8
  · simp [Nat.testBit_two_pow,small,show 8*i ≠ 8*j+k by omega,show 8*i ≠ k+8*j by omega,
      show 8*j+k ≠ 8*i by omega,show k+8*j ≠ 8*i by omega]
  simp [small]

theorem Once.known {who} (once : Once f.ℓ H.X who addr n v) (hi : i < n)
    (loc : AtByte f.ℓ (addr+i) l) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w l) : H.X.wv w ≠ .leftover := by
  intro left
  obtain ⟨z,_,_,_,_,only⟩ := once.writer hi loc
  obtain rfl := only _ wr ni hit
  obtain ⟨l,ha,rfl⟩ := loc
  obtain ⟨ls,bs,ends,_⟩ := once
  obtain ⟨len,pos⟩ := mapM_getElem? bs
  have len' : ls.length = n := len.trans List.length_range
  specialize pos i
  rw [List.getElem?_range hi] at pos
  have eq : ls[i]? = some l := by simpa using pos.symm.trans ha
  have get : (ls.map (none,·))[i]? = some ((none : Option Nat),l) := by
    rw [List.getElem?_map,eq]; rfl
  have bits8 : ∀ (b : Option Nat × Loc), b ∈ ls.map (none,·) → (H.X.space b).bits = 8 := by
    intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rw [H.graph.space]; rfl
  have original := (ends v).mpr rfl
  rcases original with ⟨bad,_⟩|⟨⟨u,num,fit⟩,parts⟩
  · cases bad
  cases num
  rw [width_sum bits8,List.length_map,len'] at fit
  have diff : v ^^^ 2^(8*i) ≠ v := by
    intro h
    have eq := congrArg (fun w => Nat.testBit w (8*i)) h
    simp [Nat.testBit_xor,Nat.testBit_two_pow] at eq
  apply diff
  apply (ends _).mp
  refine .inr ⟨⟨_,rfl,?_⟩,?_⟩
  · rw [width_sum bits8,List.length_map,len']
    exact Nat.xor_lt_two_pow fit (Nat.pow_lt_pow_right (by decide) (by omega))
  intro d b src
  obtain ⟨obj,part⟩ := parts d b src
  refine ⟨obj,?_⟩
  intro j k x atB atD val
  by_cases same : j = i
  · subst j
    cases atB.symm.trans get
    have nz : ¬H.X.IsInit d := fun ini => src.2.2.2 _ wr hit
      (H.ok.wf.co_init d _ ini wr ⟨_,src.2.2.1,hit⟩ (fun e => ni (e ▸ ini)))
    obtain rfl := only _ src.2.1 nz src.2.2.1
    rw [left] at val
    cases val
  have byte := part j k x atB atD val
  rw [bits8 b src.1,Val.part] at byte ⊢
  rw [toggle _ _ _ same,byte]

end Lachesis.FA4SplitContext
