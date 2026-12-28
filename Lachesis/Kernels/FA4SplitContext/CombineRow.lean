import Kernels.FA4SplitContext.CombineDelivered

/-! # The arithmetic obligations left after decoding the three-launch handoff

'row' exhibits the two actual words at the addresses in Output.attention.
Its witnesses are the issued log reduction and the packed accumulation.
Once the forward pass identifies a partial by its publication, word_eq
fixes the corresponding operand of this reduction.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i b h e : Nat}

theorem row (F : Frame H) (G : Supply H) (U : H.Units)
    (all : ∀ t, H.Present t) (access : Accesses c f.ℓ H.X c.count)
    (done : S.prog.Complete H.runs) (hb : b < c.batch) (hi : i < c.nq b)
    (hh : h < 16) (he : e < 128) :
    let who := (2, 2*c.q b + (h*c.nq b+i)/8)
    let r := c.q b+i
    ∃ (t : S.Thread) (x y l w : Nat),
      let R := expected H t b
      token c t b = r ∧ head c t b = h ∧ t.2.2.val%32 = e/4 ∧
      (∀ j < 32, Contributions R (c.count b) j) ∧
      Result (R.padded (c.count b)) R.max R.sums 0 l w ∧
      Rounded (blocks R c p t b) (R.trips (c.count b)) x y ∧
      Once f.ℓ H.X who (c.base .out + 2*c.vector r h e 0) 2 (component x y e) ∧
      Once f.ℓ H.X who (c.base .lse + 4*c.logIndex r h 0) 4 (l%2^32) := by
  obtain ⟨t,A,cta,_,lane,tk,hd⟩ := at_row H hb hi hh (show e/4 < 32 by omega)
  obtain ⟨l,w,res,lse⟩ := delivered_lse F G U all access done A
  obtain ⟨x,y,rounded,out⟩ := delivered_output F G U all access done A lane
  rw [cta,tk,hd] at lse out
  exact ⟨t,x,y,l,w,tk,hd,lane,fun _ hj => contributions F G U all done A hj,res,rounded,out,lse⟩

#print axioms row
end Lachesis.FA4SplitContext.Combine
