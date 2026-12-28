import Kernels.FA4SplitContext.CorrPiece
import Kernels.FA4SplitContext.CorrOwners

/-! # The byte and value of each ordinary store -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {t : S.Thread} {B : Block c}
  {x : Entry Location} {K : KLaunch} {r : Record} {fp : List Location} {F : Nat → Final}
  {z : Nat → Packed} {m k i v u j a d : Nat}

def payload (z : Packed) (j a d : Nat) := z j a d % 2^64

theorem packet_word {tid : Nat} {v : Packed}
    (shape : (B.packetAt K tid u j a v).shape m r) (hd : d<2) :
    (r.own[0]?).bind (·[d]?) = some (.acc ⟨B.bytes K tid u j a d,.write .weak (payload v j a d)⟩) := by
  subst r
  rcases show d=0 ∨ d=1 by omega with rfl|rfl <;>
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.bind_some,payload,Nat.mod_mod]

theorem Site.effect (site : B.Site K t F z x) (shape : x.shape m r)
    (store : (r.own[k]?).bind (·[i]?) = some (.acc ⟨fp,.write .weak v⟩)) :
    k=0 ∧
      ((∃ u<2, ∃ j<16, ∃ d<2, i<4 ∧ fp = atCell t u j d i ∧
          (F u).vector ((F u).accum j (4*d+i)) v ∧ x.pc = writePC u j d) ∨
       ∃ b off n, B.Target t.2.2.val b off n x.pc i ∧
         fp = (arrayBytes c K b off n).map (some 1,·)) := by
  cases site with
  | @pad u j d hu hj hd =>
    obtain ⟨rfl,hi,rfl,prod⟩ := piece_shape shape hj hd store
    exact ⟨rfl,.inl ⟨u,hu,j,hj,d,hd,hi,rfl,prod,rfl⟩⟩
  | @part u j a hu hj ha ok =>
    cases shape
    cases k <;> rcases i with _|_|i <;> simp at store
    · obtain ⟨rfl,_⟩ := store
      exact ⟨rfl,.inr ⟨_,_,_,.part hu hj ha (by decide : 0<2) ok,rfl⟩⟩
    obtain ⟨rfl,_⟩ := store
    exact ⟨rfl,.inr ⟨_,_,_,.part hu hj ha (by decide : 1<2) ok,rfl⟩⟩
  | @logs u hu ok =>
    obtain ⟨_,_,rfl⟩ := shape
    cases k <;> cases i <;> simp at store
    obtain ⟨rfl,_⟩ := store
    exact ⟨rfl,.inr ⟨_,_,_,.log hu ok,rfl⟩⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Site.effect
