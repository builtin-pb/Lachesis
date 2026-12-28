import Kernels.FA4Backward.Post.Transfer
import Kernels.FA4Backward.Post.View

/-! # From the contributions of main to a returned gradient word

The final value of the accumulator goes into one lane of a 64-bit
register. The two converted halves are then spilled and reloaded as
one 32-bit word. Apply the same argument for every live store. -/

namespace Lachesis.Backward
open Front Setup

variable {S : Launches} {D : Setup S} {H : History S} {x : Grad} {t : S.Thread}
    {T : Table} {j i k : Nat}

/-- The producing CTAs, including the actual rounded partials, for all
valid words. The layout can make adjacent cells share an input register. -/
def Partials (D : Setup S) (H : History S) (T : Table) : Prop :=
  ∀ y : Cell, y.Valid D.c → ∃ ls, ∃ (ev : Nat → H.E) (w : Nat → Nat),
    bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls ∧
    (∀ p ∈ labels D.c y, H.Contribution ls (writer D.c y p) (w p) (ev p) ∧
      Partial D.c D.A.ℓ T y p (w p)) ∧ H.Covers D.c y ls ev

namespace Post

theorem Active.finish (ht : Active D x t) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (stat : Statistics D.c D.A.ℓ H.X T)
    (parts : Partials D H T) (hj : j < 16) (live : row t j < left D x t)
    (hi : i < 4) (hk : k < 2)
    (only : ∀ (c : Calculation) (n : Nat) (e : H.E),
      (H.runs t)[n]? = some (Post.stored D x t j (vectorValues c.answers c.choices j)) →
      H.X.ev e = .own t (t,n) 0 (.acc ⟨D.localBytes t (dest D x t j+i*4) 4,
        .write .weak (pending c.answers c.choices j i % 2^32)⟩) →
      ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e → w = e) :
    GradientWord D.c D.A.ℓ H.X T (cell D x t (row t j) (column t+(2*i+k))) := by
  obtain ⟨_,hy,_⟩ := ht.dest_lane live hi hk
  obtain ⟨_,_,_,bytes,prod,cover⟩ := parts _ hy
  refine H.gradient D.inv D.ls D.adm all stat hy bytes prod cover ?_
  intro r fin
  obtain ⟨u,launch,cta,hu,tidEq,vec,words⟩ := ht.gather_lane hj
  obtain ⟨c,hc'⟩ := complete all hc ht
  obtain ⟨s,hs⟩ := complete all hc hu
  refine ⟨_,?_,hc'.output ht all hj live hi hk (only c)⟩
  have atU : tid u < left D x u := by
    simpa only [left,tile,cta,tidEq] using live
  obtain ⟨hd,addr⟩ := words i hi k hk
  rw [addr] at fin
  rw [hc'.pending_pair ht all hs launch cta vec hj hi live]
  refine hs.converts hu all atU hd hk ?_ fin
  intro b hb
  obtain ⟨ls,ev,w,hb',store,all'⟩ := parts _ (hu.valid atU
    (by omega : 2*(4*(tid t%16)+i)+b < 128))
  exact ⟨ls,ev,w,hb',fun p hp => (store p hp).1,all'⟩

end Post
end Lachesis.Backward
#print axioms Lachesis.Backward.Post.Active.finish
