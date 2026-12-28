import Kernels.FA4SplitContext.W15Touch
import Kernels.FA4SplitContext.W15Race

namespace Lachesis.FA4SplitContext.W15
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

def OtherReaders (H : History c S p f a) :=
  ∀ x < c.grid, ∀ l ∈ Tile.shared x 2384 16,
    ∀ e, H.X.Reads e → ¬H.X.IsInit e → H.X.In e l →
      Reading H x e ∨ ∃ t : S.Thread, ∃ i k a, t.1.val = 1 ∧ t.2.2.val/32 = 15 ∧
        H.X.ev e = .own t (t,i) k (.acc a)

theorem readers (F : Frame H) (D : Domains H) (G : Setup H) (O : OtherReaders H) :
    Readers H := by
  intro x hx l hl e re ni hit
  rcases O x hx l hl e re ni hit with r|⟨t,i,k,a,ht,warp,ev⟩
  · exact r
  exact touching F D G ht warp ev (by simpa [Reads,acc?,ev] using re) hl hit

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.readers
