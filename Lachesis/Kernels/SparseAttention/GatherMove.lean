import Kernels.SparseAttention.GatherRegs

/-! # The two instructions decoded for each hinted gather -/

namespace Lachesis.SparseAttention
open Front Flow

namespace Gather
variable {s u g i : Nat}

theorem shift (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8) :
    AluOp.apply (.add 32) [adr (Box.start s u 0 0),8192*i+2048*g] =
      adr (Box.start s u g i) := by
  rw [a_add]
  unfold adr Box.start Box.first
  omega

theorem target (hs : s < 3) (hi : i < 8) :
    AluOp.apply (.add 32) [adr (16*s),229488+8*(i/4)] = adr (Box.target s i) := by
  rw [a_add]
  unfold adr Box.target
  omega

end Gather

theorem Walk.gMove {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs} {q : Tree}
    {n m pc r j s u g i phase dst bar : Nat} {x a b₁ c d₁ src pol : Src Nat}
    (h : Setup k d) (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.policy pol))
    (hpol : opd 0 b pol = some 1508705875169116160)
    (hp' : Nat.blt (pc+1) Site.length = true)
    (hc' : line (pc+1) = (none,.cpBulk (.sp .shared) (.sp .global) (.disp dst 32 0) src
      (.tile [[x,a],[x,b₁],[x,c],[x,d₁]]) (some (.disp bar 32 0)) none false))
    (hd : b.lookup dst = some (adr (Box.start s u g i)))
    (hm : opd 0 b src = some (place 1152))
    (hb : b.lookup bar = some (adr (Box.target s i)))
    (hx : opd 0 b x = some (64*i))
    (h0 : opd 0 b a = some (Box.source k r j u g 0))
    (h1 : opd 0 b b₁ = some (Box.source k r j u g 1))
    (h2 : opd 0 b c = some (Box.source k r j u g 2))
    (h3 : opd 0 b d₁ = some (Box.source k r j u g 3))
    (cont : Walk (env k d t) n (pc+2) m b q) :
    Walk (env k d t) (n+2) pc m b (Tree.gather k t.1 r j s u g i phase q) := by
  refine policy h hp hc hpol rfl (gather h hp' hc' hs hu hg hi
    (Gather.disp hd ?_) hm (Gather.disp hb ?_) hx h0 h1 h2 h3 cont)
  · have := (Box.start_ok hs hu hg hi).1
    unfold smBytes at this; unfold adr; omega
  · have := (Box.target_ok hs hi).1
    unfold smBytes at this; unfold adr; omega

end Lachesis.SparseAttention
