import Kernels.AllReduce.Norm.MathShape

/-! # Shared loads and residual addition, PC 100–117 -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {n x u a d s q z i m : ℕ}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1)}

structure Residual (f g : VectorRead) (V : ℕ → ℕ) : Prop where
  sum : ∀ d < 4, V (96+d) = f.get d
  residual : ∀ d < 4, V (100+d) = g.get d
  pairs : ∀ d < 4, ResidualPair V d

def added (V : ℕ → ℕ) (b : Regs) : Regs :=
  [(108,V 108),(109,V 109),(114,V 114),(115,V 115),
   (120,V 120),(121,V 121),(126,V 126),(127,V 127)] ++ b

def inputs (κ x u i : ℕ) (f g : VectorRead) : Actions :=
  [(i,readVec (sharedVec κ x rowName (16*u) 4 4) .weak f.told),
   (i+1,readVec (sharedVec κ x rowName (14336+16*u) 4 4) .weak g.told)]

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem residual (H : History S C) (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (hn : 8 ≤ t.1.val%16) (hu : u<896) (block : t.2.1.val=x)
    (p : T.Walk i i 100 m (atRows n x u a d s q z) []) :
    ∃ f g V, Residual f g V ∧
      T.Walk i (i+18) 118 m (added V (atRows n x u a d s q z)) (inputs t.1.val x u i f g) := by
  subst x
  obtain ⟨v,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 32 (↑(1280+16*u)+0)) = some (1280+16*u) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.row_vec t hn (by omega) (by omega))
  obtain ⟨w,l,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 32 (↑(1280+(14336+16*u))+0)) = some (1280+(14336+16*u)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.row_vec t hn (by omega) (by omega))
  let f : VectorRead := ⟨v,c⟩
  let g : VectorRead := ⟨w,l⟩
  have p := p.unpack (v:=f.get 0) h rfl rfl rfl
  have p := p.unpack (v:=g.get 0) h rfl rfl rfl
  obtain ⟨y108,h108,p⟩ := p.float (ns:=[bits (f.get 0) 0 16,bits (g.get 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨y109,h109,p⟩ := p.float (ns:=[bits (f.get 0) 16 16,bits (g.get 0) 16 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=f.get 1) h rfl rfl rfl
  have p := p.unpack (v:=g.get 1) h rfl rfl rfl
  obtain ⟨y114,h114,p⟩ := p.float (ns:=[bits (f.get 1) 0 16,bits (g.get 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨y115,h115,p⟩ := p.float (ns:=[bits (f.get 1) 16 16,bits (g.get 1) 16 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=f.get 2) h rfl rfl rfl
  have p := p.unpack (v:=g.get 2) h rfl rfl rfl
  obtain ⟨y120,h120,p⟩ := p.float (ns:=[bits (f.get 2) 0 16,bits (g.get 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨y121,h121,p⟩ := p.float (ns:=[bits (f.get 2) 16 16,bits (g.get 2) 16 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=f.get 3) h rfl rfl rfl
  have p := p.unpack (v:=g.get 3) h rfl rfl rfl
  obtain ⟨y126,h126,p⟩ := p.float (ns:=[bits (f.get 3) 0 16,bits (g.get 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨y127,h127,p⟩ := p.float (ns:=[bits (f.get 3) 16 16,bits (g.get 3) 16 16]) h rfl rfl rfl rfl (by decide)
  let V (r : ℕ) := if r<100 then f.get (r-96) else if r<104 then g.get (r-100) else
    [bits (f.get 0) 0 16,bits (f.get 0) 16 16,bits (g.get 0) 0 16,bits (g.get 0) 16 16,y108,y109,
     bits (f.get 1) 0 16,bits (f.get 1) 16 16,bits (g.get 1) 0 16,bits (g.get 1) 16 16,y114,y115,
     bits (f.get 2) 0 16,bits (f.get 2) 16 16,bits (g.get 2) 0 16,bits (g.get 2) 16 16,y120,y121,
     bits (f.get 3) 0 16,bits (f.get 3) 16 16,bits (g.get 3) 0 16,bits (g.get 3) 16 16,y126,y127].getD (r-104) 0
  refine ⟨f,g,V,⟨?_,?_,?_⟩,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j
    · exact ⟨rfl,rfl,rfl,rfl,h108,h109⟩
    · exact ⟨rfl,rfl,rfl,rfl,h114,h115⟩
    · exact ⟨rfl,rfl,rfl,rfl,h120,h121⟩
    · exact ⟨rfl,rfl,rfl,rfl,h126,h127⟩

end Lachesis.AllReduce.Norm
