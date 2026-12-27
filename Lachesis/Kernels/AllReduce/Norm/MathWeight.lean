import Kernels.AllReduce.Norm.MathScale
import Kernels.AllReduce.Norm.MathStore

/-! # Applying the weights, PC 315–358

The eight weights come from the four words of the last shared read.
Each widened weight plus zero multiplies the corresponding widened
residual, then the scale multiplies that product. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

def result (P W : ℕ → ℕ) (w : VectorRead) (F Y : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k<330 then factors P W w F k else if k<383 then Y k else
  if k<386 then quad (Y 360) (Y 365) (Y 372) (Y 377) (k-383)
  else quad (Y 336) (Y 341) (Y 348) (Y 353) (k-386)

def weighted (Y : ℕ → ℕ) (b : Regs) : Regs :=
  [(336,Y 336),(341,Y 341),(348,Y 348),(353,Y 353),
   (360,Y 360),(365,Y 365),(372,Y 372),(377,Y 377)] ++ b

variable {S : Launches} {t : S.Thread} {n x u a d s q z i m : ℕ}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1)}
    {P W F : ℕ → ℕ} {w : VectorRead}

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

theorem weight (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (p : T.Walk i (i+9) 315 m (atScale n x u a d s q z P w F) (scaleActs (S:=S) t.1 x u i w)) :
    ∃ Y, (∀ k<4, WeightPair (result P W w F Y) k) ∧
      T.Walk i (i+53) 359 m (weighted Y ((16,7168)::(38,8*u)::atGrid n x u a d s q z)) (scaleActs (S:=S) t.1 x u i w) := by
  have p := p.unpack (v:=w.get 0) h rfl rfl rfl
  obtain ⟨v332,h332,p⟩ := p.float (ns:=[bits (w.get 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v333,h333,p⟩ := p.float (ns:=[0,v332]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v334,h334,p⟩ := p.float (ns:=[v333,P 140]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v335,h335,p⟩ := p.float (ns:=[F 324,v334]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v336,h336,p⟩ := p.float (ns:=[v335]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v337,h337,p⟩ := p.float (ns:=[bits (w.get 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v338,h338,p⟩ := p.float (ns:=[0,v337]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v339,h339,p⟩ := p.float (ns:=[v338,P 143]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v340,h340,p⟩ := p.float (ns:=[F 324,v339]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v341,h341,p⟩ := p.float (ns:=[v340]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=w.get 1) h rfl rfl rfl
  obtain ⟨v344,h344,p⟩ := p.float (ns:=[bits (w.get 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v345,h345,p⟩ := p.float (ns:=[0,v344]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v346,h346,p⟩ := p.float (ns:=[v345,P 146]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v347,h347,p⟩ := p.float (ns:=[F 324,v346]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v348,h348,p⟩ := p.float (ns:=[v347]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v349,h349,p⟩ := p.float (ns:=[bits (w.get 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v350,h350,p⟩ := p.float (ns:=[0,v349]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v351,h351,p⟩ := p.float (ns:=[v350,P 149]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v352,h352,p⟩ := p.float (ns:=[F 324,v351]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v353,h353,p⟩ := p.float (ns:=[v352]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=w.get 2) h rfl rfl rfl
  obtain ⟨v356,h356,p⟩ := p.float (ns:=[bits (w.get 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v357,h357,p⟩ := p.float (ns:=[0,v356]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v358,h358,p⟩ := p.float (ns:=[v357,P 152]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v359,h359,p⟩ := p.float (ns:=[F 324,v358]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v360,h360,p⟩ := p.float (ns:=[v359]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v361,h361,p⟩ := p.float (ns:=[bits (w.get 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v362,h362,p⟩ := p.float (ns:=[0,v361]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v363,h363,p⟩ := p.float (ns:=[v362,P 155]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v364,h364,p⟩ := p.float (ns:=[F 324,v363]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v365,h365,p⟩ := p.float (ns:=[v364]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=w.get 3) h rfl rfl rfl
  obtain ⟨v368,h368,p⟩ := p.float (ns:=[bits (w.get 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v369,h369,p⟩ := p.float (ns:=[0,v368]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v370,h370,p⟩ := p.float (ns:=[v369,P 158]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v371,h371,p⟩ := p.float (ns:=[F 324,v370]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v372,h372,p⟩ := p.float (ns:=[v371]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v373,h373,p⟩ := p.float (ns:=[bits (w.get 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v374,h374,p⟩ := p.float (ns:=[0,v373]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v375,h375,p⟩ := p.float (ns:=[v374,P 161]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v376,h376,p⟩ := p.float (ns:=[F 324,v375]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v377,h377,p⟩ := p.float (ns:=[v376]) h rfl rfl rfl rfl (by decide)
  let Y (k : ℕ) :=
    [bits (w.get 0) 0 16,bits (w.get 0) 16 16,v332,v333,v334,v335,v336,v337,v338,v339,v340,v341,
     bits (w.get 1) 0 16,bits (w.get 1) 16 16,v344,v345,v346,v347,v348,v349,v350,v351,v352,v353,
     bits (w.get 2) 0 16,bits (w.get 2) 16 16,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365,
     bits (w.get 3) 0 16,bits (w.get 3) 16 16,v368,v369,v370,v371,v372,v373,v374,v375,v376,v377].getD (k-330) 0
  refine ⟨Y,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  intro k hk; interval_cases k
  · exact ⟨rfl,rfl,h332,h333,h334,h335,h336,h337,h338,h339,h340,h341⟩
  · exact ⟨rfl,rfl,h344,h345,h346,h347,h348,h349,h350,h351,h352,h353⟩
  · exact ⟨rfl,rfl,h356,h357,h358,h359,h360,h361,h362,h363,h364,h365⟩
  · exact ⟨rfl,rfl,h368,h369,h370,h371,h372,h373,h374,h375,h376,h377⟩

end Lachesis.AllReduce.Norm
