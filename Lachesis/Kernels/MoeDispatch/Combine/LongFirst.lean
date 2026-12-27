import Kernels.MoeDispatch.Combine.Theory
import Kernels.MoeDispatch.Sites
import Kernels.AllReduce.Actions
import Proofs.Kit.Flow.Arith

/-! # The balanced reduction, first four columns

At most eight sources leave one vector per thread. Seven vectors have
already been unpacked. Source seven is unpacked one word at a time
inside each pair of sums. -/

namespace Lachesis.Dispatch.Combine.Long
open Front Lachesis.Flow
open AllReduce (Track Record Location)

def head (n y a : Nat) : Regs :=
  [(11,14336),(80,y),(83,n),(159,0),(164,0),(168,512*(a/32)),(176,0),(177,0),(183,1024),
   (184,3),(187,16*a),(188,4096),(189,4096),(190,1),(191,2),(192,4),(193,5),(194,6),(195,7)]

/-- Initial register of a vector's fourth word. The PTX loads
the four words into descending register numbers. -/
def start (k : Nat) := [207,224,241,258,275,291,307].getD k 0

def pair (src : Nat → Nat → Nat) (k w : Nat) : Regs :=
  let j := start k + 2*(3-w)
  [(j,bits (src k w) 0 16),(j+1,bits (src k w) 16 16)]

def unpacked (src : Nat → Nat → Nat) (k : Nat) : Regs :=
  pair src k 0 ++ pair src k 1 ++ pair src k 2 ++ pair src k 3

def loaded (src : Nat → Nat → Nat) : Regs :=
  [(320,src 7 0),(319,src 7 1),(318,src 7 2),(317,src 7 3)] ++
  unpacked src 0 ++ unpacked src 1 ++ unpacked src 2 ++ unpacked src 3 ++
  unpacked src 4 ++ unpacked src 5 ++ unpacked src 6

def last (src : Nat → Nat → Nat) (lo hi : Nat → Nat) : Regs :=
  [(340,lo 0),(355,hi 0),(372,lo 1),(387,hi 1),(318,src 7 2),(317,src 7 3)] ++
  (List.range 7).flatMap fun k => pair src k 2 ++ pair src k 3

def outputRegs (lo hi : Nat → Nat) : Regs :=
  [(340,lo 0),(355,hi 0),(372,lo 1),(387,hi 1),(404,lo 2),(419,hi 2),(436,lo 3),(451,hi 3)]

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {m i n y a : Nat} {src : Nat → Nat → Nat}

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

theorem first (h : OfText e combineText.line Site.combineEnd 0)
    (hn : 2 < n) (hs : padded n src)
    (p : T.Walk i i 337 m (loaded src ++ (197,16*a)::head n y a) []) :
    ∃ lo hi, (∀ k < 2, combineSum (column n src k 0) (lo k) ∧
        combineSum (column n src k 16) (hi k)) ∧
      T.Walk i (i+63) 400 m (last src lo hi ++ (323,1)::(197,16*a)::head n y a) [] := by
  have p := p.alu (ns:=[0,0]) (w:=1) h rfl rfl rfl rfl rfl rfl
  obtain ⟨v324,h324,p⟩ := p.float (ns:=[bits (src 0 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v325,h325,p⟩ := p.float (ns:=[bits (src 1 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v326,h326,p⟩ := p.float (ns:=[v324,v325]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v327,h327,p⟩ := p.float (ns:=[bits (src 2 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v328,h328,p⟩ := p.float (ns:=[bits (src 3 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v329,h329,p⟩ := p.float (ns:=[v327,v328]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v330,h330,p⟩ := p.float (ns:=[bits (src 4 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v331,h331,p⟩ := p.float (ns:=[bits (src 5 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v332,h332,p⟩ := p.float (ns:=[v330,v331]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v333,h333,p⟩ := p.float (ns:=[bits (src 6 0) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 7 0) h rfl rfl rfl
  obtain ⟨v336,h336,p⟩ := p.float (ns:=[bits (src 7 0) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v337,h337,p⟩ := p.float (ns:=[v333,v336]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v338,h338,p⟩ := p.float (ns:=[v326,v329]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v339,h339,p⟩ := p.float (ns:=[v332,v337]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v340,h340,p⟩ := p.float (ns:=[v338,v339]) h rfl rfl rfl rfl (by decide)
  have sum340 := long_sum (w:=0) (h:=0) hn hs (by decide)
    h324 h325 h326 h327 h328 h329 h330 h331 h332 h333 h336 h337 h338 h339 h340
  obtain ⟨v341,h341,p⟩ := p.float (ns:=[bits (src 0 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v342,h342,p⟩ := p.float (ns:=[bits (src 1 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v343,h343,p⟩ := p.float (ns:=[v341,v342]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v344,h344,p⟩ := p.float (ns:=[bits (src 2 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v345,h345,p⟩ := p.float (ns:=[bits (src 3 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v346,h346,p⟩ := p.float (ns:=[v344,v345]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v347,h347,p⟩ := p.float (ns:=[bits (src 4 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v348,h348,p⟩ := p.float (ns:=[bits (src 5 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v349,h349,p⟩ := p.float (ns:=[v347,v348]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v350,h350,p⟩ := p.float (ns:=[bits (src 6 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v351,h351,p⟩ := p.float (ns:=[bits (src 7 0) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v352,h352,p⟩ := p.float (ns:=[v350,v351]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v353,h353,p⟩ := p.float (ns:=[v343,v346]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v354,h354,p⟩ := p.float (ns:=[v349,v352]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v355,h355,p⟩ := p.float (ns:=[v353,v354]) h rfl rfl rfl rfl (by decide)
  have sum355 := long_sum (w:=0) (h:=16) hn hs (by decide)
    h341 h342 h343 h344 h345 h346 h347 h348 h349 h350 h351 h352 h353 h354 h355
  obtain ⟨v356,h356,p⟩ := p.float (ns:=[bits (src 0 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v357,h357,p⟩ := p.float (ns:=[bits (src 1 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v358,h358,p⟩ := p.float (ns:=[v356,v357]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v359,h359,p⟩ := p.float (ns:=[bits (src 2 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v360,h360,p⟩ := p.float (ns:=[bits (src 3 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v361,h361,p⟩ := p.float (ns:=[v359,v360]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v362,h362,p⟩ := p.float (ns:=[bits (src 4 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v363,h363,p⟩ := p.float (ns:=[bits (src 5 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v364,h364,p⟩ := p.float (ns:=[v362,v363]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v365,h365,p⟩ := p.float (ns:=[bits (src 6 1) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 7 1) h rfl rfl rfl
  obtain ⟨v368,h368,p⟩ := p.float (ns:=[bits (src 7 1) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v369,h369,p⟩ := p.float (ns:=[v365,v368]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v370,h370,p⟩ := p.float (ns:=[v358,v361]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v371,h371,p⟩ := p.float (ns:=[v364,v369]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v372,h372,p⟩ := p.float (ns:=[v370,v371]) h rfl rfl rfl rfl (by decide)
  have sum372 := long_sum (w:=1) (h:=0) hn hs (by decide)
    h356 h357 h358 h359 h360 h361 h362 h363 h364 h365 h368 h369 h370 h371 h372
  obtain ⟨v373,h373,p⟩ := p.float (ns:=[bits (src 0 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v374,h374,p⟩ := p.float (ns:=[bits (src 1 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v375,h375,p⟩ := p.float (ns:=[v373,v374]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v376,h376,p⟩ := p.float (ns:=[bits (src 2 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v377,h377,p⟩ := p.float (ns:=[bits (src 3 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v378,h378,p⟩ := p.float (ns:=[v376,v377]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v379,h379,p⟩ := p.float (ns:=[bits (src 4 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v380,h380,p⟩ := p.float (ns:=[bits (src 5 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v381,h381,p⟩ := p.float (ns:=[v379,v380]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v382,h382,p⟩ := p.float (ns:=[bits (src 6 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v383,h383,p⟩ := p.float (ns:=[bits (src 7 1) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v384,h384,p⟩ := p.float (ns:=[v382,v383]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v385,h385,p⟩ := p.float (ns:=[v375,v378]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v386,h386,p⟩ := p.float (ns:=[v381,v384]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v387,h387,p⟩ := p.float (ns:=[v385,v386]) h rfl rfl rfl rfl (by decide)
  have sum387 := long_sum (w:=1) (h:=16) hn hs (by decide)
    h373 h374 h375 h376 h377 h378 h379 h380 h381 h382 h383 h384 h385 h386 h387
  let lo (k : Nat) := [v340,v372].getD k 0
  let hi (k : Nat) := [v355,v387].getD k 0
  refine ⟨lo,hi,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  intro k hk
  interval_cases k
  · exact ⟨sum340,sum355⟩
  · exact ⟨sum372,sum387⟩

end Lachesis.Dispatch.Combine.Long
