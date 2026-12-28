import Kernels.MoeDispatch.Combine.LongFirst

/-! # The balanced reduction, last four columns -/

namespace Lachesis.Dispatch.Combine.Long
open Front Lachesis.Flow
open AllReduce (Track Record Location)

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {m i n y a : Nat} {src : Nat → Nat → Nat}

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

theorem sums (h : OfText e combineText.line Site.combineEnd 0)
    (hn : 2 < n) (hs : padded n src)
    (p : T.Walk i i 337 m (loaded src ++ (199,16*a)::head n y a) []) :
    ∃ lo hi, (∀ k < 4, combineSum (column n src k 0) (lo k) ∧
        combineSum (column n src k 16) (hi k)) ∧
      T.Walk i (i+125) 462 m (outputRegs lo hi ++ (325,1)::(199,16*a)::head n y a) [] := by
  obtain ⟨l,g,hg,p⟩ := first h hn hs p
  obtain ⟨v390,h390,p⟩ := p.float (ns:=[bits (src 0 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v391,h391,p⟩ := p.float (ns:=[bits (src 1 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v392,h392,p⟩ := p.float (ns:=[v390,v391]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v393,h393,p⟩ := p.float (ns:=[bits (src 2 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v394,h394,p⟩ := p.float (ns:=[bits (src 3 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v395,h395,p⟩ := p.float (ns:=[v393,v394]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v396,h396,p⟩ := p.float (ns:=[bits (src 4 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v397,h397,p⟩ := p.float (ns:=[bits (src 5 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v398,h398,p⟩ := p.float (ns:=[v396,v397]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v399,h399,p⟩ := p.float (ns:=[bits (src 6 2) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 7 2) h rfl rfl rfl
  obtain ⟨v402,h402,p⟩ := p.float (ns:=[bits (src 7 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v403,h403,p⟩ := p.float (ns:=[v399,v402]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v404,h404,p⟩ := p.float (ns:=[v392,v395]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v405,h405,p⟩ := p.float (ns:=[v398,v403]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v406,h406,p⟩ := p.float (ns:=[v404,v405]) h rfl rfl rfl rfl (by decide)
  have sum406 := long_sum (w:=2) (h:=0) hn hs (by decide)
    h390 h391 h392 h393 h394 h395 h396 h397 h398 h399 h402 h403 h404 h405 h406
  obtain ⟨v407,h407,p⟩ := p.float (ns:=[bits (src 0 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v408,h408,p⟩ := p.float (ns:=[bits (src 1 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v409,h409,p⟩ := p.float (ns:=[v407,v408]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v410,h410,p⟩ := p.float (ns:=[bits (src 2 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v411,h411,p⟩ := p.float (ns:=[bits (src 3 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v412,h412,p⟩ := p.float (ns:=[v410,v411]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v413,h413,p⟩ := p.float (ns:=[bits (src 4 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v414,h414,p⟩ := p.float (ns:=[bits (src 5 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v415,h415,p⟩ := p.float (ns:=[v413,v414]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v416,h416,p⟩ := p.float (ns:=[bits (src 6 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v417,h417,p⟩ := p.float (ns:=[bits (src 7 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v418,h418,p⟩ := p.float (ns:=[v416,v417]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v419,h419,p⟩ := p.float (ns:=[v409,v412]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v420,h420,p⟩ := p.float (ns:=[v415,v418]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v421,h421,p⟩ := p.float (ns:=[v419,v420]) h rfl rfl rfl rfl (by decide)
  have sum421 := long_sum (w:=2) (h:=16) hn hs (by decide)
    h407 h408 h409 h410 h411 h412 h413 h414 h415 h416 h417 h418 h419 h420 h421
  obtain ⟨v422,h422,p⟩ := p.float (ns:=[bits (src 0 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v423,h423,p⟩ := p.float (ns:=[bits (src 1 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v424,h424,p⟩ := p.float (ns:=[v422,v423]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v425,h425,p⟩ := p.float (ns:=[bits (src 2 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v426,h426,p⟩ := p.float (ns:=[bits (src 3 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v427,h427,p⟩ := p.float (ns:=[v425,v426]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v428,h428,p⟩ := p.float (ns:=[bits (src 4 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v429,h429,p⟩ := p.float (ns:=[bits (src 5 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v430,h430,p⟩ := p.float (ns:=[v428,v429]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v431,h431,p⟩ := p.float (ns:=[bits (src 6 3) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 7 3) h rfl rfl rfl
  obtain ⟨v434,h434,p⟩ := p.float (ns:=[bits (src 7 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v435,h435,p⟩ := p.float (ns:=[v431,v434]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v436,h436,p⟩ := p.float (ns:=[v424,v427]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v437,h437,p⟩ := p.float (ns:=[v430,v435]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v438,h438,p⟩ := p.float (ns:=[v436,v437]) h rfl rfl rfl rfl (by decide)
  have sum438 := long_sum (w:=3) (h:=0) hn hs (by decide)
    h422 h423 h424 h425 h426 h427 h428 h429 h430 h431 h434 h435 h436 h437 h438
  obtain ⟨v439,h439,p⟩ := p.float (ns:=[bits (src 0 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v440,h440,p⟩ := p.float (ns:=[bits (src 1 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v441,h441,p⟩ := p.float (ns:=[v439,v440]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v442,h442,p⟩ := p.float (ns:=[bits (src 2 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v443,h443,p⟩ := p.float (ns:=[bits (src 3 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v444,h444,p⟩ := p.float (ns:=[v442,v443]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v445,h445,p⟩ := p.float (ns:=[bits (src 4 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v446,h446,p⟩ := p.float (ns:=[bits (src 5 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v447,h447,p⟩ := p.float (ns:=[v445,v446]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v448,h448,p⟩ := p.float (ns:=[bits (src 6 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v449,h449,p⟩ := p.float (ns:=[bits (src 7 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v450,h450,p⟩ := p.float (ns:=[v448,v449]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v451,h451,p⟩ := p.float (ns:=[v441,v444]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v452,h452,p⟩ := p.float (ns:=[v447,v450]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v453,h453,p⟩ := p.float (ns:=[v451,v452]) h rfl rfl rfl rfl (by decide)
  have sum453 := long_sum (w:=3) (h:=16) hn hs (by decide)
    h439 h440 h441 h442 h443 h444 h445 h446 h447 h448 h449 h450 h451 h452 h453
  let lo (k : Nat) := [l 0,l 1,v406,v438].getD k 0
  let hi (k : Nat) := [g 0,g 1,v421,v453].getD k 0
  refine ⟨lo,hi,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  intro k hk
  interval_cases k
  · exact hg 0 (by decide)
  · exact hg 1 (by decide)
  · exact ⟨sum406,sum421⟩
  · exact ⟨sum438,sum453⟩

end Lachesis.Dispatch.Combine.Long
