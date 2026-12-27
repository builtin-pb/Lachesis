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
    (p : T.Walk i i 337 m (loaded src ++ (197,16*a)::head n y a) []) :
    ∃ lo hi, (∀ k < 4, combineSum (column n src k 0) (lo k) ∧
        combineSum (column n src k 16) (hi k)) ∧
      T.Walk i (i+125) 462 m (outputRegs lo hi ++ (323,1)::(197,16*a)::head n y a) [] := by
  obtain ⟨l,g,hg,p⟩ := first h hn hs p
  obtain ⟨v388,h388,p⟩ := p.float (ns:=[bits (src 0 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v389,h389,p⟩ := p.float (ns:=[bits (src 1 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v390,h390,p⟩ := p.float (ns:=[v388,v389]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v391,h391,p⟩ := p.float (ns:=[bits (src 2 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v392,h392,p⟩ := p.float (ns:=[bits (src 3 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v393,h393,p⟩ := p.float (ns:=[v391,v392]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v394,h394,p⟩ := p.float (ns:=[bits (src 4 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v395,h395,p⟩ := p.float (ns:=[bits (src 5 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v396,h396,p⟩ := p.float (ns:=[v394,v395]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v397,h397,p⟩ := p.float (ns:=[bits (src 6 2) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 7 2) h rfl rfl rfl
  obtain ⟨v400,h400,p⟩ := p.float (ns:=[bits (src 7 2) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v401,h401,p⟩ := p.float (ns:=[v397,v400]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v402,h402,p⟩ := p.float (ns:=[v390,v393]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v403,h403,p⟩ := p.float (ns:=[v396,v401]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v404,h404,p⟩ := p.float (ns:=[v402,v403]) h rfl rfl rfl rfl (by decide)
  have sum404 := long_sum (w:=2) (h:=0) hn hs (by decide)
    h388 h389 h390 h391 h392 h393 h394 h395 h396 h397 h400 h401 h402 h403 h404
  obtain ⟨v405,h405,p⟩ := p.float (ns:=[bits (src 0 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v406,h406,p⟩ := p.float (ns:=[bits (src 1 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v407,h407,p⟩ := p.float (ns:=[v405,v406]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v408,h408,p⟩ := p.float (ns:=[bits (src 2 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v409,h409,p⟩ := p.float (ns:=[bits (src 3 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v410,h410,p⟩ := p.float (ns:=[v408,v409]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v411,h411,p⟩ := p.float (ns:=[bits (src 4 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v412,h412,p⟩ := p.float (ns:=[bits (src 5 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v413,h413,p⟩ := p.float (ns:=[v411,v412]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v414,h414,p⟩ := p.float (ns:=[bits (src 6 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v415,h415,p⟩ := p.float (ns:=[bits (src 7 2) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v416,h416,p⟩ := p.float (ns:=[v414,v415]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v417,h417,p⟩ := p.float (ns:=[v407,v410]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v418,h418,p⟩ := p.float (ns:=[v413,v416]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v419,h419,p⟩ := p.float (ns:=[v417,v418]) h rfl rfl rfl rfl (by decide)
  have sum419 := long_sum (w:=2) (h:=16) hn hs (by decide)
    h405 h406 h407 h408 h409 h410 h411 h412 h413 h414 h415 h416 h417 h418 h419
  obtain ⟨v420,h420,p⟩ := p.float (ns:=[bits (src 0 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v421,h421,p⟩ := p.float (ns:=[bits (src 1 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v422,h422,p⟩ := p.float (ns:=[v420,v421]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v423,h423,p⟩ := p.float (ns:=[bits (src 2 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v424,h424,p⟩ := p.float (ns:=[bits (src 3 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v425,h425,p⟩ := p.float (ns:=[v423,v424]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v426,h426,p⟩ := p.float (ns:=[bits (src 4 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v427,h427,p⟩ := p.float (ns:=[bits (src 5 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v428,h428,p⟩ := p.float (ns:=[v426,v427]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v429,h429,p⟩ := p.float (ns:=[bits (src 6 3) 0 16]) h rfl rfl rfl rfl (by decide)
  have p := p.unpack (v:=src 7 3) h rfl rfl rfl
  obtain ⟨v432,h432,p⟩ := p.float (ns:=[bits (src 7 3) 0 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v433,h433,p⟩ := p.float (ns:=[v429,v432]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v434,h434,p⟩ := p.float (ns:=[v422,v425]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v435,h435,p⟩ := p.float (ns:=[v428,v433]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v436,h436,p⟩ := p.float (ns:=[v434,v435]) h rfl rfl rfl rfl (by decide)
  have sum436 := long_sum (w:=3) (h:=0) hn hs (by decide)
    h420 h421 h422 h423 h424 h425 h426 h427 h428 h429 h432 h433 h434 h435 h436
  obtain ⟨v437,h437,p⟩ := p.float (ns:=[bits (src 0 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v438,h438,p⟩ := p.float (ns:=[bits (src 1 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v439,h439,p⟩ := p.float (ns:=[v437,v438]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v440,h440,p⟩ := p.float (ns:=[bits (src 2 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v441,h441,p⟩ := p.float (ns:=[bits (src 3 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v442,h442,p⟩ := p.float (ns:=[v440,v441]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v443,h443,p⟩ := p.float (ns:=[bits (src 4 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v444,h444,p⟩ := p.float (ns:=[bits (src 5 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v445,h445,p⟩ := p.float (ns:=[v443,v444]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v446,h446,p⟩ := p.float (ns:=[bits (src 6 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v447,h447,p⟩ := p.float (ns:=[bits (src 7 3) 16 16]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v448,h448,p⟩ := p.float (ns:=[v446,v447]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v449,h449,p⟩ := p.float (ns:=[v439,v442]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v450,h450,p⟩ := p.float (ns:=[v445,v448]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v451,h451,p⟩ := p.float (ns:=[v449,v450]) h rfl rfl rfl rfl (by decide)
  have sum451 := long_sum (w:=3) (h:=16) hn hs (by decide)
    h437 h438 h439 h440 h441 h442 h443 h444 h445 h446 h447 h448 h449 h450 h451
  let lo (k : Nat) := [l 0,l 1,v404,v436].getD k 0
  let hi (k : Nat) := [g 0,g 1,v419,v451].getD k 0
  refine ⟨lo,hi,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  intro k hk
  interval_cases k
  · exact hg 0 (by decide)
  · exact hg 1 (by decide)
  · exact ⟨sum404,sum419⟩
  · exact ⟨sum436,sum451⟩

end Lachesis.Dispatch.Combine.Long
