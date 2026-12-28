import Kernels.FA4Backward.Main.ComputeValuePartial

/-! # Tensor loads of the final words of a bundle or pass

The score and dP reads are at fixed positions in the transfer.
In the epilogues use the same row and feature as the gradient cell.
These slots include both the split (dQ) and wide (dK, dV) output. -/

namespace Lachesis.Backward.Main.Product.Issued
open Front Setup Exec
open Compute (Producer Transfer)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {d m j : Nat}
  {r : Transfer} {pos : Nat → Nat}

theorem score_read (x : Issued D H j) (p : Producer D)
    (h : r.Valid D p.t p.i) (all : S.prog.Executes H.runs H.X)
    (present : ∀ i z, (r.records p.t p.i m []).reverse[i]? = some z →
      (H.runs p.t)[pos i]? = some z) (hd : d < 2)
    (rank : block p.t = block x.t+j) (wide : x.p.x.m = 256) (dst : x.p.x.d = 256*d)
    (edge : let l : Place := (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column))
            ∀ o e v, H.X.ev o = .own p.t (p.t,pos (p.readSite d)) 0 (.issue .tcLd) →
              H.X.ev e = .unit o ⟨[l],.read .weak (.feed .tmem) v⟩ →
              ∀ w z, H.X.ev w = .unit x.o ⟨outFp x.t j x.p.x,.write .weak z⟩ → H.X.rf w l e) :
    (if d=0 then r.score p.g p.j else r.gv p.g p.j) = x.result (tid p.t%128) p.column := by
  obtain ⟨o,e,v,k,own,read,eq⟩ := p.score_event h all present hd
  refine eq.trans (x.received ?_ read (edge o e v own read) k)
  rw [x.ready.layout.out_get x.t j (by omega : tid p.t%128 < x.p.x.m/2) p.column_lt,
    x.active.launch,x.ready.layout.wide wide,dst,rank]

theorem query_slot (x : Issued D H j) (y : Cell) (he : y.e < 128)
    (hm : x.p.x.m = 128) :
    (outFp x.t j x.p.x)[128*(4*(y.i%16)+y.h%4)+y.e]? =
      some (some 1,.cell (block x.t+j) (Strips.queryWord y/4%128) (64+y.e%64)) := by
  have hd : x.p.x.d = 64 := by
    rcases x.ready.layout.form with form|form
    · exact form.2.2.1
    have := form.1
    omega
  rw [x.ready.layout.out_get x.t j (by omega : 4*(y.i%16)+y.h%4 < x.p.x.m/2) he,
    x.active.launch,x.ready.layout.narrow hm,hd,
    show Strips.queryWord y/4%128 = 4*(y.i%16)+y.h%4+64*(y.e/64) by
      unfold Strips.queryWord; omega]

theorem key_slot (x : Issued D H j) (y : Cell) (he : y.e < 128)
    (hm : x.p.x.m = 256) (hd : x.p.x.d = if y.x = .v then 128 else 384) :
    (outFp x.t j x.p.x)[128*(y.i%128)+y.e]? =
      some (some 1,.cell (block x.t+j) (y.i%128) ((if y.x = .v then 128 else 384)+y.e)) := by
  rw [x.ready.layout.out_get x.t j (by omega : y.i%128 < x.p.x.m/2) he,
    x.active.launch,x.ready.layout.wide hm,hd]

end Lachesis.Backward.Main.Product.Issued
#print axioms Lachesis.Backward.Main.Product.Issued.score_read
#print axioms Lachesis.Backward.Main.Product.Issued.query_slot
#print axioms Lachesis.Backward.Main.Product.Issued.key_slot
