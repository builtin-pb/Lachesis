import Kernels.FA4Backward.Main.HandleSafeGate
import Kernels.FA4Backward.Main.HandleSafeBytes

/-! # Ready for the paired deallocation

A covered handle read, even in the done part of a stall, has a
predecessor sync at barrier five. The sync orders the local store
before the load. The grant and the hand-over byte determine all four
loaded bytes regardless of the choices of read sources.
-/

namespace Lachesis.Backward.Main.Handle

theorem Census.ready {S : Front.Launches} {H : History S}
    (ev : Census H) (D : Setup S) : HandleReady H := by
  intro t ht i v hr covered
  obtain ⟨j,lt,site⟩ := ev.load t ht i v hr covered
  obtain ⟨r,read⟩ := covered (k:=0) (j:=0)
    (y:=.acc ⟨sharedBytes (Setup.block t) 288 4,.read .weak .ret v⟩) (by rw [ownAt,hr]; rfl)
  exact ev.zero D read (ev.published D ht read lt site)

end Lachesis.Backward.Main.Handle

#print axioms Lachesis.Backward.Main.Handle.Census.ready
