import Kernels.AllReduce.Ring.Empty
import Kernels.AllReduce.Ring.Pack
import Kernels.AllReduce.Ring.Safety

/-!
# Histories of the four-byte words in the three buffers

The facts needed from the traces are in `History.Slots`. At a fixed
word, `Slots.good` proves the local orders, including in partial calls.
Its key use is `Word.Good.lower`, which does not need a bound on rank
drift. Obtain that bound by `Slots.drift` and then identify the payload
by `Word.Good.payload` or `Word.Good.reload`. At a stall, `Slots.latest`
and `Word.Good.not_blocked` discharge the word wait. At completion,
`Slots.empty` gives the workspace clause of `Output`.
-/

namespace Lachesis.AllReduce

#print axioms Word.Good.reload
#print axioms Word.wait_full
#print axioms Word.Good.not_blocked
#print axioms Word.pair
#print axioms Word.packed_full
#print axioms History.Slots.safe
#print axioms History.Slots.num
#print axioms History.Slots.latest
#print axioms History.Slots.empty

end Lachesis.AllReduce
