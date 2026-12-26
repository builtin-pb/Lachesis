import Kernels.MegaMoeEightGpus.StageN
import Kernels.MegaMoeEightGpus.StageA2
import Kernels.MegaMoeEightGpus.Jobs
import Kernels.MegaMoeEightGpus.OwnOver
import Kernels.MegaMoeEightGpus.ToldB
import Kernels.MegaMoeEightGpus.Clear
import Kernels.MegaMoeEightGpus.Places5
import Kernels.MegaMoeEightGpus.PutA
import Kernels.MegaMoeEightGpus.Farewell
import Kernels.MegaMoeEightGpus.FarewellPoll
import Kernels.MegaMoeEightGpus.PlacesA
import Kernels.MegaMoeEightGpus.OutTake
import Kernels.MegaMoeEightGpus.Told13

/-! # What the pool and the slices stand on -/

namespace Lachesis.MegaMoeEightGpus
variable {k : Job} {C : Calls}
/-- Where it reads whether another rank has stored. -/
theorem fetches_all (W : World k C) : Fetches W := World.fetches (World.experts (uses_all W))
end Lachesis.MegaMoeEightGpus
