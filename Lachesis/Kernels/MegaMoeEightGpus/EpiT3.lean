import Kernels.MegaMoeEightGpus.EpiT1
import Kernels.MegaMoeEightGpus.EpiT2
import Kernels.MegaMoeEightGpus.EpiT4
import Kernels.MegaMoeEightGpus.EpiT5
import Kernels.MegaMoeEightGpus.EpiT6
import Kernels.MegaMoeEightGpus.EpiT7
import Kernels.MegaMoeEightGpus.EpiT8

/-! # The epilogue's shared memory: no other line comes there -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem both_ok {p : Nat} (hp : p < len) : bothOk p = true := all125 (fun n hn => by
  interval_cases n
  exacts [both0, both1, both2, both3, both4, both5, both6, both7, both8, both9, both10, both11, both12, both13, both14, both15, both16, both17, both18, both19, both20, both21, both22, both23, both24, both25, both26, both27, both28, both29, both30, both31, both32, both33, both34, both35, both36, both37, both38, both39, both40, both41, both42, both43, both44, both45, both46, both47, both48, both49, both50, both51, both52]) hp
end Lachesis.MegaMoeEightGpus.Epi
