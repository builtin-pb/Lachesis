import Kernels.MegaMoe.EpiT1
import Kernels.MegaMoe.EpiT2
import Kernels.MegaMoe.EpiT4
import Kernels.MegaMoe.EpiT5
import Kernels.MegaMoe.EpiT6

/-! # The epilogue's shared memory: no other line comes there -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe

set_option maxRecDepth 100000

theorem both_ok {p : Nat} (hp : p < len) : bothOk p = true := all125 (fun n hn => by
  have h : n ∈ List.range 48 := List.mem_range.2 hn
  rw [show List.range 48 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] from rfl] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [both0, both1, both2, both3, both4, both5, both6, both7, both8, both9, both10, both11, both12, both13, both14, both15, both16, both17, both18, both19, both20, both21, both22, both23, both24, both25, both26, both27, both28, both29, both30, both31, both32, both33, both34, both35, both36, both37, both38, both39, both40, both41, both42, both43, both44, both45, both46, both47]) hp
end Lachesis.MegaMoe.Epi
