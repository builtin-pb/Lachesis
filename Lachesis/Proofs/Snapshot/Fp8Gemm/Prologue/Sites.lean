import Proofs.Snapshot.Fp8Gemm.Prologue.Gate
import Proofs.Snapshot.Shared.Project.Cluster

/-! # Prologue boundaries checked on the decoded code -/

namespace Lachesis.Gemm.Prologue
open Project

set_option maxRecDepth 64000
set_option maxHeartbeats 30000000

theorem send5 : Send 5 16 := ⟨by by_reduction,by decide,by decide⟩
theorem elect9 : Nominate 6 18 :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem send50 : Send 50 55 := ⟨by by_reduction,by decide,by decide⟩
theorem elect54 : Nominate 51 57 :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem send104 : Send 106 92 := ⟨by by_reduction,by decide,by decide⟩
theorem elect108 : Nominate 107 94 :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

theorem gate57 : Gate 57 104 0 62 67 68 1 := by
  refine ⟨⟨?_,by decide,by decide⟩,by decide,⟨?_,?_,by decide,?_⟩,?_,⟨?_,?_,?_,?_⟩,
    by decide,by decide,?_,?_,⟨?_,?_,by decide,?_⟩,?_⟩ <;> by_reduction

theorem gate111 : Gate 113 143 1 99 103 104 := by
  refine ⟨⟨?_,by decide,by decide⟩,by decide,⟨?_,?_,by decide,?_⟩,?_,⟨?_,?_,?_,?_⟩,
    by decide,by decide,?_,?_,⟨?_,?_,by decide,?_⟩,?_⟩ <;> by_reduction

theorem gate142 : Gate 144 161 3 119 123 124 := by
  refine ⟨⟨?_,by decide,by decide⟩,by decide,⟨?_,?_,by decide,?_⟩,?_,⟨?_,?_,?_,?_⟩,
    by decide,by decide,?_,?_,⟨?_,?_,by decide,?_⟩,?_⟩ <;> by_reduction

theorem gate161 : Gate 163 185 4 133 137 138 := by
  refine ⟨⟨?_,by decide,by decide⟩,by decide,⟨?_,?_,by decide,?_⟩,?_,⟨?_,?_,?_,?_⟩,
    by decide,by decide,?_,?_,⟨?_,?_,by decide,?_⟩,?_⟩ <;> by_reduction

theorem gate185 : Gate 187 217 5 150 155 154 := by
  refine ⟨⟨?_,by decide,by decide⟩,by decide,⟨?_,?_,by decide,?_⟩,?_,⟨?_,?_,?_,?_⟩,
    by decide,by decide,?_,?_,⟨?_,?_,by decide,?_⟩,?_⟩ <;> by_reduction

theorem gate217 : Gate 219 240 3 171 175 176 := by
  refine ⟨⟨?_,by decide,by decide⟩,by decide,⟨?_,?_,by decide,?_⟩,?_,⟨?_,?_,?_,?_⟩,
    by decide,by decide,?_,?_,⟨?_,?_,by decide,?_⟩,?_⟩ <;> by_reduction

theorem gap5 : gap 0 5 program.body := by by_reduction
theorem gap50 : gap 10 50 program.body := by by_reduction
theorem gap57 : gap 55 57 program.body := by by_reduction
theorem gap104 : gap 104 106 program.body := by by_reduction
theorem gap111 : gap 111 113 program.body := by by_reduction
theorem gap142 : gap 143 144 program.body := by by_reduction
theorem gap161 : gap 161 163 program.body := by by_reduction
theorem gap185 : gap 185 187 program.body := by by_reduction
theorem gap217 : gap 217 219 program.body := by by_reduction
theorem gap248 : gap 240 250 program.body := by by_reduction
theorem gap348 : gap 252 371 program.body := by by_reduction

theorem after_arrival : Interval.check ⟨0,251,[]⟩ program.body := by by_reduction
theorem after_wait : Interval.check ⟨0,371,[]⟩ program.body := by by_reduction
theorem fence : program.body[250]? = some (none,.fence (.restricted .mbarInit)) := by by_reduction
theorem arrive : program.body[251]? = some (none,.cluArrive .relaxed) := by by_reduction
theorem wait : program.body[371]? = some (none,.cluWait) := by by_reduction

end Lachesis.Gemm.Prologue
