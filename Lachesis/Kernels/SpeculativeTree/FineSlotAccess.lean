import Kernels.SpeculativeTree.FineSlotCases
import Kernels.SpeculativeTree.FineMinRead
import Kernels.SpeculativeTree.ChunkLocalAccess
import Kernels.SpeculativeTree.FinePhaseFinish

/-! # Component names and CTA identity of writes to the minimum -/

namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open FinalShared (dynName bytes)
open AllReduce (sharedVec sharedBytes)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t u : S.Thread} {w : H.E}
  {a : Access Location Empty .thread} {i k j o v b : Nat}

theorem reset_component (hv : v < 2^(8*4))
    (at_ : ((writeVec (sharedVec u.1.val u.2.1.val dynName 2048 4 2) .weak 4 [v,b]).own[k]?).bind
      (·[j]?) = some (.acc a))
    (lo : o < 4) (hit : (some t.1.val,.byte dynName (some (t.2.1.val,none)) (2048+o)) ∈ a.fp) :
    u.2.1.val = t.2.1.val ∧ k = 0 ∧ a = ⟨bytes u dynName 2048,.write .weak v⟩ := by
  match k,j with
  | 0,0 =>
    cases at_
    obtain ⟨_,_,eq⟩ := sharedBytes.mem.mp hit
    simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at eq
    exact ⟨eq.2.2.1.1.symm,rfl,by rw [Nat.mod_eq_of_lt hv]; rfl⟩
  | 0,1 =>
    cases at_
    obtain ⟨_,_,eq⟩ := sharedBytes.mem.mp hit
    simp only [Prod.mk.injEq,Loc.byte.injEq] at eq
    omega
  | 0,_+2 => cases at_
  | _+1,_ => cases at_

theorem min_component {z : Nat} {v : Val}
    (at_ : ((takeMin u z v).own[k]?).bind (·[j]?) = some (.acc a))
    (hit : (some t.1.val,.byte dynName (some (t.2.1.val,none)) (2048+o)) ∈ a.fp) :
    u.2.1.val = t.2.1.val ∧ k = 0 ∧ a = ⟨bytes u dynName 2048,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.min 32 true)) [z] 4) (some .ret) v⟩ := by
  match k,j with
  | 0,0 =>
    cases at_
    obtain ⟨_,_,eq⟩ := sharedBytes.mem.mp hit
    simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at eq
    exact ⟨eq.2.2.1.1.symm,rfl,rfl⟩
  | 0,_+1 => cases at_
  | _+1,_ => cases at_

theorem Follow.index_write (Q : Follow H u) (he : H.X.ev w = .own u (u,i) k (.acc a))
    (lt : i < Q.lane.cut) (wr : H.X.Writes w) (lo : o < 4)
    (hit : (some t.1.val,.byte dynName (some (t.2.1.val,none)) (2048+o)) ∈ a.fp) :
    ∃ r, ∃ j : Nat, (i,r) ∈ (Q.d.plan (calls (u.1.val/3)) u).events ∧
      (r.own[k]?).bind (·[j]?) = some (.acc a) ∧ IndexWrite r := by
  obtain ⟨m,j,eq,h⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj eq).2
  rw [ownAt,Q.lane.agree _ lt] at h
  rcases (Q.walk.path.at_step (Nat.zero_le i) (lt.trans_le Q.lane.before)).2 with eq|mem
  · simp [eq] at h
  simp only [Option.bind_some] at h
  obtain ⟨s,hs,ha⟩ := Option.bind_eq_some_iff.mp h
  have op : a.op.writes := by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using wr
  exact ⟨_,j,mem,h,s,List.mem_of_getElem? hs,a,List.mem_of_getElem? ha,
    op,_,_,2048+o,by omega,by omega,hit⟩

end Lachesis.SpeculativeTree.Fine
