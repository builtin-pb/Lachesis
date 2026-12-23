import Proofs.Snapshot.Fp8Gemm.View

/-! # The cluster of a shared byte and of the unit reaching it -/
namespace Lachesis.Gemm
open Front

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G)
  {u : Fin ℓ.nctas} {t : Thread ℓ} {x : Actor} {e f : E}
  {i k r off n : Nat}

namespace View

include v
theorem cta_own {op : Ev Loc} (ev : G.ev e = .own t (t,i) k op) :
    G.ctaOf e = t.1 :=
  v.index.part.events.own_cta ev

theorem cluster_own {op : Ev Loc} (ev : G.ev e = .own (place h u x) (place h u x,i) k op) :
    G.cluOf e = ℓ.clusters.clu u := by
  obtain ⟨_,_,_,_,_,_,cl,_⟩ := v.index.part.events
  rw [Exec.cluOf,v.cta_own ev,cl]
  exact local_to h u x

theorem at_byte {l : Loc} (mem : l ∈ bytes r off n) :
    G.space l = .shared ∧ G.home l = r := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,_,_,_,_,_,sp,home,_⟩ := v.index.part.events
  rw [sp,home]
  exact ⟨rfl,rfl⟩

theorem cta_unit {op : Ev Loc} {acc : Op E .unit}
    (issuer : G.ev f = .own t (t,i) k op)
    (unit : G.ev e = .unit f ⟨bytes r off (n+1),acc⟩) :
    G.ctaOf e = r := by
  obtain ⟨_,_,_,_,_,_,_,sp,home,_⟩ := v.index.part.events
  simp only [Exec.ctaOf,Exec.thOf,unit,issuer,sp,home,bytes,Project.Dynamic.bytes,List.range_succ_eq_map,
    List.map_cons,List.find?_cons]
  rfl

end View
end Lachesis.Gemm
