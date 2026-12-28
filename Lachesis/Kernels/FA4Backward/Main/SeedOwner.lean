import Kernels.FA4Backward.Main.Installed
import Kernels.FA4Backward.Main.Election

/-! # Every barrier seed has one owner in its home block

Every word is initialized by the same elected lane in warp zero. -/

namespace Lachesis.Backward.Main.Init
open Front Setup Script Exec

set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i j c p n : Nat} {b : MbCount}

def Owner (D : Setup S) (t : S.Thread) := warp t = 0 ∧ lane t = leader D t

theorem owner (h : Active D t) (hc : c-c%2 = block t-block t%2) :
    ∃! u, Active D u ∧ block u = c ∧ Owner D u := by
  have bound : 0 < 512 := by decide
  obtain ⟨v,⟨hv,clu,rank,idv⟩,_⟩ := D.rank_thread (t:=t) h.launch
    (Nat.mod_lt c (by decide : 0 < 2)) bound
  rw [D.main t h.launch,D.main_rank] at rank
  rw [D.main t h.launch,(D.main_even _).1,(D.main_even _).1] at clu
  have cv : block v = c := by omega
  have wv : warp v = 0 := by unfold warp; rw [idv]
  obtain ⟨u,⟨⟨lu,bu,wu⟩,e⟩,only⟩ := Active.leader_unique (D:=D) (t:=v) ⟨hv⟩
  refine ⟨u,⟨⟨lu.symm.trans hv⟩,bu.symm.trans cv,wu.symm.trans wv,e⟩,?_⟩
  rintro x ⟨hx,b,w,y⟩
  exact only x ⟨⟨hv.trans hx.launch.symm,cv.trans b.symm,wv.trans w.symm⟩,y⟩

noncomputable def labels (D : Setup S) (t : S.Thread) :=
  ((init D t).filterMap (stamp t)).map (fun z => (z.1,z.2.val))

theorem exists_count (h : Owner D t) (hp : p ∈ offsets) :
    ∃ n, (p,n) ∈ labels D t := by
  suffices p ∈ (labels D t).map Prod.fst by
    obtain ⟨⟨a,b⟩,inside,rfl⟩ := List.mem_map.mp this
    exact ⟨b,inside⟩
  unfold Owner at h
  rw [labels,marks,ite_eq_left h]
  exact hp

theorem distinct (D : Setup S) (t : S.Thread) :
    ((labels D t).map Prod.fst).Nodup := by
  rw [labels,marks]
  split <;> simp only [List.map_cons,List.map_nil] <;> decide

theorem valid_count (h : (p,n) ∈ labels D t) :
    p ∈ offsets ∧ p%8 = 0 ∧ p+8 ≤ 360 ∧
    (Word.mode (.mb (block t) p) 0).state 0 ∅ = .mbar ⟨n,0,n,0⟩ := by
  rw [labels,marks] at h
  split at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals exact ⟨by decide,by decide,by decide,rfl⟩
  cases h

end Lachesis.Backward.Main.Init
#print axioms Lachesis.Backward.Main.Init.owner
#print axioms Lachesis.Backward.Main.Init.valid_count
