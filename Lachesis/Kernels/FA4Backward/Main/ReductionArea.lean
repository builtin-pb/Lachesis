import Kernels.FA4Backward.Main.ReductionScan
import Kernels.FA4Backward.Main.GuardRegion
import Kernels.FA4Backward.Main.TrafficRegion

/-! # No other section can reach dQ staging -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


open Traffic

private theorem query_site (hw : warp t < 4)
    (entry : (Main.actions D t)[j]? = some a) (hs : shape t a m r)
    (op : Query D t a) (target : ¬ Fits skip r) : EntryAt D t j a := by
  have eq : Main.actions D t = Load.lead D t ++ program D t := by
    simp only [Load.lead,Main.actions,Main.role,ite_eq_left hw,List.append_assoc,List.singleton_append]
  rw [eq] at entry
  by_cases early : j < (Load.lead D t).length
  · rw [List.getElem?_append_left early] at entry
    have none : point a = none := by cases op <;> rfl
    exfalso
    apply target
    apply skipped
    rcases Port.header entry with head|⟨_,p,_,_,mark,rfl⟩
    · cases head with
      | start | fence =>
        obtain ⟨rfl,_⟩ := hs
        simp [Fits,Entry.start,initFence,Ev.fp]
      | _ => cases none
    obtain ⟨rfl,_⟩ := hs
    simp [Fits,Main.seed,Ev.fp]
    exact fun _ _ hl => small (Init.valid_count (Init.marked mark)).1 _ hl
  rw [List.getElem?_append_right (by omega)] at entry
  have out := Scan.role D t entry hs target
  rwa [Nat.add_sub_of_le (not_lt.mp early)] at out

theorem locate (path : Evidence D H pos) (large : 215040 ≤ p)
    (ni : ¬H.X.IsInit x) (hi : H.X.In x (some 1,sm c p)) :
    ∃ t j a m r, Active D t ∧ warp t < 4 ∧ EntryAt D t j a ∧
      (H.runs t)[pos t j]? = some r ∧ shape t a m r ∧ AtIssue H t (pos t j) x := by
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,sm c p) := by
    unfold sm; infer_instance
  have which := (Option.some.inj (History.private_tag ni hi (by rw [Load.shared_space D]; decide))).symm
  obtain ⟨t,h,i,a,m,r,entry,hr,hs,atI⟩ := observe (D:=D) (pos:=pos) (fun t h => path.emb h)
    ni hi (by simp [aux,sm_eq]; omega) which
  have target : ¬ Fits skip r := by
    intro z
    have bad := visit hi atI hr z
    simp only [skip,sm_eq] at bad
    omega
  have site := Survey.script h entry hs target
  rw [Nat.zero_add] at site
  cases site with
  | load z => exact (Nat.not_lt_of_le large
      (Guard.below_query (pos:=pos) path.runs h z hr hs atI hi)).elim
  | query hw op => exact ⟨_,_,_,_,_,h,hw,query_site hw entry hs op target,hr,hs,atI⟩
  | turn _ _ _ op =>
    have := visit hi atI hr (ds op hs)
    simp only [sm_eq,withinSm,AreaDS] at this
    omega

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.locate
