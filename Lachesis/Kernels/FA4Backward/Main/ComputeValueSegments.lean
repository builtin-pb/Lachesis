import Kernels.FA4Backward.Main.ComputeValueRuns

/-! # Locating a marked action in the warmup, loop or drain -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {d k m i : Nat} {a : Act}

theorem marked_segment (he : lane t = leader D t)
    (atK : (products D t)[k]? = some a) (markK : mark t d a = true) :
    ((warm D t).map (mark t d))[k]? = some true ∨
    (∃ s < more D t, ∃ l, k = 53+98*s+l ∧
      ((turn D t s).map (mark t d))[l]? = some true) ∨
    ∃ l, k = 53+98*more D t+l ∧
      ((a1446 D t (more D t)).map (mark t d))[l]? = some true := by
  have len := (warm_sites he).1
  rw [products] at atK
  by_cases hk : k < (warm D t).length
  · rw [List.getElem?_append_left hk] at atK
    left
    rw [List.getElem?_map,atK,Option.map_some,markK]
  rw [List.getElem?_append_right (by omega)] at atK
  by_cases eq : (warm D t).length = k
  · rw [eq,Nat.sub_self,List.getElem?_cons_zero] at atK
    obtain rfl := Option.some.inj atK
    rw [mark_wait] at markK
    cases markK
  let j := k-53
  rw [show k-(warm D t).length = j+1 by unfold j; omega,List.getElem?_cons_succ] at atK
  have count (s : Nat) : (turn D t s).length = 98 := (turn_sites he s).1
  have size : (turns D t 0 (more D t)).length = 98*more D t := by
    simp [turns,List.length_flatMap,count,Nat.mul_comm]
  by_cases mid : j < 98*more D t
  · have small : j/98 < more D t := by omega
    rw [List.getElem?_append_left (by omega),
      show j = 98*(j/98)+j%98 from (Nat.div_add_mod j 98).symm,turns,← List.range_eq_range',
      List.flatMap_def,flatten_getElem? (n:=98) (fun l hl => by
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp hl
        exact count s) (by omega : j%98 < 98),List.getElem?_map,List.getElem?_range small,
      Option.map_some,Option.bind_some] at atK
    refine .inr (.inl ⟨_,small,j%98,by unfold j; omega,?_⟩)
    rw [List.getElem?_map,atK,Option.map_some,markK]
  rw [List.getElem?_append_right (by omega),size] at atK
  refine .inr (.inr ⟨j-98*more D t,by unfold j; omega,?_⟩)
  rw [List.getElem?_map,atK,Option.map_some,markK]

inductive Destination (D : Setup S) (t : S.Thread) : Nat → Nat → Prop where
  | score {m i : Nat} (hm : m < work D t) (hi : i < 8) : Destination D t 0 (scoreAt m i)
  | gv {m i : Nat} (hm : m < work D t) (hi : i < 8) : Destination D t 256 (gvAt m i)
  | key {m i : Nat} (hm : m < work D t) (hi : i < 8) : Destination D t 384 (dkAt D t m i)
  | value {m i : Nat} (hm : m < work D t) (hi : i < 8) : Destination D t 128 (dvAt m i)
  | query {m q i : Nat} (hm : m < work D t) (hq : q < 2) (hi : i < 8) :
      Destination D t 64 (dqAt D t m q i)

theorem destination (ht : Active D t) (he : lane t = leader D t)
    (atK : (products D t)[k]? = some a) (markK : mark t d a = true) :
    Destination D t d k := by
  have pos := ht.tiles.1
  rcases marked_segment he atK markK with hit|⟨s,hs,l,rfl,hit⟩|⟨l,rfl,hit⟩
  · rcases warm_run he hit with ⟨lo,up,rfl⟩|⟨lo,up,rfl⟩|⟨lo,up,rfl⟩
    · rw [show k = scoreAt 0 (k-7) by rw [scoreAt,ite_eq_left rfl]; omega]
      exact .score pos (by omega)
    · rw [show k = gvAt 0 (k-26) by rw [gvAt,ite_eq_left rfl]; omega]
      exact .gv pos (by omega)
    rw [show k = dvAt 0 (k-42) by rw [dvAt,ite_eq_left rfl]; omega]
    exact .value pos (by omega)
  · have cur : s < work D t := by unfold more at hs; omega
    have nextTile : s+1 < work D t := by unfold more at hs; omega
    rcases middle_run he s hit with
      ⟨lo,up,rfl⟩|⟨lo,up,rfl⟩|⟨lo,up,rfl⟩|⟨up,odd,rfl⟩|⟨lo,up,rfl⟩
    · rw [show 53+98*s+l = scoreAt (s+1) (l-4) by
        rw [scoreAt,ite_eq_right (by omega : s+1 ≠ 0)]; omega]
      exact .score nextTile (by omega)
    · rw [show 53+98*s+l = dkAt D t s (l-23) by
        rw [dkAt,ite_eq_right (by omega : s ≠ more D t)]; omega]
      exact .key cur (by omega)
    · rw [show 53+98*s+l = gvAt (s+1) (l-36) by
        rw [gvAt,ite_eq_right (by omega : s+1 ≠ 0)]; omega]
      exact .gv nextTile (by omega)
    · rw [show 53+98*s+l = dqAt D t s ((l-50)/16) ((l-50)%16/2) by
        rw [dqAt,ite_eq_right (by omega : s ≠ more D t)]; omega]
      exact .query cur (by omega) (by omega)
    rw [show 53+98*s+l = dvAt (s+1) (l-88) by
        rw [dvAt,ite_eq_right (by omega : s+1 ≠ 0)]; omega]
    exact .value nextTile (by omega)
  have last : more D t < work D t := by unfold more; omega
  rcases drain_run he _ hit with ⟨lo,up,rfl⟩|⟨up,odd,rfl⟩
  · rw [show 53+98*more D t+l = dkAt D t (more D t) (l-9) by
      rw [dkAt,ite_eq_left rfl]; omega]
    exact .key last (by omega)
  rw [show 53+98*more D t+l = dqAt D t (more D t) ((l-26)/16) ((l-26)%16/2) by
    rw [dqAt,ite_eq_left rfl]; omega]
  exact .query last (by omega) (by omega)

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.destination
