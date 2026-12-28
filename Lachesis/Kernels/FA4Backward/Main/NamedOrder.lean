import Kernels.FA4Backward.Main.NamedPosition

/-! # Ranking the common prefix by instruction address

The first register instruction is at a different PC for different roles.
All pair of cluster instructions precede all three PCs. At each of these
collectives a peer in the same warp has the same slot even when an elected
lane performs additional intervening work. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {f : List Act}
    {i j m : Nat} {a b : Act} {x y : Point}

def line : Point → Nat
  | .broadcast p _ | .check p _ => p

private def first (D : Setup S) (t : S.Thread) := prologue D t ++ [firstAction t]

private theorem decomposition (D : Setup S) (t : S.Thread) :
    actions D t = first D t ++ role D t := by
  rw [actions,first,List.append_assoc]; rfl

open Init in
private theorem ordered (D : Setup S) (t : S.Thread) :
    (((first D t).filterMap point).map line).Pairwise (· < ·) := by
  have pro : (((prologue D t ++ [firstAction t]).filterMap point).map line).Pairwise (· < ·) := by
    simp only [prologue,headerActs,loader,Init.program,Init.init,Init.meeting,Init.seeds,List.filterMap_append,
      gate_points,List.filterMap_cons,List.filterMap_nil,picked,fixed,elect,together,point,
      ite_self,firstAction,regPC]
    split_ifs <;>
      simp only [List.filterMap_cons,List.filterMap_nil,List.filterMap_append,point,
        List.map_append,List.map_cons,List.map_nil,line] <;> decide
  exact pro

private theorem sorted
    (ord : ((f.filterMap point).map line).Pairwise (· < ·))
    (ha : f[i]? = some a) (hx : point a = some x)
    (hb : f[j]? = some b) (hy : point b = some y) (lt : i < j) :
    line x < line y := by
  induction f generalizing i j with
  | nil => cases ha
  | cons c f ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hb' : f[j]? = some b := hb
      cases i with
      | zero =>
        cases ha
        simp only [List.filterMap_cons,hx,List.map_cons,List.pairwise_cons] at ord
        exact ord.1 _ (List.mem_map.mpr ⟨y,List.mem_filterMap.mpr
          ⟨b,List.mem_of_getElem? hb',hy⟩,rfl⟩)
      | succ i =>
        apply ih (i:=i) (j:=j) _ ha hb' (by omega)
        cases hc : point c <;>
          simp only [List.filterMap_cons,hc,List.map_cons,List.pairwise_cons] at ord
        · exact ord
        exact ord.2

private theorem project (ha : f[i]? = some a) (hx : point a = some x) :
    (f.filterMap point)[((f.take i).filterMap point).length]? = some x := by
  induction f generalizing i with
  | nil => cases ha
  | cons c f ih =>
    cases i with
    | zero =>
      cases ha
      simp [hx]
    | succ i =>
      cases hc : point c <;> simp only [List.filterMap_cons,hc,List.take_succ_cons,
        List.length_cons,List.getElem?_cons_succ] <;> exact ih ha

private theorem lift (hm : (f.filterMap point)[m]? = some x) :
    ∃ i a, f[i]? = some a ∧ point a = some x ∧
      ((f.take i).filterMap point).length = m := by
  induction f generalizing m with
  | nil => cases hm
  | cons c f ih =>
    cases hc : point c with
    | none =>
      simp only [List.filterMap_cons,hc] at hm
      obtain ⟨i,a,ha,hx,eq⟩ := ih hm
      exact ⟨i+1,a,ha,hx,by simp [hc,eq]⟩
    | some p =>
      cases m with
      | zero =>
        simp only [List.filterMap_cons,hc,List.getElem?_cons_zero,Option.some.injEq] at hm
        subst x
        exact ⟨0,c,rfl,hc,rfl⟩
      | succ m =>
        simp only [List.filterMap_cons,hc,List.getElem?_cons_succ] at hm
        obtain ⟨i,a,ha,hx,eq⟩ := ih hm
        exact ⟨i+1,a,ha,hx,by simp [hc,eq]⟩

def PointAt (D : Setup S) (t : S.Thread) (i : Nat) (x : Point) :=
  i ≤ (prologue D t).length ∧ ∃ a, (actions D t)[i]? = some a ∧ point a = some x

private theorem bound (h : i ≤ (prologue D t).length) : i < (first D t).length := by
  simp only [first,List.length_append,List.length_singleton]
  omega

private theorem transfer (h : i ≤ (prologue D t).length)
    (ha : (actions D t)[i]? = some a) : (first D t)[i]? = some a := by
  rwa [decomposition,List.getElem?_append_left (bound h)] at ha

theorem PointAt.compare (a : PointAt D t i x) (b : PointAt D t j y) (lt : i < j) :
    line x < line y := by
  obtain ⟨li,_,hi,hx⟩ := a
  obtain ⟨lj,_,hj,hy⟩ := b
  exact sorted (ordered D t) (transfer li hi) hx (transfer lj hj) hy lt

theorem PointAt.peer (a : PointAt D t i x) (same : SameWarp t u) :
    ∃ j, PointAt D u j x ∧ slot D u j = slot D t i := by
  obtain ⟨li,_,hi,hx⟩ := a
  have eq : (first D t).filterMap point = (first D u).filterMap point := by
    have id : tid t/128 = tid u/128 := by
      have e := same.2.2
      unfold warp at e
      omega
    simp only [first,List.filterMap_append,prologue_agree D same,List.filterMap_cons,
      firstAction,together,point,id]
  have proj : ((first D u).filterMap point)[slot D t i]? = some x := by
    rw [← eq,slot,decomposition,List.take_append_of_le_length (bound li).le]
    exact project (transfer li hi) hx
  obtain ⟨j,b,hj,hp,hs⟩ := lift proj
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  have le : j ≤ (prologue D u).length := by
    simp only [first,List.length_append,List.length_singleton] at lt
    omega
  refine ⟨j,⟨le,b,?_,hp⟩,?_⟩
  · rwa [decomposition,List.getElem?_append_left lt]
  rwa [slot,decomposition,List.take_append_of_le_length lt.le]

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.PointAt.peer
#print axioms Lachesis.Backward.Main.Named.PointAt.compare
