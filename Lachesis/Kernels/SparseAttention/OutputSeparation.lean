import Kernels.SparseAttention.OutputOwner
import Kernels.SparseAttention.OutputProjectionProgram
import Kernels.SparseAttention.OutputCoverage

/-! # A softmax lane cannot write one global byte twice -/

namespace Lachesis.SparseAttention.Output
open Front

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {r s : Nat}
    {H : History k d} {l : Loc} {a b : List Loc}

private theorem distinct (t : Thread k) : (ports t).Nodup := by
  unfold ports bulkPorts
  split_ifs <;> decide

def Separated (a b : List Loc) := ∀ l ∈ a, l ∉ b

private theorem row (H : Setup k d) (t : Thread k) (hr : r < rows k) :
    (rowBytes t r).Pairwise Separated := by
  rw [rowBytes,List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj lt l hl hl'
  have neq := (List.pairwise_iff_getElem.mp (distinct t)) i j hi hj lt
  exact neq (Port.resolve H hr hr (List.getElem_mem hi) (List.getElem_mem hj) hl hl').2.1

theorem rows_equal (H : Setup k d) (hr : r < rows k) (hs : s < rows k)
    (ha : a ∈ rowBytes t r) (hb : b ∈ rowBytes u s) (la : l ∈ a) (lb : l ∈ b) :
    r = s ∧ (t.1 = u.1 → t = u) := by
  obtain ⟨_,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,hq,rfl⟩ := List.mem_map.mp hb
  have eq := Port.resolve H hr hs hp hq la lb
  exact ⟨eq.1,eq.2.2⟩

private theorem separate (H : Setup k d) (t : Thread k) {rs : List Nat} (nodup : rs.Nodup)
    (small : ∀ r ∈ rs, r < rows k) : (rs.flatMap (rowBytes t)).Pairwise Separated := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨notMem,tail⟩ := List.nodup_cons.mp nodup
    have hr := small r (.head _)
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨row H t hr,ih tail (fun s hs => small s (.tail _ hs)),?_⟩
    intro a ha b hb l la lb
    obtain ⟨s,hs,hb⟩ := List.mem_flatMap.mp hb
    exact notMem ((rows_equal H hr (small s (.tail _ hs)) ha hb la lb).1.symm ▸ hs)

theorem listing (paths : H.Paths) (hw : wp t < 4) (live : H.runs t ≠ []) :
    (H.runs t).filterMap footprint = (route k H.runs t.1).flatMap (rowBytes t) := by
  obtain ⟨_,_,path⟩ := paths t live
  exact Projects.project H.setup H.issued.2.2 hw path

def Listed (H : History k d) : Prop :=
  ∀ {t : Thread k}, wp t < 4 → H.runs t ≠ [] → ∃ rest,
    (H.runs t).filterMap footprint ++ rest = (route k H.runs t.1).flatMap (rowBytes t)

theorem listed (paths : H.Paths) : Listed H := by
  intro t hw live
  exact ⟨[],by rw [List.append_nil,listing paths hw live]⟩

theorem Listed.location (paths : Listed H) (hw : wp t < 4) {i : Nat} {recd : Rec}
    (hi : (H.runs t)[i]? = some recd) (mark : footprint recd = some a) :
    H.runs t ≠ [] ∧ ∃ r ∈ route k H.runs t.1, a ∈ rowBytes t r := by
  have live : H.runs t ≠ [] := by intro e; simp [e] at hi
  have mem : a ∈ (H.runs t).filterMap footprint :=
    List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? hi,mark⟩
  obtain ⟨xs,eq⟩ := paths hw live
  exact ⟨live,List.mem_flatMap.mp (by rw [← eq]; exact List.mem_append_left _ mem)⟩

theorem Listed.index (paths : Listed H) (hw : wp t < 4) {i j : Nat} {x y : Rec}
    (hi : (H.runs t)[i]? = some x) (ma : footprint x = some a) (la : l ∈ a)
    (hj : (H.runs t)[j]? = some y) (mb : footprint y = some b) (lb : l ∈ b) : i = j := by
  have live := (paths.location hw hi ma).1
  have h := separate H.setup t (simple H.setup H.issued.2.2 live) (fun _ hr => route_lt H.setup hr)
  obtain ⟨xs,eq⟩ := paths hw live
  rw [← eq,List.pairwise_append] at h
  have h := h.1
  rw [List.pairwise_filterMap,List.pairwise_iff_getElem] at h
  obtain ⟨bi,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨bj,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (h _ _ bi bj lt _ ma _ mb _ la lb).elim
  · exact eq
  · exact (h _ _ bj bi gt _ mb _ ma _ lb la).elim

theorem location (paths : H.Paths) (hw : wp t < 4) {i : Nat} {recd : Rec}
    (hi : (H.runs t)[i]? = some recd) (mark : footprint recd = some a) :
    H.runs t ≠ [] ∧ ∃ r ∈ route k H.runs t.1, a ∈ rowBytes t r :=
  Listed.location (listed paths) hw hi mark

theorem index (paths : H.Paths) (hw : wp t < 4) {i j : Nat} {x y : Rec}
    (hi : (H.runs t)[i]? = some x) (ma : footprint x = some a) (la : l ∈ a)
    (hj : (H.runs t)[j]? = some y) (mb : footprint y = some b) (lb : l ∈ b) : i = j :=
  Listed.index (listed paths) hw hi ma la hj mb lb

end Lachesis.SparseAttention.Output
