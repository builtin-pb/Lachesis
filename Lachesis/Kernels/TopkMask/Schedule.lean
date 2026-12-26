import Kernels.TopkMask.Layout
import Kernels.TopkMask.Sites

/-! # From a load of k to the row's time in the stream

The script reaches the parameter read, then the load of k, then the
actions of this turn. The load is necessarily present whenever a
later action is present. Thus even a prefix in which a warp fails
determines all the branches needed to index the warp's sites. -/

namespace Lachesis.TopkMask
open Front
variable {S : Launches} {t : S.Thread}

namespace Sequence
variable (s : Sequence t 0) {i j : Nat}

theorem valid_iff (i : Nat) : i < s.count ↔ assigned t i < rows S.launches[t.1].ℓ := by
  simpa only [Nat.zero_add] using s.valid i

theorem valid_at (hi : i < s.count) : assigned t i < rows S.launches[t.1].ℓ :=
  (s.valid_iff i).mp hi

theorem turn (hi : i < s.count) : (s.atRow i).Correct t i (assigned t i) := by
  simpa only [Nat.zero_add] using s.rows_ok i hi

noncomputable def kPos (i : Nat) :=
  (Entry.first t).length + blockStart s.part i + (Entry.argument t 72 3).length

noncomputable def endPos :=
  (Entry.first t).length + blockStart s.part s.count

theorem part_eq (i : Nat) : s.part i =
    Entry.argument t 72 3 ++ (78,kRecord t (assigned t i) (s.atRow i).limit)::(s.atRow i).actions := by
  simp only [part,Turn.list,Nat.zero_add]

theorem step (i : Nat) :
    (Entry.first t).length + blockStart s.part (i+1) =
      s.kPos i + 1 + (s.atRow i).actions.length := by
  rw [block_succ, s.part_eq, List.length_append, List.length_cons,kPos]
  omega

theorem k_lt (h : i < j) : s.kPos i < (Entry.first t).length + blockStart s.part j := by
  have h1 := s.step i
  have h2 := block_mono s.part (show i+1 ≤ j from h)
  omega

theorem increasing : StrictMono s.kPos := by
  intro i j h
  exact lt_of_lt_of_le (s.k_lt h) (Nat.le_add_right _ _)

theorem part_get (hi : i < s.count) (hj : j < (s.part i).length) :
    s.full[(Entry.first t).length + blockStart s.part i + j]? = (s.part i)[j]? := by
  have lt := block_lt s.part hi hj
  rw [full, actions, Nat.add_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left lt]
  exact block_get s.part hi hj

theorem k_get (hi : i < s.count) :
    s.full[s.kPos i]? = some (78, kRecord t (assigned t i) (s.atRow i).limit) := by
  have lt : (Entry.argument t 72 3).length < (s.part i).length := by simp [s.part_eq]
  rw [kPos, s.part_get hi lt,s.part_eq,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem work_get (hi : i < s.count) (hj : j < (s.atRow i).actions.length) :
    s.full[s.kPos i + 1 + j]? = (s.atRow i).actions[j]? := by
  let p := (Entry.argument t 72 3).length
  have lt : p + (j+1) < (s.part i).length := by
    rw [s.part_eq,List.length_append,List.length_cons]
    unfold p
    omega
  have eq : s.kPos i + 1 + j =
      (Entry.first t).length + blockStart s.part i + (p + (j+1)) := by
    unfold kPos p
    omega
  rw [eq,s.part_get hi lt,s.part_eq,List.getElem?_append_right (Nat.le_add_right p _),
    Nat.add_sub_cancel_left]
  rfl

theorem work_split (hi : i < s.count) :
    ∃ pre post, s.full = pre ++ (s.atRow i).actions ++ post ∧ pre.length = s.kPos i + 1 := by
  let a := (List.range i).flatMap s.part
  let b := ((List.range (s.count-(i+1))).map (i+1+·)).flatMap s.part
  have he : (List.range s.count).flatMap s.part = a ++ s.part i ++ b := by
    have dec : List.range s.count = List.range (i+1) ++
        (List.range (s.count-(i+1))).map (i+1+·) := by
      rw [← List.range_add, Nat.add_sub_of_le hi]
    rw [dec, List.flatMap_append, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  refine ⟨Entry.first t ++ a ++ Entry.argument t 72 3 ++
    [(78,kRecord t (assigned t i) (s.atRow i).limit)],b ++ s.done,?_,?_⟩
  · simp only [full, actions, he, s.part_eq i, List.append_assoc,
      List.cons_append, List.nil_append]
  · simp [kPos,a,blockStart,Nat.add_assoc]

theorem position {n : Nat} {v : Nat × Record} (h : s.full[n]? = some v) :
    (v ∈ Entry.first t) ∨
    (∃ i < s.count, n ≤ s.kPos i ∧ (v ∈ Entry.argument t 72 3 ∨
        v = (78,kRecord t (assigned t i) (s.atRow i).limit))) ∨
    (∃ i < s.count, ∃ j, n = s.kPos i + 1 + j ∧ (s.atRow i).actions[j]? = some v) ∨
    (∃ j, n = s.endPos + j ∧ s.done[j]? = some v) := by
  rw [full, actions] at h
  by_cases hn : n < (Entry.first t).length
  · rw [List.getElem?_append_left hn] at h
    exact .inl (List.mem_of_getElem? h)
  rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at h
  by_cases hw : n - (Entry.first t).length < blockStart s.part s.count
  · rw [List.getElem?_append_left hw] at h
    obtain ⟨i,hi,j,eq,get⟩ := block_position s.part h
    rw [s.part_eq] at get
    by_cases hb : j < (Entry.argument t 72 3).length
    · rw [List.getElem?_append_left hb] at get
      exact .inr (.inl ⟨i,hi,by unfold kPos; omega,.inl (List.mem_of_getElem? get)⟩)
    rw [List.getElem?_append_right (Nat.le_of_not_lt hb)] at get
    cases he : j - (Entry.argument t 72 3).length with
    | zero =>
      rw [he] at get
      exact .inr (.inl ⟨i,hi,by unfold kPos; omega,.inr (Option.some.inj get).symm⟩)
    | succ u =>
      rw [he] at get
      exact .inr (.inr (.inl ⟨i,hi,u,by unfold kPos; omega,get⟩))
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hw)] at h
    exact .inr (.inr (.inr ⟨n-(Entry.first t).length-blockStart s.part s.count,
      by unfold endPos; omega,h⟩))

end Sequence

namespace History.Trace
variable {H : History S} (T : H.Trace t) {i j : Nat}

theorem limit (he : S.prog.Executes H.runs H.X) (hi : i < T.seq.count)
    (seen : T.seq.kPos i < T.path.count) :
    (T.seq.atRow i).limit = .num (k S.launches[t.1].ℓ (assigned t i)) :=
  H.layout.executed_k he (T.seq.valid_at hi) (T.get seen (T.seq.k_get hi))

theorem earlier_limit {E : H.E} {n : Nat} {x : Ev (Option Nat × Loc)}
    (he : H.X.ev E = .own t (t,T.path.pos j) n x) (hj : j < T.path.count)
    (hi : i < T.seq.count) (seen : T.seq.kPos i < j) :
    (T.seq.atRow i).limit = .num (k S.launches[t.1].ℓ (assigned t i)) :=
  H.layout.earlier_k (T.seq.valid_at hi) (T.get (seen.trans hj) (T.seq.k_get hi)) he (T.path.inc seen)

theorem value (hi : i < T.seq.count)
    (limit : (T.seq.atRow i).limit = .num (k S.launches[t.1].ℓ (assigned t i))) :
    (T.seq.atRow i).value = k S.launches[t.1].ℓ (assigned t i) ∧
    (T.seq.atRow i).ordinary t = Sites.ordinary S.launches[t.1].ℓ (t.2.1.val/3) i := by
  obtain ⟨_,hc⟩ := H.call t.1
  have hm : k S.launches[t.1].ℓ (assigned t i) < 2^32 :=
    (hc.limits _ (T.seq.valid_at hi)).2.trans_lt
      (hc.width.2.2.trans_lt (by decide))
  have hv : (T.seq.atRow i).value = k S.launches[t.1].ℓ (assigned t i) := by
    rw [Turn.value, limit]
    exact Nat.mod_eq_of_lt hm
  exact ⟨hv,by rw [Turn.ordinary,hv,Nat.mod_eq_of_lt hm]; rfl⟩

/-- The counters just before a turn or the final meeting depend on the
earlier k values. They do not depend on the current k. -/
theorem counters (hi : i ≤ T.seq.count)
    (limits : ∀ j < i, (T.seq.atRow j).limit = .num (k S.launches[t.1].ℓ (assigned t j))) :
    (T.seq.atRow i).phase =
        Radix.meetingsBefore (Sites.ordinary S.launches[t.1].ℓ (t.2.1.val/3)) i ∧
    (T.seq.atRow i).meets = Sites.base S.launches[t.1].ℓ (t.2.1.val/3) i := by
  induction i with
  | zero => exact ⟨T.phase,T.meets⟩
  | succ i ih =>
    obtain ⟨hp,hm⟩ := ih (by omega) (fun j hj => limits j (by omega))
    have h := (T.value hi (limits i (by omega))).2
    have valid := T.seq.valid_at hi
    unfold assigned at valid
    rw [T.seq.phase i hi, T.seq.meets i hi, Turn.nextPhase, Turn.nextMeet,
      h, Radix.meetingsBefore, Sites.base, Sites.width, ite_eq_left valid, hp, hm]
    exact ⟨rfl,rfl⟩

end History.Trace
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Trace.counters
