import Kernels.GatedDelta.ProtocolSchedule

/-! # From a projected action prefix to task and rank

Use the position of a marked record among the preceding marked records.
A word may have occurred many times. Nothing relies on identifying a
position by searching for an equal operation. -/

namespace Lachesis.GatedDelta.Protocol
open Front

def script (k : KLaunch) (c w lane : Nat) (elect : Bool) : List (Nat × Tick) :=
  ((List.range (tasks k c)).flatMap fun i =>
    (body w lane elect (chunks k c i)).map (Prod.mk i)) ++
  (drain w).map (Prod.mk (tasks k c))

variable {k : KLaunch} {c w lane : Nat} {elect : Bool}
    {i j line n : Nat} {s t : Tick}

theorem script_map (k : KLaunch) (c w lane : Nat) (elect : Bool) :
    trace k c w lane elect = (script k c w lane elect).map fun p =>
      p.2.op p.1 (prior k c p.1) := by
  simp [script, trace, List.map_flatMap, Function.comp_def]

theorem on_script :
    (i,t) ∈ script k c w lane elect ↔ listed k c w lane elect i t := by
  simp [script,listed]; tauto

theorem script_order (k : KLaunch) (c w : Nat) (hl : lane < 32) (elect : Bool) :
    (script k c w lane elect).Pairwise fun x y => Earlier x.1 x.2 y.1 y.2 := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_flatMap.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · intro a _
    apply List.pairwise_map.mpr
    exact ((body_span (w := w) hl elect (chunkPairs k c a)).ordered :
      List.Pairwise _ _).imp fun h => .inr ⟨rfl,h⟩
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb lt x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact .inl (by simpa using lt)
  · apply List.pairwise_map.mpr
    exact (show List.Pairwise _ _ from drain_ordered w).imp fun h => .inr ⟨rfl,h⟩
  · intro x hx y hy
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact .inl (List.mem_range.mp ha)

theorem script_lt {a b : Nat} (hl : lane < 32)
    (ha : (script k c w lane elect)[a]? = some (i,s))
    (hb : (script k c w lane elect)[b]? = some (j,t)) :
    a < b ↔ Earlier i s j t := by
  obtain ⟨la,ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lb,eb⟩ := List.getElem?_eq_some_iff.mp hb
  have ord := List.pairwise_iff_getElem.mp (script_order k c w hl elect)
  constructor
  · intro lt
    have h := ord a b la lb lt
    rw [ea,eb] at h
    exact h
  · intro lt
    rcases lt_trichotomy a b with ab | rfl | ba
    · exact ab
    · have := ea.symm.trans eb
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
      exact (Earlier.irrefl _ _ lt).elim
    · have h := ord b a lb la ba
      rw [ea,eb] at h
      exact (Earlier.irrefl _ _ (lt.trans h)).elim

variable {α : Type} {mark : α → Option MbOp} {xs : List α} {x : α} {op : MbOp}

/-- The list `xs` can include silent instructions, with a mark of none. -/
structure AtTick (k : KLaunch) (c w lane : Nat) (elect : Bool) (mark : α → Option MbOp)
    (xs : List α) (line i : Nat) (t : Tick) : Prop where
  item : ∃ x, xs[line]? = some x ∧ mark x = some (t.op i (prior k c i))
  spot : (script k c w lane elect)[((xs.take line).filterMap mark).length]? = some (i,t)

theorem AtTick.listed (h : AtTick k c w lane elect mark xs line i t) :
    listed k c w lane elect i t := on_script.mp (List.mem_of_getElem? h.spot)

private theorem marked_at (h : xs[line]? = some x) (hx : mark x = some op) :
    (xs.filterMap mark)[((xs.take line).filterMap mark).length]? = some op := by
  induction xs generalizing line with
  | nil => simp at h
  | cons a xs ih =>
    cases line with
    | zero => cases h; simp [hx]
    | succ n =>
      have := ih (line := n) h
      cases hm : mark a <;> simp [hm,this]

theorem from_mark (h : (xs.filterMap mark)[n]? = some op) :
    ∃ j < xs.length, ∃ x, xs[j]? = some x ∧ mark x = some op ∧
      ((xs.take j).filterMap mark).length = n := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a xs ih =>
    cases he : mark a with
    | none =>
      simp [he] at h
      obtain ⟨j,hj,x,e,m,l⟩ := ih h
      exact ⟨j+1,by simp [hj],x,e,m,by simp [he,l]⟩
    | some o =>
      cases n with
      | zero =>
        simp [he] at h
        exact ⟨0,by simp,a,rfl,by rw [he,h],rfl⟩
      | succ n =>
        simp [he] at h
        obtain ⟨j,hj,x,e,m,l⟩ := ih h
        exact ⟨j+1,by simp [hj],x,e,m,by simp [he,l]⟩

private theorem prefixAt {xs ys : List α} (h : xs <+: ys) (lt : n < xs.length) :
    ys[n]? = xs[n]? := by
  obtain ⟨zs,rfl⟩ := h
  exact List.getElem?_append_left lt

theorem locateTick (h : xs.filterMap mark <+: trace k c w lane elect)
    (here : xs[line]? = some x) (hx : mark x = some op) :
    ∃ i t, AtTick k c w lane elect mark xs line i t ∧ t.op i (prior k c i) = op := by
  have he := marked_at here hx
  have got := prefixAt h (List.getElem?_eq_some_iff.mp he).choose
  rw [script_map,List.getElem?_map,he] at got
  obtain ⟨⟨i,t⟩,spot,eq⟩ := Option.map_eq_some_iff.mp got
  exact ⟨i,t,⟨⟨x,here,hx.trans (congrArg some eq.symm)⟩,spot⟩,eq⟩

theorem AtTick.prior (h : AtTick k c w lane elect mark xs line j t) (hl : lane < 32)
    (prefixOk : xs.filterMap mark <+: trace k c w lane elect)
    (mem : Protocol.listed k c w lane elect i s) (lt : Earlier i s j t) :
    ∃ n < line, AtTick k c w lane elect mark xs n i s := by
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp (on_script.mpr mem)
  have less := (script_lt hl hn h.spot).mpr lt
  have code : (trace k c w lane elect)[n]? = some (s.op i (GatedDelta.prior k c i)) := by
    rw [script_map,List.getElem?_map,hn]; rfl
  have front : (xs.take line).filterMap mark <+: trace k c w lane elect :=
    ((List.take_prefix line xs).filterMap mark).trans prefixOk
  rw [prefixAt front less] at code
  obtain ⟨l,hl,x,e,m,lng⟩ := from_mark code
  rw [List.length_take] at hl
  have lt' := (lt_min_iff.mp hl).1
  refine ⟨l,lt',⟨x,by simpa [List.getElem?_take,lt'] using e,m⟩,?_⟩
  rw [List.take_take, Nat.min_eq_left lt'.le] at lng
  rwa [lng]

end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.AtTick.prior
