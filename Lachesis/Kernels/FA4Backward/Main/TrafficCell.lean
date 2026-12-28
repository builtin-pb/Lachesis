import Kernels.FA4Backward.Main.TrafficData

/-! # The only visitors to a tensor-memory cell -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

open AllReduce (readVec writeVec)

def noCell (l : Place) := match l.2 with | .cell .. => False | _ => True

theorem shared : ∀ l ∈ sharedBytes c p n, noCell l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp hl
  simp [sm_eq,noCell]

theorem clear (h : Fits aux r) : Fits noCell r := by
  apply h.lift
  intro l al
  unfold noCell
  split
  · simp [aux,‹l.2 = _›] at al
  trivial

theorem copy {ls ld lm lf : List Place} {v w : Val}
    (src : ∀ l ∈ ls, noCell l) (dst : ∀ l ∈ ld, noCell l)
    (mb : ∀ l ∈ lm, noCell l) (fill : ∀ l ∈ lf, noCell l) :
    Fits noCell (tileRec ls ld lm lf k v w) := by
  refine ⟨by simp [tileRec,Ev.fp],?_⟩
  intro st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hb with hb|hb
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact src
    · exact dst
    · exact mb
  split at hb
  · simp at hb
  obtain rfl := List.mem_singleton.mp hb
  exact fill

theorem localBytes {addr : Nat} :
    ∀ l ∈ D.localBytes t addr n, noCell l := by
  intro l hl
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
  cases hb : bytesAt D.A.ℓ addr n with
  | none => simp [hb] at hz
  | some ls =>
    rw [hb,Option.getD_some] at hz
    obtain ⟨i,j,rfl⟩ := bytesAt.heap hb hz
    trivial

theorem sources {tl : Tile} (v : tl.Valid D.c) :
    ∀ l ∈ Tile.sources D tl, noCell l := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hj,live⟩ := List.mem_filter.mp hj
  obtain ⟨i,A,_,_,_,eq⟩ := allocLoc_byte (v.location (D:=D) hj live)
  rw [Tile.host,eq]
  trivial


theorem reduction {a : Nat} : Fits noCell (Reduce.bulk D t p a k u) := by
  refine ⟨by simp [Reduce.bulk,Bulk.record,Ev.fp],?_⟩
  intro st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp hb with rfl|hb
  · exact shared
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  change ∀ l ∈ Bulk.word (D.localBytes t a (4*k)) j, noCell l
  exact fun l hl => localBytes _ (List.mem_of_mem_drop (List.mem_of_mem_take hl))

def Tensor (t : S.Thread) (a : Act) : Prop :=
  a = .alloc t ∨ a = .dealloc t ∨ (∃ z : Product t, a = .mma z) ∨
    (∃ pc col, a = .tcLoad t pc col) ∨ ∃ pc col, a = .tcStore t pc col

theorem Data.cell (b : Data D t a) (hs : shape t a m r) : Fits noCell r ∨ Tensor t a := by
  cases b with
  | mma => exact .inr (.inr (.inr (.inl ⟨_,rfl⟩)))
  | tcLoad => exact .inr (.inr (.inr (.inr (.inl ⟨_,_,rfl⟩))))
  | tcStore => exact .inr (.inr (.inr (.inr (.inr ⟨_,_,rfl⟩))))
  | tile v =>
    obtain ⟨⟨u,rfl⟩,_⟩ := hs
    left
    unfold Tile.record
    refine copy (sources v) ?_ shared ?_
    · exact fun l hl => shared l (Tile.footprint.mp (.inl hl))
    exact fun l hl => shared l (Tile.footprint.mp (.inr hl))
  | bulk =>
    obtain ⟨⟨u,rfl⟩,_⟩ := hs
    left
    unfold Load.record
    exact copy localBytes shared shared (by simp)
  | peer =>
    obtain ⟨⟨u,rfl⟩,_⟩ := hs
    left
    unfold Compute.copyRecord
    exact copy shared shared shared (by simp)
  | store4 =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    refine .inl ⟨?_,by simp [Reduce.spill,writeVec]⟩
    intro st ht
    obtain rfl := List.mem_singleton.mp ht
    intro b he
    obtain ⟨⟨fp,v⟩,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.of_mem_zip hv).1
    exact shared
  | stats =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    refine .inl ⟨?_,by simp [readVec]⟩
    intro st ht
    obtain rfl := List.mem_singleton.mp ht
    intro b hb
    obtain ⟨⟨fp,j⟩,hj,rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj))
    exact shared

theorem index (h : Active D t) (entry : (actions D t)[i]? = some a) (hs : shape t a m r) :
    Fits noCell r ∨ Tensor t a := by
  obtain ⟨_,cover⟩ := Reduction.index h
  rcases cover _ _ entry with other|⟨_,_,_,sent⟩
  · cases other with
    | basic b =>
      rcases basic h b hs with aux|data
      · exact .inl (clear aux)
      exact data.cell hs
    | gate => exact .inl (clear (bar hs))
    | load => exact .inl (clear (handle hs))
    | stop => exact .inl (clear (release hs))
    | take => exact .inr (.inl rfl)
    | give => exact .inr (.inr (.inl rfl))
  cases sent with
  | query | key =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl reduction

theorem cell {row col : Nat}
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ni : ¬H.X.IsInit e) (hit : H.X.In e (some 1,.cell c row col)) :
    ∃ t, Active D t ∧ ∃ i a m rec, (actions D t)[i]? = some a ∧
      (H.runs t)[pos t i]? = some rec ∧ shape t a m rec ∧ AtIssue H t (pos t i) e ∧ Tensor t a := by
  have sp : H.X.space (some 1,.cell c row col) = .tmem := by
    rw [H.graph.space]
    simp [Launches.prog,D.ls,Vars.spaceOf]
  have which := (Option.some.inj (History.private_tag ni hit (by rw [sp]; decide))).symm
  obtain ⟨t,h,i,a,m,rec,entry,hr,hs,atI⟩ := observe emb ni hit (by simp [aux]) which
  exact ⟨t,h,i,a,m,rec,entry,hr,hs,atI,(index h entry hs).resolve_left
    (fun off => visit hit atI hr off)⟩

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.cell
