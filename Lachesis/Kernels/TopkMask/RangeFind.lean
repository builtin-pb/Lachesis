import Kernels.TopkMask.RangePiece

/-! # Recover the row, loop iteration and word of any output event

All indices are computed from the turn's actual position in the
thread. The result applies before the entire thread has finished.
In particular the event of the load of k and the corresponding
logit load are both necessarily present already. -/

namespace Lachesis.TopkMask.History
open Front Exec VectorPass
variable {S : Launches} {t : S.Thread} {H : History S} {E : H.E}
    {n s o i j pc u : Nat} {x : Ev (Option Nat × Loc)} {z : Record}

namespace Trace
variable (T : H.Trace t)

private theorem work (word : H.Word E t 3 o)
    (he : H.X.ev E = .own t (t,n) s x) (hit : T.seq.full[u]? = some (pc,z))
    (own : (z.own[s]?).bind (·[j]?) = some x) :
    ∃ i < T.seq.count, ∃ b, u = T.seq.kPos i + 1 + b ∧
      (T.seq.atRow i).actions[b]? = some (pc,z) := by
  have hg := H.heap_global (memory t.1.val 3) o
  rcases T.seq.position hit with first|⟨_,_,_,arg|eq⟩|h|⟨_,_,h⟩
  · exact (Allowed.not_entry (.inr word.writes) word.first hg he first own).elim
  · exact (Allowed.not_argument word.first hg he arg own).elim
  · obtain ⟨_,rfl⟩ := Prod.mk.inj eq
    have hx := Lane.mem_flat own
    simp [kRecord] at hx
    subst x
    have := word.writes
    simp [Writes,acc?,he,Op.writes] at this
  · exact h
  · exact (word.output_disjoint ((Allowed.of_finish (.inr word.writes) word.first
      (H.heap_global _ _) he T.seq.finish h own).write word.writes)).elim

private theorem inside {pre out post acts : Actions}
    (word : H.Word E t 3 o) (he : H.X.ev E = .own t (t,n) s x)
    (hit : acts[i]? = some (pc,z)) (own : (z.own[s]?).bind (·[j]?) = some x)
    (eq : acts = pre ++ out ++ post) (left : Turn.Outside t pre) (right : Turn.Outside t post) :
    ∃ b, i = pre.length + b ∧ out[b]? = some (pc,z) := by
  rw [eq,List.append_assoc] at hit
  by_cases hi : i < pre.length
  · rw [List.getElem?_append_left hi] at hit
    exact (left word he (List.mem_of_getElem? hit) own).elim
  rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hit
  by_cases hb : i - pre.length < out.length
  · exact ⟨i - pre.length,by omega,(List.getElem?_append_left hb).symm.trans hit⟩
  rw [List.getElem?_append_right (Nat.le_of_not_lt hb)] at hit
  exact (right word he (List.mem_of_getElem? hit) own).elim

noncomputable def outputPos (i b : Nat) :=
  T.seq.kPos i + 1 + (T.seq.atRow i).outputStart t + (2*b+1)

/-- The name of the event includes its index inside the four-word
instruction. Use that index even if other subevents are equal. -/
theorem output (word : H.Word E t 3 o) (he : H.X.ev E = .own t (t,n) s x)
    (ha : ownAt H.runs t n s j = some x) :
    ∃ i < T.seq.count, ∃ b < count t, j < 4 ∧ s = 0 ∧
      n = T.path.pos (T.outputPos i b) ∧
      o = offset S.launches[t.1].ℓ (assigned t i) (col t b j) ∧
      ∀ p, (k S.launches[t.1].ℓ (assigned t i) < vocab S.launches[t.1].ℓ →
        p < 2 ^ 32 ∧ (T.seq.atRow i).Pivot t (assigned t i) p) →
      let l := S.launches[t.1].ℓ
      let v := logit l (assigned t i) (col t b j)
      H.X.wv E = .num (if k l (assigned t i) = vocab l then v else mask v p) := by
  obtain ⟨u,hu,pc,z,_,hit,rfl,_⟩ := T.cover he
  rw [ownAt,T.get hu hit,Option.bind_some] at ha
  obtain ⟨i,hi,w,whereIn,within⟩ := T.work word he hit ha
  obtain ⟨pre,out,post,f,ld,st,a,eq,start,left,right,shape,bounded,compute⟩ :=
    Turn.segment (T.seq.valid_at hi) (T.seq.turn hi)
  obtain ⟨b,bpos,hb⟩ := inside word he within ha eq left right
  obtain ⟨before,after,dec,length⟩ := T.seq.work_split hi
  have full : T.seq.full = (before ++ pre) ++ out ++ (post ++ after) := by
    rw [dec,eq]; simp only [List.append_assoc]
  have pos : (before ++ pre).length + b = u := by rw [List.length_append,length]; omega
  have earlier : H.Earlier t (T.path.pos u) out b := by
    rw [← pos]
    exact T.earlier full (by omega) hb
  obtain ⟨v,hv,hj,hb',_,hw,value⟩ :=
    shape.correct hb ha he word.writes H.layout (T.seq.valid_at hi) earlier bounded
  have stage := (shape.classify hb ha).choose_spec.2.1
  refine ⟨i,hi,v,hv,hj,stage,congrArg T.path.pos ?_,word.output_eq hw,?_⟩
  · unfold outputPos
    omega
  · intro p pivot
    dsimp only
    have limit := T.earlier_limit he hu hi (by omega)
    have ord : (T.seq.atRow i).ordinary t = true ↔
        k S.launches[t.1].ℓ (assigned t i) < vocab S.launches[t.1].ℓ := by
      rw [(T.value hi limit).2, Sites.ordinary, decide_eq_true_eq]
      rfl
    obtain ⟨_,hc⟩ := H.call t.1
    have bound := (hc.limits _ (T.seq.valid_at hi)).2
    rw [value,compute p (fun h => pivot (ord.mp h))]
    by_cases ho : (T.seq.atRow i).ordinary t = true
    · rw [ite_eq_left ho, ite_eq_right (ord.mp ho).ne]
    · rw [ite_eq_right ho, ite_eq_left (le_antisymm bound (le_of_not_gt (mt ord.mpr ho)))]

/-- When the whole sequence runs, it covers every word of the turn. -/
theorem covers (exec : S.prog.Executes H.runs H.X) (all : T.path.count = T.seq.full.length)
    (hi : i < T.seq.count) (hj : j < count t) (hu : u < 4) :
    ∃ e, H.Word e t 3 (offset S.launches[t.1].ℓ (assigned t i) (col t j u)) := by
  obtain ⟨pre,out,post,f,ld,st,a,eq,_,_,_,shape,_,_⟩ := Turn.segment (T.seq.valid_at hi) (T.seq.turn hi)
  refine shape.exists_write exec hj hu ?_
  intro z h
  have hb := (List.getElem?_eq_some_iff.mp h).1
  have get : (T.seq.atRow i).actions[pre.length + (2*j+1)]? = some (st j,z) := by
    rw [eq,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_append_left hb,h]
  have hit := (T.seq.work_get hi (List.getElem?_eq_some_iff.mp get).1).trans get
  exact ⟨_,T.get (by rw [all]; exact (List.getElem?_eq_some_iff.mp hit).1) hit⟩

end Trace
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Trace.output
#print axioms Lachesis.TopkMask.History.Trace.covers
