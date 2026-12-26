import Kernels.TopkMask.RangeFind

/-! # Coverage, uniqueness and the row postcondition

A launch, row and column determine the issuing thread, turn,
vector visit and component. The action index in the turn then
determines the actual event. This proves uniqueness for a partial
graph, before any value of the pivot needs to be known. -/

namespace Lachesis.TopkMask.History
open Front Exec VectorPass
variable {S : Launches} {t u : S.Thread} {H : History S} {E F : H.E}
    {o r p : Nat} {κ : Fin S.launches.length}

private theorem same_visit (H : History S) {i i' n n' j j' : Nat}
    (hk : t.1 = u.1) (hn : n < count t) (hn' : n' < count u)
    (hj : j < 4) (hj' : j' < 4)
    (ho : offset S.launches[t.1].ℓ (assigned t i) (col t n j) =
      offset S.launches[u.1].ℓ (assigned u i') (col u n' j')) :
    t = u ∧ i = i' ∧ n = n' ∧ j = j' := by
  have hx := col_bound H hn hj
  have hy := col_bound H hn' hj'
  obtain ⟨a,b⟩ := t
  obtain ⟨a',b'⟩ := u
  change a = a' at hk
  cases hk
  obtain ⟨hr,he⟩ := offset_inj hx hy ho
  exact H.owner_unique ⟨a,b⟩ (u := ⟨a,b'⟩) rfl hr hn hn' hj hj' he

private theorem Word.name (word : H.Word E t 3 o) (T : H.Trace t)
    {name : H.E → Name S.Thread (Option Nat × Loc)}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    ∃ i < T.seq.count, ∃ b < count t, ∃ j < 4,
      name E = .own t (T.path.pos (T.outputPos i b)) 0 j ∧
      o = offset S.launches[t.1].ℓ (assigned t i) (col t b j) ∧
      ∀ p, (k S.launches[t.1].ℓ (assigned t i) < vocab S.launches[t.1].ℓ →
        p < 2 ^ 32 ∧ (T.seq.atRow i).Pivot t (assigned t i) p) →
      let l := S.launches[t.1].ℓ
      let v := logit l (assigned t i) (col t b j)
      H.X.wv E = .num (if k l (assigned t i) = vocab l then v else mask v p) := by
  have ht := word.thread
  rcases Prog.name_cases hn H.noUnits E with ⟨_,_,h⟩|⟨w,n,s,j,x,eq,ha,he⟩
  · simp [thOf,h] at ht
  have tw : w = t := by simpa [thOf,he] using ht
  subst w
  obtain ⟨i,hi,b,hb,hj,rfl,rfl,ho,v⟩ := T.output word he ha
  exact ⟨i,hi,b,hb,j,hj,eq,ho,v⟩

theorem Word.unique (h : H.Word E t 3 o) (h' : H.Word F u 3 o) (hk : t.1 = u.1) :
    t = u ∧ E = F := by
  let T := fun t => Classical.choice (H.trace t)
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨i,_,n,hb,j,hj,eq,ho,_⟩ := h.name (T t) hn
  obtain ⟨i',_,n',hb',j',hj',eq',ho',_⟩ := h'.name (T u) hn
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same_visit H hk hb hb' hj hj' (ho.symm.trans ho')
  exact ⟨rfl,inj (eq.trans eq'.symm)⟩

theorem Word.value (word : H.Word E t 3 (offset S.launches[t.1].ℓ r o))
    (T : H.Trace t) (ho : o < vocab S.launches[t.1].ℓ)
    (rank : k S.launches[t.1].ℓ r = vocab S.launches[t.1].ℓ ∨
      Kth (vocab S.launches[t.1].ℓ) (logit S.launches[t.1].ℓ r) (k S.launches[t.1].ℓ r) p)
    (pivot : ∀ i < T.seq.count, assigned t i = r →
      k S.launches[t.1].ℓ r < vocab S.launches[t.1].ℓ → (T.seq.atRow i).Pivot t r p) :
    let l := S.launches[t.1].ℓ
    let v := logit l r o
    H.X.wv E = .num (if k l r = vocab l then v else mask v p) := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨i,hi,b,hb,j,hj,_,eq,get⟩ := word.name T hn
  obtain ⟨rfl,rfl⟩ := offset_inj ho (col_bound H hb hj) eq
  apply get
  intro less
  obtain ⟨x,_,ep⟩ := (rank.resolve_left less.ne).1
  exact ⟨ep ▸ logit_lt _ _ x,pivot i hi rfl less⟩

theorem trace_row (H : History S) (exec : S.prog.Executes H.runs H.X)
    (T : ∀ t, H.Trace t) (all : ∀ t, (T t).path.count = (T t).seq.full.length)
    (hr : r < rows S.launches[κ].ℓ)
    (pivot : ∀ t : S.Thread, t.1 = κ → ∀ i < (T t).seq.count, assigned t i = r →
      k S.launches[κ].ℓ r < vocab S.launches[κ].ℓ → ((T t).seq.atRow i).Pivot t r p)
    (rank : k S.launches[κ].ℓ r = vocab S.launches[κ].ℓ ∨
      Kth (vocab S.launches[κ].ℓ) (logit S.launches[κ].ℓ r) (k S.launches[κ].ℓ r) p) :
    Row H.X κ.val S.launches[κ].ℓ r := by
  refine H.layout.row rank ?_ ?_
  · intro x hx
    obtain ⟨t,ht,i,_,hi,b,hb,j,hj,he⟩ := H.owner κ hr hx
    subst κ
    change assigned t i = r at hi
    have valid : i < (T t).seq.count := ((T t).seq.valid_iff i).mpr (hi.symm ▸ hr)
    have h := (T t).covers exec (all t) valid hb hj
    refine ⟨t,rfl,?_⟩
    rwa [← hi,← he]
  · intro x hx t e ht hw
    subst κ
    exact hw.value (T t) hx rank (pivot t rfl)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Word.unique
#print axioms Lachesis.TopkMask.History.trace_row
