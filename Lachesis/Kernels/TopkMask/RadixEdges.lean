import Kernels.TopkMask.RadixTurn

/-! # The two ends of the shared pivot's lifetime

For the first pass the pair comes from the leader immediately after
staging keys. After the fourth pass every lane reads its pivot before
the word at scan index zero is reused. -/

namespace Lachesis.TopkMask.Radix.Row
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
  {i j pc : Nat} {z : Record} {e : H.E} {x : Ev (Option Nat × Loc)}

noncomputable def setupIndex (r : Row T i) (j : Nat) :=
  T.seq.kPos i + 1 + (r.stage.length + j)

noncomputable def maskIndex (r : Row T i) (j : Nat) :=
  T.seq.kPos i + 1 + (r.stage.length + r.first.length + blockStart r.passes 4 + j)

structure SetupAt (r : Row T i) (pc : Nat) (e : H.E) (x : Ev (Option Nat × Loc)) where
  j : Nat
  k : Nat
  l : Nat
  z : Record
  hit : r.first[j]? = some (pc,z)
  own : (z.own[k]?).bind (·[l]?) = some x
  seen : r.setupIndex j < T.path.count
  event : H.X.ev e = .own t (t,T.path.pos (r.setupIndex j)) k x

structure MaskAt (r : Row T i) (pc : Nat) (e : H.E) (x : Ev (Option Nat × Loc)) where
  j : Nat
  k : Nat
  l : Nat
  z : Record
  hit : r.last[j]? = some (pc,z)
  own : (z.own[k]?).bind (·[l]?) = some x
  seen : r.maskIndex j < T.path.count
  event : H.X.ev e = .own t (t,T.path.pos (r.maskIndex j)) k x

variable (r : Row T i)

theorem setup_get (hit : r.first[j]? = some (pc,z)) :
    T.seq.full[r.setupIndex j]? = some (pc,z) := by
  have h : (T.seq.atRow i).actions[r.stage.length + j]? = some (pc,z) := by
    rw [r.eq,List.append_assoc,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]
  exact (T.seq.work_get r.live (List.getElem?_eq_some_iff.mp h).1).trans h

theorem mask_get (hit : r.last[j]? = some (pc,z)) :
    T.seq.full[r.maskIndex j]? = some (pc,z) := by
  let pre := r.stage ++ r.first ++ (List.range 4).flatMap r.passes
  have len : pre.length = r.stage.length + r.first.length + blockStart r.passes 4 := by
    simp only [pre,List.length_append,blockStart]
  have h : (T.seq.atRow i).actions[pre.length+j]? = some (pc,z) := by
    rw [r.eq,List.getElem?_append_right (Nat.le_add_right pre.length _),
      Nat.add_sub_cancel_left,hit]
  rw [len] at h
  exact (T.seq.work_get r.live (List.getElem?_eq_some_iff.mp h).1).trans h

theorem initial_get (leader : t.2.2.val = 0) :
    r.first[1]? = some (348,Action.writes .weak (Election.pair t 2048)
      [0,(T.seq.atRow i).value]) := by
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := r.setup
  rw [eq, Setup.initial,ite_eq_left leader]
  rfl

variable {r}

theorem SetupAt.initial (h : r.SetupAt 348 e x) : h.j = 1 ∧ t.2.2.val = 0 := by
  obtain ⟨a,b,u,v,w,g,f,eq⟩ := r.setup
  let tail := Bar.item t Site.seed ((T.seq.atRow i).meets+1) b ++
    Signal.actions t 352 358 (3*((T.seq.atRow i).phase+1)) u v w ++
    Bar.item t Site.startWait ((T.seq.atRow i).meets+2) g ++
    Bar.item t Site.aux ((T.seq.atRow i).meets+3) f ++ Setup.aux t
  have no : (348,h.z) ∉ tail := by
    unfold tail Signal.actions Setup.aux
    split_ifs <;> simp [Bar.item,Site.seed,Site.startWait,Site.aux]
  have dec : r.first = Bar.item t Site.keys (T.seq.atRow i).meets a ++ Setup.initial t
      (T.seq.atRow i).value ++ tail := by
    rw [eq]; simp only [tail,List.append_assoc]
  have hit := h.hit
  rw [dec] at hit
  by_cases first : h.j < (Bar.item t Site.keys (T.seq.atRow i).meets a ++
      Setup.initial t (T.seq.atRow i).value).length
  · rw [List.getElem?_append_left first] at hit
    have later : h.j ≠ 0 := by intro hz; rw [hz] at hit; cases hit
    unfold Setup.initial at first
    split at first <;> simp only [Bar.item,List.length_append,List.length_singleton,List.length_nil] at first
    · exact ⟨by omega,by assumption⟩
    · omega
  rw [List.getElem?_append_right (Nat.le_of_not_lt first)] at hit
  exact (no (List.mem_of_getElem? hit)).elim

theorem MaskAt.pivot (h : r.MaskAt 585 e x) : h.j = 0 := by
  obtain ⟨y,p,u,q,steps,extra,w,o,len,rep,ex,eq⟩ := r.mask
  have hit := h.hit
  rw [eq] at hit
  cases hj : h.j with
  | zero => rfl
  | succ n =>
    rw [hj] at hit
    simp only [Lane.opening,List.cons_append,List.getElem?_cons_succ] at hit
    have mem := List.mem_of_getElem? hit
    simp only [List.mem_append] at mem
    rcases mem with (((((zero|bar)|loads)|shuf)|add)|bar)|out
    · split at zero <;> simp at zero
    · simp [Bar.item,Site.pivot] at bar
    · obtain ⟨_,_,he⟩ := List.mem_map.mp loads
      have := (Prod.mk.inj he).1
      unfold Lane.countTag at this
      split_ifs at this <;> omega
    · obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp shuf
      obtain ⟨_,_,_,_,he,_⟩ := rep j (len ▸ (List.getElem?_eq_some_iff.mp get).1)
      have := (Prod.mk.inj (Option.some.inj (get.symm.trans he))).1
      unfold Site.shuffle at this
      omega
    · rcases ex with rfl|⟨_,_,_,_,_,rfl⟩ <;> simp at add
    · simp [Bar.item,Site.totals] at bar
    · obtain ⟨_,get⟩ := List.mem_iff_getElem?.mp out
      obtain ⟨_,_,⟨_,bad,_⟩|⟨_,bad,_⟩⟩ := (Lane.outputs t _ _ _ o).record get
      all_goals unfold VectorPass.tag at bad; split_ifs at bad <;> omega

end Lachesis.TopkMask.Radix.Row
#print axioms Lachesis.TopkMask.Radix.Row.SetupAt.initial
#print axioms Lachesis.TopkMask.Radix.Row.MaskAt.pivot
