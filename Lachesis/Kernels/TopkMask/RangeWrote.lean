import Kernels.TopkMask.RangeKeys
import Kernels.TopkMask.RangeLinks
import Kernels.TopkMask.Schedule

/-! # Identifying a dynamic key store

The event records its thread, turn, vector and component. The
value stored follows from the earlier input read in that vector.
This reasoning also covers a store in a partial graph. -/

namespace Lachesis.TopkMask.Stage
open Front Exec VectorPass
variable {S : Launches} {t u : S.Thread} {H : History S} {E F : H.E}
    {i j e b k pc l : Nat} {z : Record} {x : Ev (Option Nat × Loc)}
    {rest : Actions} {o : Replies}

structure Wrote (T : ∀ t, H.Trace t) (i : Nat) (E : H.E) (t : S.Thread) (j e : Nat) : Prop where
  live : i < (T t).seq.count
  visit : j < count t
  lane : e < 4
  staged : ∃ (o : Replies) (rest : Actions), ((T t).seq.atRow i).actions =
    script t (assigned t i) Script.finish ((T t).seq.atRow i).meets o ++ rest
  event : H.X.ev E = .own t (t,(T t).path.pos ((T t).seq.kPos i + 1 + writeAt t j e)) 0
    (.acc ⟨word t j e, .write .weak (key (logit S.launches[t.1].ℓ (assigned t i) (col t j e)))⟩)
  name : ∀ f : H.E → Name S.Thread (Option Nat × Loc),
    (∀ a, S.prog.evAt H.runs (f a) = some ((H.X.ev a).mapE f)) →
    f E = .own t ((T t).path.pos ((T t).seq.kPos i + 1 + writeAt t j e)) 0 (slot t j e)

variable (T : ∀ t, H.Trace t)

theorem wrote_of (hi : i < (T t).seq.count)
    (shape : ((T t).seq.atRow i).actions = script t (assigned t i) Script.finish
      ((T t).seq.atRow i).meets o ++ rest)
    (hit : (script t (assigned t i) Script.finish ((T t).seq.atRow i).meets o)[b]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some x)
    (seen : (T t).seq.kPos i + 1 + b < (T t).path.count)
    (he : H.X.ev E = .own t (t,(T t).path.pos ((T t).seq.kPos i + 1 + b)) k x)
    (hw : H.X.Writes E) : ∃ j e, Wrote T i E t j e := by
  obtain ⟨pre,post,dec,len⟩ := (T t).seq.work_split hi
  let stage := script t (assigned t i) Script.finish ((T t).seq.atRow i).meets o
  have full : (T t).seq.full = pre ++ stage ++ (rest ++ post) := by
    rw [dec,shape]; simp only [List.append_assoc,stage]
  have earlier : H.Earlier t ((T t).path.pos ((T t).seq.kPos i + 1 + b)) stage b := by
    rw [←len]
    exact (T t).earlier full (by omega) hit
  have work : ((T t).seq.atRow i).actions[b]? = some (pc,z) := by
    rw [shape,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]
  have all := ((T t).seq.work_get hi (List.getElem?_eq_some_iff.mp work).1).trans work
  have run := (T t).get seen all
  obtain ⟨_,_,rfl,_⟩ := classify hit own
  obtain ⟨j,hj,e,he',_,rfl,_,rfl⟩ := correct hit own he hw H.layout ((T t).seq.valid_at hi) earlier
  refine ⟨j,e,hi,hj,he',⟨o,rest,shape⟩,he,?_⟩
  intro f hf
  obtain ⟨n,a,eq,name,act⟩ := Prog.own_name hf he
  obtain rfl := (Prod.mk.inj eq).2
  rw [ownAt,run,Option.bind_some] at act
  obtain ⟨j',_,_,h|⟨e',he'',slot',_,_,same⟩⟩ := classify hit act
  · obtain ⟨_,_,_,bad⟩ := h
    cases bad
  · obtain ⟨_,hj',heq⟩ := word_eq H he' he'' (Access.mk.inj (Ev.acc.inj same)).1
    subst j' e' a
    exact name

private theorem lift_store {P : H.E → Prop} (hi : i < (T t).seq.count)
    (shape : ((T t).seq.atRow i).actions = script t (assigned t i) Script.finish
      ((T t).seq.atRow i).meets o ++ rest)
    (hj : j < count t) (he : e < 4)
    (seen : (T t).seq.kPos i + 1 + writeAt t j e < (T t).path.count)
    (earlier : ∀ x, ownAt H.runs t ((T t).path.pos ((T t).seq.kPos i + 1 + writeAt t j e))
      0 (slot t j e) = some x → ∃ E, H.X.ev E = .own t
        (t,(T t).path.pos ((T t).seq.kPos i + 1 + writeAt t j e)) 0 x ∧ P E) :
    ∃ E, Wrote T i E t j e ∧ P E := by
  obtain ⟨z,hit,own⟩ := write t (assigned t i) ((T t).seq.atRow i).meets o hj he
  have get : ((T t).seq.atRow i).actions[writeAt t j e]? =
      some (tag 220 (235+4*e) (252+4*e) (count t) j,z) := by
    rw [shape,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]
  have all := ((T t).seq.work_get hi (List.getElem?_eq_some_iff.mp get).1).trans get
  obtain ⟨E,hE,hp⟩ := earlier _ ((T t).ownAt_of seen all own)
  obtain ⟨b,a,w⟩ := wrote_of T hi shape hit own seen hE (by rw [Writes,acc?,hE]; rfl)
  obtain ⟨_,_,_,hx⟩ := Event.own.inj (hE.symm.trans w.event)
  obtain ⟨_,rfl,rfl⟩ := word_eq H he w.lane (Access.mk.inj (Ev.acc.inj hx)).1
  exact ⟨E,w,hp⟩

theorem prior_wrote {a : Nat} (hi : i < (T t).seq.count)
    (shape : ((T t).seq.atRow i).actions = script t (assigned t i) Script.finish
      ((T t).seq.atRow i).meets o ++ rest)
    (hj : j < count t) (he : e < 4)
    (hpos : (T t).seq.kPos i + 1 + writeAt t j e < a)
    (hseen : a < (T t).path.count)
    (hevent : H.X.ev F = .own t (t,(T t).path.pos a) k x) :
    ∃ E, Wrote T i E t j e ∧ H.X.po E F := by
  refine lift_store T hi shape hj he (hpos.trans hseen) ?_
  intro y hy
  have lt := (T t).path.inc hpos
  obtain ⟨E,hE⟩ := H.earlier hevent (.inl lt) hy
  exact ⟨E,hE,H.po hE hevent (.inl lt)⟩

end Lachesis.TopkMask.Stage
#print axioms Lachesis.TopkMask.Stage.wrote_of
#print axioms Lachesis.TopkMask.Stage.prior_wrote
