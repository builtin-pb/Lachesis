import Proofs.Snapshot.Shared.Protocol.Trace

namespace Lachesis.Protocol

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {a b r w : E} {l : I.Loc}

theorem coherent_write (h : G.Writes a) : ¬G.IsNc a := by
  rintro ⟨t, rec', k, fp, v, e⟩
  simp [Exec.Writes, Exec.acc?, e, Op.mapR, Op.writes] at h

theorem time_irrefl (adm : G.Admitted) (a : E) : ¬G.Before a a :=
  adm.noThinAir a

end Lachesis.Protocol

/-!
## The history of an isolated object

At one word, admission rules out three possible shortcuts. A reader
cannot see the initial bytes overwritten by publication. Two different
sources would make a communication cycle. An update cannot skip a
coherence predecessor, even when its scope misses that predecessor.
Only the edits of this word need be finite.
-/

namespace Lachesis.Protocol

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {z a b e r q x y : E}
  {edit : E → Prop} {l : I.Loc} {u : Upd}

theorem time_wf (adm : G.Admitted) {s : Set E} (fin : s.Finite) :
    s.WellFoundedOn G.Before := by
  let _ : IsStrictOrder E G.Before :=
    { irrefl := time_irrefl adm, trans := fun _ _ _ h k => h.trans k }
  exact fin.wellFoundedOn

theorem update_facts (act : G.upd? a = some u) (obj : u.obj) :
    G.Reads a ∧ G.Writes a ∧ G.obj a ∧ G.wv a = (u.eval (G.rv a)).getD (G.rv a) := by
  have data : ∃ p s o v, G.acc? a = some ⟨p, .rmw s u o v⟩ := by
    unfold Exec.upd? at act
    split at act
    · cases act
      exact ⟨_, _, _, _, by assumption⟩
    · contradiction
  obtain ⟨p,s,o,v,ha⟩ := data
  unfold Exec.Reads Exec.Writes Exec.obj Exec.wv Exec.rv
  rw [ha]
  cases h : G.ev a
  · simp [Exec.acc?, h] at ha
  all_goals simp [Op.obj, obj, Op.reads, Op.writes]

theorem Success.answer {c : Cond} (ad : G.Admitted) (h : Success G q c) (obj : c.obj) :
    G.Reads q ∧ ¬G.Writes q ∧ G.obj q ∧ c.eval (G.rv q) = some true := by
  obtain ⟨s,v,hw | ⟨hw,ok⟩⟩ := h
  · have ok := ad.waitsSatisfied q _ hw rfl
    simp only [Op.answers, beq_iff_eq] at ok
    unfold Exec.Reads Exec.Writes Exec.obj Exec.rv
    rw [hw]
    cases he : G.ev q
    · simp [Exec.acc?, he] at hw
    all_goals simp [Op.reads, Op.writes, Op.obj, obj, ok]
  · unfold Exec.Reads Exec.Writes Exec.obj Exec.rv
    rw [hw]
    cases he : G.ev q
    · simp [Exec.acc?, he] at hw
    all_goals simp [Op.reads, Op.writes, Op.obj, obj, ok]

namespace Object

variable (O : Object G z edit) (ad : G.Admitted)
  (act : ∀ {e}, edit e → G.Reads e ∧ G.Writes e ∧ G.obj e)

theorem same {a b : E} (ha : G.SameFp a z) (hb : G.SameFp b z) :
    G.SameFp a b := fun l => (ha l).trans (hb l).symm

private theorem not_nc (h : G.obj e) : ¬G.IsNc e := by
  rintro ⟨t,i,k,fp,v,he⟩
  simp [Exec.obj, Exec.acc?, he, Op.mapR, Op.obj] at h

include O in
theorem overlap {a b : E} (ha : G.SameFp a z) (hb : G.SameFp b z) : G.Overlap a b := by
  obtain ⟨p, hp⟩ := O.location
  exact ⟨p, (ha p).mpr hp, (hb p).mpr hp⟩

include O ad in
theorem source_kind (hr : G.obj r) (bytes : G.SameFp r z) (rf : G.rf x l r) :
    x = z ∨ edit x := by
  obtain ⟨hw, read, hx, hl⟩ := ad.wf.rf_wf _ _ _ rf
  have hz := (bytes l).mp hl
  rcases O.cover _ hw ⟨l,hx,hz⟩ with ⟨init, nz⟩ | yes
  · have ne : x ≠ z := fun e => nz (e ▸ init)
    have co := ad.wf.co_init x z init O.writes ⟨l,hx,hz⟩ ne
    have ne' : r ≠ z := fun e => O.fresh (e ▸ read)
    exact (ad.cohCause _ _ (not_nc hr) (coherent_write O.writes)
      (.inr (.inr ⟨x,l,rf,hz,ne',co⟩)) ((O.published r hr bytes).resolve_left nz)).elim
  · exact yes

include O ad act in
theorem first (ha : edit a) : G.co z a := by
  obtain ⟨read, write, obj⟩ := act ha
  have ne : z ≠ a := fun e => O.fresh (e.symm ▸ read)
  have ov := O.overlap (a := z) (fun _ => Iff.rfl) (O.exactBytes _ ha)
  rcases O.published _ obj (O.exactBytes _ ha) with init | cause
  · exact ad.wf.co_init _ _ init write ov ne
  exact (ad.wf.co_total _ _ O.writes write ov ne).resolve_right fun co =>
    ad.cohCause _ _ (coherent_write write) (coherent_write O.writes) (.inr (.inl co)) cause

include O ad act in
/-- The second source cannot be later than the one already seen. The
last case transports a previous observation in the same thread. -/
theorem bound (hr : G.obj r) (bytes : G.SameFp r z) (rf : G.rf x l r)
    (hy : edit y) (ne : r ≠ y)
    (prior : G.Com y r ∨ G.po y r ∨
      ∃ p, G.obj p ∧ G.SameFp p z ∧ G.Com y p ∧ G.po p r) :
    y = x ∨ G.co y x := by
  obtain ⟨write, _, hx, hl⟩ := ad.wf.rf_wf _ _ _ rf
  obtain ⟨_, wy, oy⟩ := act hy
  have by' := O.exactBytes _ hy
  have ly := (same by' bytes l).mpr hl
  by_cases eq : y = x
  · exact .inl eq
  refine .inr ((ad.wf.co_total y x wy write ⟨l,ly,hx⟩ eq).resolve_right ?_)
  intro co
  let S : Set E := {e | G.obj e ∧ G.SameFp e z}
  have sc := ad.scPerLoc S (fun a b => .inr ⟨a.property.1, b.property.1,
    same a.property.2 b.property.2⟩)
  let R : S := ⟨r, hr, bytes⟩
  let Y : S := ⟨y, oy, by'⟩
  have back : G.Com r y := .inr (.inr ⟨x,l,rf,ly,ne,co⟩)
  apply sc R
  have step : Relation.TransGen (fun u v : S => G.po u v ∨ G.Com u v) R Y := .single (.inr back)
  rcases prior with comm | po | ⟨p,hp,bp,c,o⟩
  · exact .tail step (.inr comm)
  · exact .tail step (.inl po)
  · let P : S := ⟨p,hp,bp⟩
    have mid : Relation.TransGen (fun u v : S => G.po u v ∨ G.Com u v) R P := .tail step (.inr c)
    exact .tail mid (.inl o)

include O ad act in
theorem source_le (hr : G.obj r) (bytes : G.SameFp r z) (rf : G.rf x l r)
    {k : I.Loc} (other : G.rf y k r) : y = x ∨ G.co y x := by
  rcases O.source_kind ad hr bytes other with rfl | hy
  · rcases O.source_kind ad hr bytes rf with eq | hx
    · exact .inl eq.symm
    · exact .inr (O.first ad act hx)
  have ne : r ≠ y := by
    intro eq
    subst r
    exact ad.wf.co_irrefl y (ad.rmwAfterSource _ _ _ other (act hy).2.1)
  exact O.bound ad act hr bytes rf hy ne (.inl (.inl ⟨k,other⟩))

include O ad act in
theorem source_unique (hr : G.obj r) (bytes : G.SameFp r z) (rf : G.rf x l r)
    {k : I.Loc} (other : G.rf y k r) : y = x := by
  rcases O.source_le ad act hr bytes rf other with eq | h
  · exact eq
  rcases O.source_le ad act hr bytes other rf with eq | g
  · exact eq.symm
  have ly := (ad.wf.rf_wf _ _ _ other).2.2.1
  exact (ad.wf.co_irrefl _ (ad.wf.co_trans _ _ _ h g ⟨k,ly,ly⟩)).elim

include O ad act in
theorem value (hr : G.obj r) (bytes : G.SameFp r z) (rf : G.rf x l r) (obj : (G.wv x).obj) :
    G.rv r = G.wv x := by
  rcases ad.wf.rv_wf _ (ad.wf.rf_wf _ _ _ rf).2.1 with ⟨_,y,k,h,eq⟩ | ⟨_,slices⟩
  · rwa [O.source_unique ad act hr bytes rf h] at eq
  · exact (Bool.noConfusion (obj.symm.trans (slices _ _ rf).1))

include O ad in
theorem source (hr : G.obj r) (read : G.Reads r) (bytes : G.SameFp r z) :
    ∃ x l, G.rf x l r ∧ (x = z ∨ edit x) := by
  obtain ⟨l,hl⟩ := O.location
  obtain ⟨x,hx⟩ := ad.wf.rf_total r l read ((bytes l).mpr hl)
  exact ⟨x,l,hx,O.source_kind ad hr bytes hx⟩

include O ad act in
theorem earlier (hy : edit y) (ha : edit a) (co : G.co y a) (fin : Set.Finite {x | edit x}) :
    Carries G y a := by
  revert co
  refine (time_wf ad fin).induction (P := fun e => G.co y e → Carries G y e) ha ?_
  intro e he ih before
  obtain ⟨read, _, obj⟩ := act he
  have bytes := O.exactBytes _ he
  obtain ⟨p, k, rf, src⟩ := O.source ad obj read bytes
  have ne : e ≠ y := fun h => ad.wf.co_irrefl _ (h ▸ before)
  have le := O.bound ad act obj bytes rf hy ne (.inl (.inr (.inl before)))
  rcases src with rfl | hp
  · have f := O.first ad act hy
    rcases le with rfl | g
    · exact (ad.wf.co_irrefl _ f).elim
    · exact (ad.wf.co_irrefl _ (ad.wf.co_trans _ _ _ g f
        (O.overlap (O.exactBytes _ hy) (O.exactBytes _ hy)))).elim
  have edge : Carries G p e := .single ⟨⟨k,rf⟩, .inr ⟨(act hp).2.2, obj,
    same (O.exactBytes _ hp) bytes⟩, obj⟩
  rcases le with rfl | g
  · exact edge
  · exact (ih p hp edge.before g).trans edge

include O ad act in
theorem not_before_seed (hy : edit y) : ¬(y = z ∨ G.co y z) := by
  have first := O.first ad act hy
  rintro (rfl | g)
  · exact ad.wf.co_irrefl _ first
  · exact ad.wf.co_irrefl _ (ad.wf.co_trans _ _ _ g first
      (O.overlap (O.exactBytes _ hy) (O.exactBytes _ hy)))

variable (fin : Set.Finite {e | edit e})

include O ad act fin in
theorem ordered (hy : edit y) (hx : edit x) (h : G.Before y x) : G.co y x := by
  have ne : y ≠ x := fun eq => time_irrefl ad _ (eq ▸ h)
  have ov := O.overlap (O.exactBytes _ hy) (O.exactBytes _ hx)
  exact (ad.wf.co_total _ _ (act hy).2.1 (act hx).2.1 ov ne).resolve_right fun co =>
    time_irrefl ad _ (h.trans (O.earlier ad act hx hy co fin).before)

include O ad act fin in
/-- A word's whole prefix reaches a reader, even when the reader and
an individual earlier writer are in different threads. -/
theorem through (hr : G.obj r) (bytes : G.SameFp r z) (rf : G.rf x l r)
    (hy : edit y) (le : y = x ∨ G.co y x) : Carries G y r := by
  rcases O.source_kind ad hr bytes rf with rfl | hx
  · exact (O.not_before_seed ad act hy le).elim
  have edge : Carries G x r := .single ⟨⟨l,rf⟩, .inr ⟨(act hx).2.2, hr,
    same (O.exactBytes _ hx) bytes⟩, hr⟩
  rcases le with rfl | g
  · exact edge
  · exact (O.earlier ad act hy hx g fin).trans edge

include O ad act in
/-- From the first read on this word until an arbitrary later update
there is no reinitialization, including on a single byte. -/
theorem intact (hr : G.obj r) (bytes : G.SameFp r z) (ha : edit a) :
    ¬∃ s l f, G.rf s l r ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  rintro ⟨s,l,f,rf,no,cs,cf⟩
  obtain ⟨_,w,t,of'⟩ := (show G.Writes s ∧ G.Writes f ∧ ∃ t, G.In s t ∧ G.In f t from
    ad.wf.co_wf _ _ cs)
  obtain ⟨_,_,k,hk,hka⟩ := ad.wf.co_wf _ _ cf
  have ov : G.Overlap f z := ⟨k,hk,(O.exactBytes _ ha k).mp hka⟩
  have fs : G.Overlap f s := ⟨t,of'.2,of'.1⟩
  have bad : G.co f s → False := fun g =>
    ad.wf.co_irrefl _ (ad.wf.co_trans _ _ _ g cs ⟨t,of'.2,of'.2⟩)
  rcases O.cover _ w ov with ⟨init,_⟩ | rfl | hf
  · exact bad (ad.wf.co_init _ _ init (ad.wf.co_wf _ _ cs).1 fs
      (fun eq => ad.wf.co_irrefl _ (eq ▸ cs)))
  · rcases O.source_kind ad hr bytes rf with rfl | hs
    · exact ad.wf.co_irrefl _ cs
    · exact bad (O.first ad act hs)
  · exact no (act hf).1

end Object
end Lachesis.Protocol
