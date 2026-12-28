import Kernels.FA4Backward.Main.Fed

/-! # Complete classification of main's global accesses

This direction starts with a performed event. In particular, it
does not require that every thread reached its epilogue. -/

namespace Lachesis.Backward.Main
open Front Setup Script Exec

variable {S : Launches} {t : S.Thread} {D : Setup S} {r : Record} {H : History S}
  {i k j : Nat} {l : Place} {e o : H.E} {y : Ev Place}
  {st : List (Lachesis.Access Place Nat .unit)} {b : Lachesis.Access Place Nat .unit}
  {op : Op H.E .unit} {ls : List Place}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

private theorem unit (h : Active D t) (ok : H.Sound)
    (hr : (H.runs t)[i]? = some r) (own : ownAt H.runs t i 0 j = some y)
    (ho : H.X.ev o = .own t (t,i) 0 y)
    (he : H.X.ev e = .unit o ⟨b.fp, op⟩)
    (effect : ∀ v, b.op = .read .weak (.feed .src) v → op = .read .weak (.feed .src) v)
    (writes : b.op.writes → op.writes)
    (hs : st ∈ r.unit) (hu : b ∈ st) {z : Loc} (mem : (some t.1.val,z) ∈ b.fp)
    (sp : H.X.space ((I).byte (some t.1.val,z)) = .global) :
    Feed D H e ((I).byte (some t.1.val,z)) ∨ Reduction.Issued D H e ∧ H.X.Writes e := by
  obtain ⟨_,f⟩ := Reduction.classify h ok
  rcases f hr ⟨o,_,_,ho⟩ with q|⟨_,_,oth,form⟩|⟨_,_,_,_,s,form⟩
  · rw [Internal.quiet q] at hs
    cases hs
  · rcases oth.traffic h form with ih|load
    · exact (internal_not_global D H t (ih.2 _ hs _ hu _ mem) sp).elim
    exact .inl (load.feed h hr own ho he effect hs hu mem sp)
  obtain ⟨_,_,_,_,strip,rfl⟩ := s.resolve h form
  obtain rfl := issued_one (w:=.bulkGroup) hr own rfl
  refine .inr ⟨⟨t,i,_,_,_,_,_,_,o,strip,hr,ho,by rw [issueOf,he]⟩,?_⟩
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp hu with rfl|hu
  · exact (internal_not_global D H t (Internal.shared _ mem) sp).elim
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
  have yes := writes rfl
  simpa [Writes,he,acc?] using yes

private theorem effect {E F : Type} {name : E → F} {idx : Nat → F}
    {a : Op E .unit} {b : Op Nat .unit} (eq : a.mapR name = b.mapR idx) :
    (∀ v, b = .read .weak (.feed .src) v → a = .read .weak (.feed .src) v) ∧
    (b.writes → a.writes) := by
  constructor
  · rintro v rfl
    cases a <;> simp only [Op.mapR] at eq <;> cases eq
    rfl
  cases a <;> cases b <;> simp [Op.mapR,Op.writes] at eq ⊢

theorem global_event (D : Setup S) (ok : H.Sound) (which : (H.X.ctaOf e).1 = 1)
    (ni : ¬H.X.IsInit e) (hi : H.X.In e l) (sp : H.X.space l = .global) :
    Feed D H e l ∨ Reduction.Issued D H e ∧ H.X.Writes e := by
  obtain ⟨t,who,eq⟩ := H.issuer ni
  have h : Active D t := ⟨eq.symm.trans which⟩
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | own =>
    obtain ⟨_,_,_,_,ev,hy⟩ := H.thread_event who ⟨_,_,_,_,he⟩
    exact (no_own_global D ok h ev hy hi sp).elim
  | unit o b =>
    obtain ⟨_,_,_,named,_⟩ := H.graph
    obtain ⟨t',i,j,k,r,b₀,_,hr,hb,iss,eff⟩ := Prog.unit_name named he
    have v := named o
    rw [iss,Prog.evAt] at v
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp v
    have ho := Prog.ev_own named iss hy
    simp only [thOf,he,ho,Option.some.injEq] at who
    subst t'
    obtain ⟨st,hs,hu⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨fp,op⟩ := b
    obtain ⟨rfl,opEq⟩ := Lachesis.Access.mk.inj eff
    rw [In,fp_unit he] at hi
    obtain ⟨⟨tag,z⟩,mem,rfl⟩ := List.mem_map.mp hi
    obtain rfl := H.unit_launch (List.mem_of_getElem? hr) (List.mem_of_getElem? hs)
      (List.mem_of_getElem? hu) mem
    exact unit h ok hr hy ho he (effect opEq).1 (effect opEq).2
      (List.mem_of_getElem? hs) (List.mem_of_getElem? hu) mem sp

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.global_event
