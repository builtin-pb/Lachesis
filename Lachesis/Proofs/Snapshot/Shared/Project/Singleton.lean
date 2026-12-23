import Proofs.Snapshot.Shared.Project.Index

/-! # The name of an event in a one-event record -/
namespace Lachesis.Project

variable {Th Cta Clu L R E : Type} [Inhabited Cta]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {e : E} {v : Ev L}

namespace Index
variable (m : Index P rs G name)
include m

theorem singleton (pos : (name e).record = some (t,i))
    (hr : (rs t)[i]? = some ⟨[[v]],[]⟩) :
    name e = .own t i 0 0 := by
  have facts := m.atName e
  cases eq : name e with
  | init => simp [eq,Name.record] at pos
  | unit =>
    simp only [eq,Name.record,Option.some.injEq,Prod.mk.injEq] at pos
    obtain ⟨rfl,rfl⟩ := pos
    simp [eq,Prog.evAt,hr] at facts
  | own t i k j =>
    simp only [eq,Name.record,Option.some.injEq,Prod.mk.injEq] at pos
    obtain ⟨rfl,rfl⟩ := pos
    rw [eq] at facts
    simp only [Prog.evAt,ownAt,hr,Option.bind_some,Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at facts
    obtain ⟨_,⟨xs,hx,hj⟩,_⟩ := facts
    have lk := (List.getElem?_eq_some_iff.mp hx).choose
    obtain rfl : k = 0 := by simpa using lk
    cases hx
    have lj := (List.getElem?_eq_some_iff.mp hj).choose
    rw [show j = 0 by simpa using lj]

theorem live (pos : (name e).record = some (t,i)) : ¬ G.IsInit e := by
  rintro ⟨l,val,h⟩
  have facts := m.atName e
  cases eq : name e <;> simp [eq,Name.record] at pos
  all_goals simp [eq,h,Prog.evAt,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at facts
end Index
end Lachesis.Project
