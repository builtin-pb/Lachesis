import Proofs.Snapshot.Shared.Project.Issue
import Proofs.Snapshot.Shared.Project.Singleton

/-! # All writes in an issue-only instruction belong to a particular unit -/
namespace Lachesis.Project.Index

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i : Nat} {a : E} {r : StepOut L} {op : AsyncOp}

theorem unitWriter (m : Index P rs G name)
    (wr : G.Writes a) (pos : (name a).record = some (t,i)) (row : (rs t)[i]? = some r)
    (kind : r.own = [r.unit.map fun _ => .issue op]) :
    ∃ k j, name a = .unit t i k j := by
  cases ev : G.ev a with
  | init _ _ => exact (m.live pos ⟨_,_,ev⟩).elim
  | unit _ _ =>
    obtain ⟨_,_,_,_,_,_,atA,_⟩ := Prog.unit_name m.atName ev
    simp only [atA,Name.record,Option.some.injEq,Prod.mk.injEq] at pos
    obtain ⟨rfl,rfl⟩ := pos
    exact ⟨_,_,atA⟩
  | own _ _ _ x =>
    obtain ⟨_,_,_,atA,read⟩ := Prog.own_name m.atName ev
    simp only [atA,Name.record,Option.some.injEq,Prod.mk.injEq] at pos
    obtain ⟨rfl,rfl⟩ := pos
    simp only [ownAt,row,Option.bind_some,Option.bind_eq_some_iff] at read
    obtain ⟨st,hs,hx⟩ := read
    have mem := List.mem_of_getElem? hs
    rw [kind,List.mem_singleton] at mem
    subst st
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
    simp [Exec.Writes,Exec.acc?,ev] at wr

end Lachesis.Project.Index
