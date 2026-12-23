import Proofs.Snapshot.Shared.Project.Units
import Proofs.Snapshot.Shared.Project.Effects

/-! # Presence of a fence before an effect -/
namespace Lachesis.Project

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {a e : E} {v : Ev L}

theorem Index.fence (m : Index P rs G name) (held : Held G t i e)
    (live : i < (rs t).length) (lt : j < i)
    {x : Trace (P.env t) (rs t)} {f : Fence} (site : x.Says j (.fence f)) :
    ∃ a, name a = .own t j 0 0 ∧ G.ev a = .own t (t,j) 0 (.fence f) := by
  have row := List.getElem?_eq_getElem (lt.trans live)
  have eq : (rs t)[j] = ⟨[[.fence f]],[]⟩ := (site row).1
  rw [eq] at row
  obtain ⟨a,h,ev,_⟩ := m.prior held lt (k := 0) (v := .fence f) row rfl
  exact ⟨a,h,ev⟩

end Lachesis.Project
