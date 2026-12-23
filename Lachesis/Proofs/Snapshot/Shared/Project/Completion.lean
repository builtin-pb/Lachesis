import Proofs.Snapshot.Shared.Project.Commit

/-! # Location and issuer of a completion retained in a prefix -/
namespace Lachesis.Project.Index
open Flow

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {a : E} {r : StepOut L} {words : List (List L)}

theorem completion (m : Index P rs G name) (all : Units rs name)
    (pos : name a = .unit t i k j) (row : (rs t)[i]? = some r)
    (sent : Committed r words) :
    j = 0 ∧ k < words.length ∧
    ∃ f w fp, words[k]? = some fp ∧ name f = .own t i 0 k ∧
      G.ev f = .own t (t,i) 0 (.issue .commit) ∧ G.ev a = .unit f (.signal fp (.mb 1 0) w) := by
  obtain ⟨u,b,unit,atJ,_,_,f,_,_,src⟩ := m.unitAt pos row
  have lt := (List.getElem?_eq_some_iff.mp unit).1.trans_eq sent.size
  have atK := List.getElem?_eq_getElem lt
  obtain ⟨w,signal⟩ := sent.signal atK
  rw [signal] at unit
  cases Option.some.inj unit
  obtain rfl : j = 0 := by
    have one := (List.getElem?_eq_some_iff.mp atJ).1
    change j < 1 at one
    omega
  obtain ⟨g,ix,p,ev,point⟩ := m.flight all src row signal sent.kind
  obtain ⟨equal,unit⟩ := point 0 _ rfl
  rw [m.inj (equal.trans pos.symm)] at unit
  exact ⟨rfl,lt,g,w,_,atK,p,ev,unit⟩

end Lachesis.Project.Index
