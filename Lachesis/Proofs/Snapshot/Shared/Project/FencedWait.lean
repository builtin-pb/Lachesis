import Proofs.Snapshot.Shared.Project.Passage
import Proofs.Snapshot.Shared.Project.Fence
import Proofs.Snapshot.Shared.Project.Report

/-!
# An acquire and the fence separating it from a later operation

The interval check only constrains exits. Branches inside may skip
work or take any number of steps. Existence of the later operation
makes the earlier wait and fence real even in a restricted trace.
-/
namespace Lachesis.Project
open Flow

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k a p addr n : Nat} {w y : E} {op : Ev L}
  {fp : List L} {f : Fence} {x : Trace (P.env t) (rs t)}

def Acquires (G : Exec (ids Th Cta Clu L) E) (t : Th) (fp : List L) (q : E) (sc : Scope := .cta) :=
  ∃ i bit v, G.ev q = .own t (t,i) 1 (.acc ⟨fp,.read (.strong .acquire sc)
    (.wait (.parity bit)) v⟩)

/-- A later operation shows that the wait returned. -/
theorem Index.returned {sc : Scope} (m : Index P rs G name)
    (held : Held G t k w) (live : k < (rs t).length) (lt : i < k)
    (wait : x.Says i (.wait .acquire sc addr n))
    (bar : (P.env t).mbar (.sp .shared) addr = some fp) :
    ∃ q bit v, name q = .own t i 1 0 ∧ G.ev q = .own t (t,i) 1 (.acc ⟨fp,.read (.strong .acquire sc)
      (.wait (.parity bit)) v⟩) := by
  have row := List.getElem?_eq_getElem (lt.trans live)
  obtain ⟨_,v,shape⟩ := wait.wait row bar
  rw [shape] at row
  obtain ⟨q,pos,read,_⟩ := m.prior held lt row (k:=1)
    (v:=.acc ⟨fp,.read (.strong .acquire sc) (.wait (.parity (Phase.parity.odd n))) v⟩) rfl
  exact ⟨q,_,v,pos,read⟩

theorem Index.fencedWait (m : Index P rs G name)
    (held : Held G t k w) (live : k < (rs t).length)
    (issue : G.ev y = .own t (t,k) j op)
    (start : x.st 0 = (P.env t).start) (lt : i < k) (pc : (x.st i).pc = a)
    (wait : x.Says i (.wait .acquire .cta addr n))
    (bar : (P.env t).mbar (.sp .shared) addr = some fp)
    (low : a < p) (past : p < (x.st k).pc)
    (checked : intact a p [] (P.env t).code)
    (site : (P.env t).code[p]? = some (none,.fence f)) :
    ∃ q b z, name q = .own t i 1 0 ∧ Acquires G t fp q ∧
      G.ev b = .own t (t,z) 0 (.fence f) ∧ G.po q b ∧ G.po b y := by
  obtain ⟨z,path,_⟩ := x.cross (i:=i) checked (by rw [pc]; exact fun _ => ⟨le_rfl,low.le⟩)
  have before : z < k := by
    by_contra! ge
    rcases ge.eq_or_lt with eq|h
    · have := path.endAt (eq ▸ live.le)
      subst z
      omega
    have := (path.inside lt.le h live.le).2
    omega
  have atF := path.endAt (before.trans live).le
  have after : i < z := lt_of_le_of_ne path.le (by rintro rfl; omega)
  rw [←atF] at site
  have fence := (Trace.atFence start (before.trans live).le site).2
  obtain ⟨b,_,bf⟩ := m.fence held live before fence
  obtain ⟨q,bit,v,pos,read⟩ := m.returned held live lt wait bar
  exact ⟨q,b,z,pos,⟨i,bit,v,read⟩,bf,m.part.events.order read bf (.inl after),
    m.part.events.order bf issue (.inl before)⟩

end Lachesis.Project
