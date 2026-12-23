import Proofs.Snapshot.Shared.Project.Query

/-! # Every named asynchronous event retains the predecessors of its issue -/

namespace Lachesis.Project
variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {a : E}

open Flow

theorem Index.unitAt (m : Index P rs G name) (pos : name a = .unit t i k j)
    {r : StepOut L} (row : (rs t)[i]? = some r) :
    ∃ u b, r.unit[k]? = some u ∧ u[j]? = some b ∧ G.fp a = b.fp ∧
      (G.Writes a ↔ b.op.writes = true) ∧ ∃ f w, G.ev a = .unit f w ∧ name f = .own t i 0 k := by
  have use := m.atName a
  rw [pos] at use
  simp only [Prog.evAt,row,Option.bind_some,Option.map_eq_some_iff] at use
  obtain ⟨b,hb,_⟩ := use
  obtain ⟨f,w,ev,issued,eq⟩ := Prog.unit_ev m.atName pos row hb
  obtain ⟨unit,mem,atJ⟩ := Option.bind_eq_some_iff.mp hb
  have both := Access.mk.inj eq
  have wr := congrArg Op.writes both.2
  rw [Warp.writes_mapR,Warp.writes_mapR] at wr
  exact ⟨unit,b,mem,atJ,by rw [Exec.fp,ev]; exact both.1,
    by simp only [Exec.Writes,ev,Exec.acc?,Option.any,wr],f,w,ev,issued⟩

theorem Index.emitted (m : Index P rs G name) (x : Trace (P.env t) (rs t))
    (pos : name a = .unit t i k j) {r : StepOut L} (row : (rs t)[i]? = some r)
    {g : Guard Nat} {op : Instr Nat}
    (site : (P.env t).code[(x.st i).pc]? = some (g,op)) :
    Took (P.env t) (x.st i) op r (x.st (i+1)) := by
  obtain ⟨_,_,mem,_⟩ := m.unitAt pos row
  rcases x.step row with valid|⟨_,empty,_⟩
  · unfold Valid at valid
    rw [site] at valid
    rcases post_of_step valid with ok|⟨_,empty,_⟩
    · exact ok.2
    rw [empty] at mem
    simp at mem
  rw [empty] at mem
  simp at mem

theorem Index.heldUnit (m : Index P rs G name) (x : Trace (P.env t) (rs t))
    (pos : name a = .unit t i k j) : Held G t i a := by
  have row := List.getElem?_eq_getElem (m.record (t:=t) (i:=i) (e:=a) (by rw [pos]; rfl))
  obtain ⟨unit,_,mem,_,_,_,f,w,ev,issued⟩ := m.unitAt pos row
  have origin := x.step row
  rcases origin with valid|⟨_,empty,_⟩
  · obtain ⟨op,tail,out⟩ := valid.issueAlone (List.ne_nil_of_mem (List.mem_of_getElem? mem))
    have lt := (List.getElem?_eq_some_iff.mp mem).1
    have issue := m.own (v:=.issue op) issued row (by simp [out,lt])
    exact .asynchronous issue (by rw [Exec.issueOf,ev]) (by simp [Exec.Writes,Exec.acc?,issue])
  rw [empty] at mem
  simp at mem

end Lachesis.Project
