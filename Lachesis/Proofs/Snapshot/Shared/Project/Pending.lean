import Proofs.Snapshot.Shared.Project.Stall
import Proofs.Snapshot.Shared.Project.Query
import Proofs.Snapshot.Shared.Protocol.Debt

/-! # A pending query has a completed probe -/
namespace Lachesis.Project.Stall
open Flow

variable {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} (c : Stall P) {t : Th} {i j k m : Nat}
  {ls : List L} {p : Bool} {v : Ev L}

theorem current {a : c.E} (pause : c.X.WaitsAt c.D a) (pos : c.name a = .own t i k m) :
    ∃ y, ownAt c.runs t i k m = some y ∧ c.X.ev a = .own t (t,i) k y := by
  obtain ⟨_,_,_,_,ev⟩ := pause.thread
  obtain ⟨n,j,_,atA,occ⟩ := Prog.own_name c.index.atName ev
  cases atA.symm.trans pos
  exact ⟨_,occ,Prog.ev_own c.index.atName atA occ⟩

theorem prior {a : c.E} {n l : Nat} (pause : c.X.WaitsAt c.D a)
    (pos : c.name a = .own t i k m)
    (lt : j < i ∨ j = i ∧ n < k) (old : ownAt c.runs t j n l = some v) :
    ∃ b, c.label b = .own t j n l ∧ c.H.ev b = .own t (t,j) n v := by
  classical
  obtain ⟨b,hb⟩ := c.total (.own t j n l) (by simp [Prog.evAt,old])
  have earlier := Prog.ev_own c.index.atName hb old
  obtain ⟨_,_,ev⟩ := c.current pause pos
  have done := pause.2.2 _ (c.index.part.events.order earlier ev lt)
  exact ⟨⟨b,done⟩,hb,c.restricted.own earlier⟩

theorem query (wait : c.Waiting t i) (row : Query (c.runs t) i ls p) :
    (¬∃ e, c.label e = .own t i 1 0) ∧
    (∃ e, c.H.obj e ∧ c.H.fp e = ls) ∧
    ∃ b s v, c.X.WaitsAt c.D b ∧ c.X.ev b =
      .own t (t,i) 1 (.acc ⟨ls,.read s (.wait (.parity p)) v⟩) := by
  have pos := List.getElem?_eq_getElem (c.record wait)
  obtain ⟨sc,sem,v,w,shape⟩ := row pos
  rw [shape] at pos
  obtain ⟨b,k,j,pause,hb⟩ := wait
  have addr : k = 1 ∧ j = 0 := by
    obtain ⟨y,occ,ev⟩ := c.current pause hb
    have blocks := pause.2.1
    rw [Exec.blocks,Exec.acc?,ev] at blocks
    simp only [ownAt,pos,Option.bind_some] at occ
    rcases k with _|(_|k) <;> rcases j with _|j <;>
      simp at occ <;> first | (subst_vars; contradiction) | exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := addr
  have early : ownAt c.runs t i 0 0 =
      some (.acc ⟨ls,.read (.strong .relaxed sc) (.test (.parity p)) v⟩) := by
    rw [ownAt,pos]; rfl
  obtain ⟨z,_,hz⟩ := c.prior pause hb (.inr ⟨rfl,by decide⟩) early
  refine ⟨?_,⟨z,?_,?_⟩,b,.strong sem sc,w,pause,c.index.own hb pos rfl⟩
  · rintro ⟨e,whereAt⟩
    exact pause.1 ((c.index.inj (whereAt.trans hb.symm)) ▸ e.property)
  · rw [Exec.obj,Exec.acc?,hz]; rfl
  · rw [Exec.fp,hz]; rfl

/-- Turn parity into a strict bound on a missing payment. The probe
  suffices for identifying the object even if this is its first wait. -/
theorem owed {W R : Type} {T : Protocol.Trace W R {e // c.D e}}
    {w : W} {d : MbCount} {n : Nat}
    (projects : T.Projects c.H) (kind : T.kind w = .mbar d)
    (lookup : (∃ e, c.H.obj e ∧ c.H.fp e = ls) →
      ∃ z, Protocol.Object c.H z (T.Edit w) ∧
        c.H.wv z = (T.batch w 0).state (T.kind w) 0 ∅ ∧ c.H.fp z = ls)
    (wait : c.Waiting t i) (row : Query (c.runs t) i ls (n%2 == 0))
    (reserve : (¬∃ e, c.label e = .own t i 1 0) → T.Missing w n) :
    ∃ k < n, T.Missing w k := by
  obtain ⟨no,probe,b,strength,val,pause,ev⟩ := c.query wait row
  obtain ⟨z,O,start,fp⟩ := lookup probe
  refine projects.missing c.admitted O start (b := b) ?_ (strength := strength)
    (v := val) ?_ (.inl ⟨d,kind,rfl,reserve no⟩) (c.denied b pause)
  · intro l
    rw [Exec.In,Exec.In,fp,Exec.fp,ev]
    rfl
  · rw [Exec.acc?,ev]; rfl

end Lachesis.Project.Stall
