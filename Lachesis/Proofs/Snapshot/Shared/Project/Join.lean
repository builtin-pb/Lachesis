import Proofs.Snapshot.Shared.Project.Simple

/-! # A blocked ordinary instruction has paid for its own rendezvous -/
namespace Lachesis.Project
open Flow Warp Front

variable {e : Env Nat Loc} {s : State} {out : StepOut Loc}
  {k j : Nat} {a : Access Loc Empty .thread}

theorem Simple.locate {op : Instr Nat} (p : Simple e s out op)
    (site : (out.own[k]?).bind (·[j]?) = some (.acc a)) (test : a.op.blocks) :
    ∃ n ≤ 1, ∃ sm v mode w, n < k ∧
      (out.own[n]?).bind (·[1]?) =
        some (.acc ⟨[e.meet s.meets],.rmw mode .rendezvousArrive none w⟩) ∧
      a = ⟨[e.meet s.meets],.read sm (.wait (.reached e.peers)) v⟩ := by
  have block {rows : List (List (Ev Loc))} {i : Nat} (h : (rows[i]?).bind (·[j]?) = some (.acc a)) :
      Blocks ⟨rows,[]⟩ := by
    obtain ⟨g,hit,yes⟩ := bind_getElem_mem h
    exact ⟨_,List.mem_of_getElem? hit,_,List.mem_of_getElem? yes,test⟩
  cases p with
  | silent q =>
    obtain ⟨g,hit,yes⟩ := bind_getElem_mem site
    exact (q ⟨_,List.mem_of_getElem? hit,_,List.mem_of_getElem? yes,test⟩).elim
  | meeting pre post x ord mt _ le left right shape =>
    rw [shape,List.append_assoc] at site
    by_cases lt : k < pre.length
    · rw [List.getElem?_append_left lt] at site
      exact (left (block site)).elim
    rw [List.getElem?_append_right (by omega)] at site
    simp only [syncEvs,List.cons_append,List.nil_append] at site
    rcases eq : k - pre.length with _|(_|n)
    · rw [eq] at site
      cases j with
      | zero => cases site
      | succ j =>
        cases j <;> simp at site
        subst a; contradiction
    · rw [eq] at site
      rcases j with _|j <;> simp at site
      subst a
      refine ⟨pre.length,le,_,_,if ord then .strong (.relaxed,.release) .cta else .weak,
        mt.2.1,by omega,?_,rfl⟩
      rw [shape,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    · rw [eq] at site
      exact (right (block (i := n) site)).elim

namespace Stall
variable {ℓ : KLaunch} {d : KDecoded} (c : Stall (ℓ.prog d))
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat}

theorem access (wait : c.Waiting t i) :
    ∃ b k j a, c.X.WaitsAt c.D b ∧ c.name b = .own t i k j ∧
      ownAt c.runs t i k j = some (.acc a) ∧ a.op.blocks := by
  obtain ⟨b,k,j,pause,pos⟩ := wait
  obtain ⟨y,occ,ev⟩ := c.current pause pos
  have test := pause.2.1
  rw [Exec.blocks,Exec.acc?,ev] at test
  cases y <;> try contradiction
  exact ⟨b,k,j,_,pause,pos,occ,by simpa using test⟩

theorem joining {op : Instr Nat} (hw : ℓ.nthreads % 32 = 0)
    (wait : c.Waiting t i) (row : (c.runs t)[i]? = some out)
    (simple : Simple ((ℓ.prog d).env t) ((c.tape t).st i) out op) : c.Joining t i := by
  obtain ⟨b,k,j,a,pause,pos,part,test⟩ := c.access wait
  have event := Prog.ev_own c.index.atName pos part
  rw [ownAt,row,Option.bind_some] at part
  obtain ⟨n,le,sm,v,mode,w,lt,earlier,rfl⟩ := simple.locate part test
  have has : ownAt c.runs t i n 1 =
      some (.acc ⟨[.meet t.1 (t.2.val/32) (c.clock t i)],.rmw mode .rendezvousArrive none w⟩) := by
    rw [ownAt,row]; exact earlier
  obtain ⟨a,ha,_⟩ := c.prior pause pos (.inr ⟨rfl,lt⟩) has
  rw [peers hw] at event
  exact ⟨⟨a.1,_,_,_,_,a.2,le,Prog.ev_own c.index.atName ha has⟩,b,k,sm,v,pause,event⟩

end Stall
end Lachesis.Project
