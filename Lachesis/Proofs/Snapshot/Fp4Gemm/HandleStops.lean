import Proofs.Snapshot.Fp4Gemm.Front
import Proofs.Snapshot.Shared.Project.Provenance
import Proofs.Snapshot.Shared.Project.Issue

/-! # What a view says of one thread's records

What a record did before a strong write of its own is in the view (`Kept`): in an execution trivially, in a stall because a wait that has
not returned holds later strong writes. An event of a record is one of its stages' (`staged`). And the count of the cluster barrier's
halves only grows (`clu_mono`). -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {i : Nat}

/-- What a record did before a strong write of its own is in the view. -/
def Kept (v : View ℓ runs G) : Prop := ∀ {e t i k x}, G.ev e = .own t (t,i) k x → G.Writes e → G.strong e → ∀ {k' j' y}, k' < k →
  ownAt runs t i k' j' = some y → ∃ a, v.name a = .own t i k' j'

theorem Kept.full {v : View ℓ runs G} (all : Total (ℓ.prog program) runs v.name) : Kept v := fun _ _ _ _ _ _ _ at' =>
  all (.own _ _ _ _) (by simp [Prog.evAt,at'])

/-! ## The events of a record -/

variable {v : View ℓ runs G} {k : Nat} {r : StepOut Loc} {e : E}

/-- An event of a record without units is one of its stages'. -/
theorem staged (v : View ℓ runs G) (row : (runs t)[k]? = some r) (alone : r.unit = []) (pos : (v.name e).record = some (t,k)) :
    ∃ st j x, (r.own[st]?).bind (·[j]?) = some x ∧ v.name e = .own t k st j ∧ G.ev e = .own t (t,k) st x := by
  cases hn : v.name e with
  | init l => rw [hn] at pos; cases pos
  | unit t' i' st j =>
    rw [hn] at pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
    obtain ⟨_,_,mem,_⟩ := v.index.unitAt hn row
    rw [alone] at mem
    simp at mem
  | own t' i' st j =>
    rw [hn] at pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
    have read := v.index.atName e
    rw [hn] at read
    simp only [Prog.evAt,ownAt,row,Option.bind_some,Option.map_eq_some_iff] at read
    obtain ⟨x,hx,_⟩ := read
    exact ⟨st,j,x,hx,rfl,v.index.own hn row hx⟩

/-- An own write of a record, as its access. -/
theorem staged_write (v : View ℓ runs G) (row : (runs t)[k]? = some r) (alone : r.unit = []) (pos : (v.name e).record = some (t,k)) (wr : G.Writes e)
    {l : Loc} (at_ : G.In e l) : ∃ st j x, (r.own[st]?).bind (·[j]?) = some (.acc x) ∧ x.op.writes = true ∧ l ∈ x.fp ∧ v.name e = .own t k st j ∧
      G.ev e = .own t (t,k) st (.acc x) := by
  obtain ⟨st,j,x,hx,name,ev⟩ := staged v row alone pos
  cases x <;> simp only [Exec.Writes,ev,Exec.acc?,Option.any,reduceCtorEq] at wr
  rename_i a
  rw [Warp.writes_mapR] at wr
  exact ⟨st,j,a,hx,wr,by simpa [Exec.In,Exec.fp,ev,Ev.fp] using at_,name,ev⟩

/-! ## The count of the cluster barrier's halves -/

variable {rs : List (StepOut Loc)}

theorem Host.same_clu (h : Host ℓ) {s : Thread ℓ} : ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1 ↔ pair s = pair t := by
  have eq (t : Thread ℓ) : ℓ.clusters.clu t.1 = 2 * pair t := h.cta_eq t 0
  rw [eq,eq]; omega

theorem Host.clu_same (h : Host ℓ) {s : Thread ℓ} (same : pair s = pair t) : ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1 := h.same_clu.mpr same

theorem clu_grows (X : Trace ((ℓ.prog program).env t) rs) (row : rs[i]? = some r) : (X.st i).clu ≤ (X.st (i+1)).clu := by
  rcases X.step row with valid | ⟨_,_,past⟩
  · cases bad : (X.st (i+1)).fault with
    | true => rw [fault_state valid bad]
    | false =>
      obtain ⟨_,g,o,site,_⟩ := stepFacts valid
      have pl := List.all_eq_true.mp plain_lines _ (List.mem_of_getElem? (show program.body[(X.st i).pc]? = some (g,o) from site))
      unfold Valid at valid
      rw [site] at valid
      rcases post_of_step valid with ⟨_,run⟩ | ⟨_,_,eq⟩
      · rw [(keeps pl run).2.1 bad]; exact Nat.le_add_right _ _
      · rw [eq]; exact Nat.le_refl _
  · rw [past.1]; exact Nat.le_refl _

theorem clu_mono (X : Trace ((ℓ.prog program).env t) rs) {j : Nat} (le : i ≤ j) (hj : j ≤ rs.length) : (X.st i).clu ≤ (X.st j).clu := by
  induction j, le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih => exact (ih (by omega)).trans (clu_grows X (List.getElem?_eq_getElem (by omega)))

/-- An arrival that shows its access counts. -/
theorem arrived_clu {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {o : Wr} (run : Took e s (.cluArrive o) r z) (some' : (r.own[2]?).isSome) :
    z.clu = s.clu + 1 := by
  obtain ⟨⟨mt,u⟩,step⟩ := run
  simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,step⟩ := step
  split at step <;> cases step
  · rfl
  · simp at some'

end Lachesis.Fp4
