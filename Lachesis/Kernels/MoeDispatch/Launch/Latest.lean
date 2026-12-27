import Kernels.MoeDispatch.Launch.Rows

/-! # Identifying the source byte of a single consumer

The three cases are the store itself, a store ordered before it, or a
store ordered after the load. The proof uses per-byte coherence even
when the load spans several differently aligned writes.
-/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} (H : History S C)
    {w e : H.E} {m z v : Nat}

theorem latest (read : H.X.Reads e) (mem : H.X.In e (byte m z))
    (value : puts H.X w m z v) (ni : ¬H.X.IsInit w) (ne : w ≠ e)
    (cause : H.X.Cause w e)
    (order : ∀ f, H.X.Writes f → ¬H.X.IsInit f → H.X.In f (byte m z) →
      f = w ∨ (f ≠ w ∧ H.X.Cause f w) ∨ H.X.Cause e f) :
    H.X.rf w (byte m z) e := by
  obtain ⟨hw,_,pos,_⟩ := value
  have mw : H.X.In w (byte m z) := List.mem_of_getElem? pos
  obtain ⟨f,rf⟩ := H.ok.wf.rf_total _ _ read mem
  obtain ⟨wr,_,mf,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have nf : ¬H.X.IsInit f := fun init => H.ok.no_read_init rf init hw mw ni ne cause
  rcases order f wr nf mf with rfl|⟨diff,before⟩|after
  · exact rf
  · exact (H.ok.no_read_overwritten rf hw mw diff.symm ne cause
      (H.ok.co_of_cause wr hw ⟨_,mf,mw⟩ diff before)).elim
  · exact (H.ok.not_cause_rf rf after).elim

theorem latest_store {j : Nat}
    (value : puts H.X w m z v)
    (order : ∀ f, H.X.Writes f → ¬H.X.IsInit f → H.X.In f (byte m z) →
      H.X.launchAt f < 48*(j+1) → f = w ∨ H.X.Cause f w)
    (f) (hit : H.X.In f (byte m z)) (limit : H.X.IsInit f ∨ H.X.launchAt f < 48*(j+1)) :
    ¬H.X.co w f := by
  intro co
  obtain ⟨hw,_,pos,_⟩ := value
  have wr := (H.ok.wf.co_wf _ _ co).2.1
  have mw : H.X.In w (byte m z) := List.mem_of_getElem? pos
  have diff : f ≠ w := fun eq => H.ok.wf.co_irrefl w (eq ▸ co)
  apply H.ok.co_cycle co
  by_cases old : H.X.IsInit f
  · exact H.ok.wf.co_init _ _ old hw ⟨_,hit,mw⟩ diff
  exact H.ok.co_of_cause wr hw ⟨_,hit,mw⟩ diff
    ((order f wr old hit (limit.resolve_left old)).resolve_left diff)

end Lachesis.Dispatch.History
