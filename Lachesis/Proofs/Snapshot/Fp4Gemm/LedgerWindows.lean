import Proofs.Snapshot.Fp4Gemm.LedgerProjects
import Proofs.Snapshot.Fp4Gemm.ValidEvents

/-! # Every update of an mbarrier is in its phase's window

In an execution every update of an mbarrier is a payment of the ledger, so after a word's first phase it follows a wait that saw the
phase begin. A named barrier takes no such update. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {a : E}

/-- **Every update of an mbarrier is a payment.** -/
theorem update_paid (T : Tale v (fun t => (runs t).length) wins) (total : Total (ℓ.prog program) runs v.name) (mb : G.mbUpdate a) :
    ∃ w, (ledger T).Edit w a := by
  obtain ⟨u,upd,obj,kind⟩ : ∃ u, G.upd? a = some u ∧ u.obj ∧ ((∃ n x, u = .mb n x) ∨ u = .mbInc) := by
    rcases mb with ⟨n,x,e⟩ | e
    · exact ⟨_,e,rfl,.inl ⟨n,x,rfl⟩⟩
    · exact ⟨_,e,rfl,.inr rfl⟩
  obtain ⟨rd,wr,ob,_⟩ := update_facts upd obj
  have real := Exec.Reads.not_init rd
  obtain ⟨x,act⟩ := Exec.access_of (.inr wr) real
  have word : Valid.Word8 (G.fp a) := by
    rw [Exec.upd?] at upd
    cases Valid.seen T total act with
    | @own _ _ _ _ _ _ b _ _ ev A =>
      rw [(Exec.own_facts ev).2.1]
      rw [(Exec.own_facts ev).1] at upd
      obtain ⟨_,op⟩ := b
      cases op <;> simp only [Op.mapR,reduceCtorEq,Option.some.injEq] at upd
      subst upd
      cases A with
      | pay _ _ word _ => exact word
      | moved h => cases h.1
      | query _ op | peek _ op => rcases op with op | op <;> cases op
      | fresh _ op | look _ op | pass _ _ _ _ _ op => cases op
      | _ => rcases kind with ⟨_,_,rfl⟩ | rfl <;> simp_all
    | @unit _ _ b ev W =>
      rw [show G.fp a = b.fp by rw [Exec.fp,ev]]
      cases W with
      | pay _ word _ => exact word
      | moved h =>
        obtain ⟨_,op⟩ := b
        rw [Exec.acc?,ev] at upd
        cases op <;> simp at upd <;> cases h.1
  obtain ⟨u',o,al,bound,fp⟩ := word
  have point : G.In a (octet u' o) := by rw [Exec.In,fp]; exact octet_mem.mpr ⟨rfl,by omega,by omega⟩
  rcases mbar_write T wr real point (by unfold Valid.gauge; omega) with ⟨no,_⟩ | ⟨_,w,n,x,post⟩
  · rw [ob] at no; cases no
  · exact ⟨w,n,x,post⟩

/-- **No update falls outside its phase's window.** -/
theorem windows (T : Tale v (fun t => (runs t).length) wins) (total : Total (ℓ.prog program) runs v.name) : ¬G.UnwaitedPhase := by
  rintro ⟨_,mb,high,missing⟩
  obtain ⟨w,n,i,post⟩ := update_paid T total mb
  cases n with
  | zero =>
    obtain ⟨_,_,_,rv,_⟩ := (matched T).atPost post
    rw [rv,Batch.state_phase] at high
    omega
  | succ n => exact missing ((matched T).reopened post mb)

end Lachesis.Fp4
