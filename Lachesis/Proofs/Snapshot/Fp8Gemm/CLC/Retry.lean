import Proofs.Snapshot.Fp8Gemm.CLC.Precedence
import Proofs.Snapshot.Fp8Gemm.CLC.History

/-! # No request after the observation of a failed response -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {r : Fin 4}
  {x : Actor} {i j : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {w : Key}

open Flow.Barriers.Mailbox

include v in
theorem no_retry (sch : (ℓ.prog program).Scheduled runs) : ¬G.RetryCancel := by
  rintro ⟨a₁,w,p,d,a₂,link,pure,rf,th,same,bad,t₁,q₁,k₁,r₁,t₂,q₂,k₂,r₂,ask,failed,next,diff⟩
  let u := t₁.1
  obtain ⟨i,r,src,rec,_,sent,le,atI⟩ := issuing v u rfl ask
  have put := unit_of_issue v u atI le link (v.admitted.wf.rf_wf _ _ _ rf).1 pure
  obtain ⟨x,read⟩ := turn_read v u put rf th
  obtain ⟨_,_,hd⟩ := load_event v u read
  have within : InCluster ℓ u t₂ := by
    obtain ⟨_,_,eq,_⟩ := Prog.own_name v.index.atName next
    rw [eq] at next
    have cta := same
    rw [v.cta_own hd,v.cta_own next] at cta
    unfold InCluster
    rw [← cta]
    exact local_to h u x
  obtain ⟨j,r',src',rec',phase',sent',le',atJ⟩ := issuing v u within next
  obtain ⟨stream,D⟩ := responses v u sch
  obtain ⟨bound,exactly⟩ := D.correct ⟨sent,_,_,put⟩
  have last : i = stream.extra := by
    by_contra ne
    have success := (stream.more i).mpr (lt_of_le_of_ne bound ne)
    rw [exactly] at success
    obtain ⟨_,_,_,_,_,_,_,_,_,ans⟩ := v.index.part.events
    rw [ans] at failed
    exact no_cancel (K := ℓ.clusters) success failed
  have other : j ≤ stream.extra := by
    rw [← turn_index j] at le' atJ sent' ⊢
    obtain ⟨_,_,pair⟩ := packet v u (r := r') le' atJ
    exact (D.correct ⟨sent',_,_,pair.bytes⟩).1
  have earlier : j < i := by
    apply lt_of_le_of_ne (other.trans_eq last.symm)
    rintro rfl
    exact diff (Prod.ext (src.trans src'.symm) (rec.trans rec'.symm))
  rw [src',rec',phase'] at next
  rw [← turn_index i] at earlier read
  exact bad (.inl (preceding v u read next same earlier).reach)

theorem safe_requests (h : Host ℓ program a b c)
    (hr : (ℓ.prog program).Runs runs) (events : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) : ¬G.RetryCancel := by
  obtain ⟨v,_⟩ := View.full h events ad hr.2.1 hr.later
  exact no_retry v hr.2.2

end Lachesis.Gemm.CLC
