import Proofs.Snapshot.Fp8Gemm.Inputs.Operand
import Proofs.Snapshot.Fp8Gemm.Inputs.Compete

/-! # The unique contributing transfer for a shared operand byte -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {x y : Actor} {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {D : Box} {o : Nat}

theorem UseByte.source (team : Workers v u win) (used : UseByte v u win D n o e) :
    ∃ w, Fill v u win D n o w ∧ Origin v D u o w ∧ G.rf w (D.atByte ℓ u o) e := by
  obtain ⟨t,w,pc,k,i,j,c,op,_,_,src,low,_,hit,pos,issue,kind,ev,_⟩ := used.use
  obtain ⟨q,_,acq,_⟩ := consumed (fence:=.tcAfter) src hit pos issue low (.inl rfl)
  obtain ⟨lower,done⟩ := (matched team).acquired acq.visit
  obtain ⟨z,pay,_⟩ := done n (by omega) _ (due D.pair D.input D.side)
  obtain ⟨y,fill,origin⟩ := landed (D:=D) pay used.inside
  obtain ⟨read,noWrite,actual,nc,_⟩ := used.access
  obtain ⟨write,real,_⟩ := fill.effect
  refine ⟨y,fill,origin,Protocol.read_version (n:=n) v.admitted (fun m => Fill v u win D m o)
    (byAge team used.inside) read actual nc used.hit write real fill.hit (by rintro rfl; exact noWrite write)
    (used.received team le_rfl fill) (fun x => x.unique fill)
    (fun old lt => old.beforeFill team fill lt) (fun late lt => used.released team lt late)⟩

end Lachesis.Gemm.Inputs
