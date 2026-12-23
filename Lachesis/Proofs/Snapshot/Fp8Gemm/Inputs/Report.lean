import Proofs.Snapshot.Fp8Gemm.Inputs.Gates
import Proofs.Snapshot.Shared.Protocol.Shared

/-! # From a slot acquisition to reported data accesses -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}

local notation "B" => ledger v u win
variable {D : Box} {o : Nat} {g : E}

variable {issuer : Thread ℓ} {b' a' : E}

theorem Gate.accept {scope : Scope} (g : Gate v u win w m t q a' scope) (team : Workers v u win)
    (pay : (B).Post w n z e) (lt : n < m)
    {op : AsyncOp} {tx : Int} {count : Nat} {value : Val}
    (issue : G.ev b' = .own issuer (issuer,k) 0 (.issue op))
    (ev : G.ev e = .unit b' (.signal (location ℓ u w) (.mb count tx) value)) :
    G.Obs e q ∧ G.BasePath e q := by
  obtain ⟨i,p,c,read⟩ := g.read
  refine (((matched team).carries pay g.visit lt).landed ev read ?_).2
  rw [v.cta_own read,←g.localTo]
  exact v.cta_unit (n:=7) (off:=offset w) issue ev

theorem Gate.receive {scope : Scope} (g : Gate v u win (.full D.pair,D.slot) (m+1) t q a' scope)
    (team : Workers v u win) (le : n ≤ m)
    (pay : (B).Post (.full D.pair,D.slot) n (.copy D.input D.side) e) :
    G.BasePath e q := by
  cases pay.2 with
  | copy worker src visit pos =>
    obtain ⟨_,_,_,issue,ev⟩ := copyEvent src visit pos
    simp only [stage] at ev
    rw [show bytes (ℓ.clusters.cta u (lead D.pair)) (8*D.slot.val) 8 =
      location ℓ u (.full D.pair,D.slot) by simp [location,rank,offset]] at ev
    exact (g.accept team pay (by omega) issue ev).2

theorem Box.sharedAt (v : View h runs G) (D : Box) (u : Fin ℓ.nctas) (j : Nat) :
    G.space (D.atByte ℓ u j) = .shared ∧ G.home (D.atByte ℓ u j) = ℓ.clusters.cta u D.receiver := by
  exact v.at_byte (off:=D.start) (n:=j+1)
    (List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_self j),rfl⟩)

/-- The data event is local to its receiving CTA. The credit on the
leader's word is nevertheless the completion of this very unit. -/
theorem Fill.landing (a : Fill v u win D n o e) :
    G.Writes e ∧ ¬G.IsInit e ∧ Protocol.SharedAccess G (ℓ.clusters.cta u D.receiver) e ∧
    (∃ z, (B).Post (.full D.pair,D.slot) n (.copy D.input D.side) z ∧ G.CompletedBy e z) ∧
    ∀ l, G.In e l → G.space l = .shared ∧ G.home l = ℓ.clusters.cta u D.receiver := by
  classical
  obtain ⟨z,pay,part⟩ := a.marked
  obtain ⟨t,k,_,out,unit,_,row,actual,pos,flight,box⟩ := contents pay
  obtain ⟨i,fp,atI,issue,act,inside⟩ :=
    v.index.unitPayload row actual flight pos box part
  have shared (l : Loc) (hl : l ∈ fp) :
      G.space l = .shared ∧ G.home l = ℓ.clusters.cta u D.receiver := by
    obtain ⟨j,_,rfl⟩ := inside l hl
    exact D.sharedAt v u j
  obtain ⟨b,atZ⟩ := box.signal
  obtain ⟨i',ix,atI',_,events⟩ := flight
  obtain ⟨stamp,signal⟩ := events 2 _ atZ
  rw [v.index.inj (stamp.trans pos.symm),v.index.inj (atI'.trans atI.symm)] at signal
  rcases act with ⟨read,act⟩|act
  all_goals
    refine ⟨by rw [Exec.Writes,Exec.acc?,act]; rfl,by simp [Exec.IsInit,act],
      Protocol.shared_access issue rfl act rfl a.hit shared,
      ⟨z,pay,(Copy.unit_completes issue rfl act rfl signal rfl).2⟩,fun l m => shared l (by simpa [Exec.In,Exec.fp,act] using m)⟩

theorem Fill.effect (a : Fill v u win D n o e) :
    G.Writes e ∧ ¬G.IsInit e ∧ Protocol.SharedAccess G (ℓ.clusters.cta u D.receiver) e ∧
    ∃ z, (B).Post (.full D.pair,D.slot) n (.copy D.input D.side) z ∧ G.CompletedBy e z :=
  have ⟨wr,real,shared,done,_⟩ := a.landing
  ⟨wr,real,shared,done⟩

theorem Fill.refill (a : Fill v u win D n o e) :
    ∃ t q i, Gate v u win (.empty D.rank,D.slot) n t q i .cluster ∧ G.issueOf e = some i ∧ G.BasePath q i := by
  obtain ⟨z,pay,part⟩ := a.marked
  cases pay.2 with
  | @copy t k _ _ _ _ worker src hit pos =>
    obtain ⟨i,_,mark,issue,_⟩ := copyEvent src hit pos
    obtain ⟨q,gate⟩ := reacquired src hit pos issue
    refine ⟨t,q,i,gate,?_,?_⟩
    · have live := v.index.record (e:=z) (t:=t) (i:=k) (by rw [pos]; rfl)
      rcases part.atUnit (m:=0) pos with atE|atE
      all_goals
        obtain ⟨_,_,_,_,_,_,b,x,ev,start⟩ := v.index.unitAt atE (List.getElem?_eq_getElem live)
        rw [Exec.issueOf,ev,v.index.inj (start.trans mark.symm)]
    obtain ⟨_,_,_,read⟩ := gate.read
    exact Exec.path_plain gate.prior (.inl (by rw [Exec.tcgen05,read])) (by rw [Exec.tcgen05,issue]; rfl)

end Lachesis.Gemm.Inputs
