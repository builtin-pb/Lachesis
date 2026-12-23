import Proofs.Snapshot.Fp8Gemm.Inputs.Contents
import Proofs.Snapshot.Shared.Project.UnitWriter

/-! # The partition between bookkeeping and data in a retained input load -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {y : Actor} {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key}
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "X" => v.run t
local notation "S" => Trace.st X k

local notation "B" => ledger v u win
variable {D : Box} {g : E}

variable {out : StepOut Loc} {dst byte : Nat}

private theorem line {pc : Nat} (atCopy : inboundPC pc) :
    ∃ g dst src cs mb cm, program.body[pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true) := by
  rcases atCopy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Load.Part.first.source 0 (.A 0)
  · exact Load.Part.first.source 0 (.A 1)
  · exact Load.Part.first.source 0 .B
  · exact Load.Part.rest.source 0 (.A 0)
  · exact Load.Part.rest.source 0 (.A 1)
  exact Load.Part.rest.source 0 .B

theorem incoming (w : Load.Worker v win t) (here : InCluster ℓ u t)
    (wr : G.Writes e) (pos : (v.name e).record = some (t,k)) (hr : (runs t)[k]? = some out)
    (touch : Touch out (octet dst byte) true) (pt : G.In e (octet dst byte))
    (pc : inboundPC (S).pc) :
    (byte < 64 ∧ ∃ w, (B).Edit w e) ∨
      ∃ D n j, Fill v u win D n j e ∧ D.atByte ℓ u j = octet dst byte := by
  obtain ⟨_,_,_,_,_,_,site⟩ := line pc
  obtain ⟨g,op,whichOp,_,took⟩ := touch.issued ((X).step hr)
  change program.body[(S).pc]? = some (g,op) at whichOp
  cases Option.some.inj (whichOp.symm.trans site)
  obtain ⟨i,j,stamp⟩ := v.index.unitWriter wr pos hr (tensorIssues took).1
  obtain ⟨d,n,q,unit,atK,elected,sent,atPeer,_,_,_,actual,flight,box⟩ := w.delivery stamp site
  obtain ⟨y,op,loc,atJ,fp,written,_⟩ := v.index.unitAt stamp hr
  cases Option.some.inj (loc.symm.trans (actual hr))
  rw [Exec.In,fp] at pt
  obtain ⟨p,side,same,from_,unitId⟩ := seated (r:=⟨R,h.rank_lt _⟩) sent atPeer
  subst same unitId
  have rank : R = (source p d side).val := congrArg Fin.val from_
  let D : Box := ⟨member p side,slot n,d⟩
  have pair : D.pair = p := Fin.ext (by simp only [D,Box.pair,group,member]; omega)
  have half : D.side = side := Fin.ext (by simp only [D,Box.side,member]; omega)
  obtain ⟨value,paid⟩ := box.signal
  obtain ⟨f,ix,_,_,events⟩ := flight
  obtain ⟨index,_⟩ := events 2 _ paid
  have pay : (B).Post (.full p,slot n) (n/8) (.copy d side) (ix 2) :=
    Paid.sent (w:=w) (k:=k) ⟨here,rank,elected⟩ (by rwa [unturn]) index
  by_cases isSignal : j = 2
  · subst j
    cases Option.some.inj (atJ.symm.trans paid)
    have bounds := within pt
    rw [v.index.inj (stamp.trans index.symm)]
    exact .inl ⟨by omega,_,_,_,pay⟩
  rcases box.written atJ (written.mp wr) pt with ⟨b,lt',eq⟩ | ⟨bad,_⟩
  · have addr : D.atByte ℓ u b = octet dst byte := by
      unfold Input.payload at eq
      rw [region_eq h (v:=t.1) here (member p side).isLt] at eq
      exact eq
    refine .inr ⟨D,n/8,b,⟨lt',⟨_,by rw [pair,half]; exact pay,Payload.of_write box index stamp atJ (written.mp wr) isSignal⟩,?_⟩,addr⟩
    rw [Exec.In,addr,fp]
    exact pt
  exact (isSignal bad).elim

end Lachesis.Gemm.Inputs
