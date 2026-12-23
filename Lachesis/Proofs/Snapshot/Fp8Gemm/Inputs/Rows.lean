import Proofs.Snapshot.Fp8Gemm.Inputs.Marks
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaFence
import Proofs.Snapshot.Fp8Gemm.Account

/-! # Arrival and complete-tx events of the paired loader -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {x : Actor} {n i k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "X" => v.run t
local notation "S" => Trace.st X k

theorem armEvent {worker : Load.Worker v win t}
    (hit : worker.At Load.Part.armAt n k) (pos : v.name e = .own t k 0 0) :
    ∃ value, G.ev e = .own t (t,k) 0 (.acc ⟨bytes t.1 (8*(n%8)) 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb 1 49152) (some .ret) value⟩) := by
  obtain ⟨_,p,im,now⟩ := hit
  obtain ⟨_,row,_⟩ := im.credit now.lo now.hi now.live now.pc
  have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
  have atK := List.getElem?_eq_getElem live
  obtain ⟨b,ev⟩ := row.arrive atK (h.barrier layout .here (by omega) (by omega))
    (by decide) (by decide)
  rw [ev] at atK
  exact ⟨b,v.index.own pos atK rfl⟩

theorem armPays {w : Load.Worker v win t} (here : InCluster ℓ u t)
    (hit : w.At Load.Part.armAt n k) (pos : v.name e = .own t k 0 0) :
    Pays v u e t k (bytes t.1 (8*(n%8)) 8) 1 49152 :=
  .own here pos (armEvent hit pos).choose_spec

theorem armWait {w : Load.Worker v win t}
    (hit : w.At Load.Part.armAt n k) (pos : v.name e = .own t k 0 0) :
    ∃ q i, w.At Load.Part.waitAt n i ∧ v.name q = .own t i 1 0 ∧ G.Before q e := by
  obtain ⟨i,lt,wait,hr⟩ := hit.acquired (by intro p; cases p <;> decide)
  obtain ⟨q,stamp,order⟩ := (armPays (u := t.1) rfl hit pos).after lt hr
  exact ⟨q,i,wait,stamp,order⟩

theorem copyEvent {worker : Load.Worker v win t} {side : Fin 2}
    (src : Sender u win (source p d side) t)
    (hit : worker.At (fun x => x.copy R d) n k)
    (pos : v.name e = .unit t k (which p d side) 2) :
    ∃ f value,
      v.name f = .own t k 0 (which p d side) ∧ G.ev f = .own t (t,k) 0 (.issue .bulkMb) ∧
      G.ev e = .unit f (.signal (bytes (ℓ.clusters.cta u (lead p)) (8*(n%8)) 8)
        (.mb 0 (-8192)) value) := by
  have line : ∃ g dst src cs mb cm, program.body[(S).pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true) := by
    obtain ⟨_,z,_,now⟩ := hit
    rw [now.pc]
    exact z.source R d
  obtain ⟨_,_,_,_,_,_,site⟩ := line
  obtain ⟨d',m,q,unit,other,_,sent,whereAt,_,_,_,_,flight,box⟩ := worker.delivery pos site
  obtain rfl := hit.index other
  obtain rfl := separate src.sends sent hit other
  rw [src.atRank,(sends p d side).2] at whereAt
  have eq : q / 2 = p.val := by
    rw [← Option.some.inj whereAt]
    simp only [member]
    omega
  obtain ⟨b,signal⟩ := box.signal
  obtain ⟨g,ix,atG,issue,units⟩ := flight
  obtain ⟨stamp,ev⟩ := units 2 _ signal
  rw [v.index.inj (stamp.trans pos.symm),eq,
    region_eq h (v:=t.1) src.cluster (show p.val*2 < 4 by omega)] at ev
  exact ⟨g,b,atG,issue,ev⟩

end Lachesis.Gemm.Inputs
