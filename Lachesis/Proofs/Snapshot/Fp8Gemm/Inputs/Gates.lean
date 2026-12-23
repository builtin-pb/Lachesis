import Proofs.Snapshot.Fp8Gemm.Inputs.Account
import Proofs.Snapshot.Shared.Project.FencedWait

/-! # Acquisitions at the fill and return ends of the protocol -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {x y : Actor} {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

variable {pc : Nat} {op : AsyncOp} {a' : E} {fence : Fence}

/-- A thread's acquiring wait for a word, before a later event of the thread. -/
structure Gate (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32)
    (w : Key) (n : Nat) (t : Thread ℓ) (q i : E) (scope : Scope) : Prop where
  visit : (ledger v u win).Ask w n q
  here : InCluster ℓ u t
  localTo : ℓ.clusters.cta u (rank w.1) = t.1.val
  read : Acquires G t (location ℓ u w) q scope
  prior : G.po q i

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4200000
private theorem lines : (intact 900 901 [] program.body = true ∧ program.body[901]? = some (none,.fence .tcAfter)) ∧
    (intact 900 986 [] program.body = true ∧ program.body[986]? = some (none,.fence (.thread .release .cta))) ∧
    intact 900 987 [] program.body = true ∧ program.body[987]? = some (none,.fence (.restricted (.sharedCta false))) := by
  exact ⟨⟨by by_reduction,by by_reduction⟩,⟨by by_reduction,by by_reduction⟩,by by_reduction,by by_reduction⟩
end

/-- The multiplying thread waits for its slot, then fences: before its multiplies for `tcgen05`, and before the commit for
its CTA and for its CTA's shared memory. -/
theorem consumed {worker : Mma.Worker v win t} (src : Sender u win (lead p) t)
    (hit : worker.At pc (turn s n) k) (pos : v.name e = .unit t k i j)
    (issue : G.ev a' = .own t (t,k) 0 (.issue op)) (late : 901 < pc)
    (kind : fence = .tcAfter ∨ 987 < pc ∧ (fence = .thread .release .cta ∨ fence = .restricted (.sharedCta false))) :
    ∃ q f, Gate v u win (.full p,s) (n+1) t q a' .cta ∧
      (∃ k, G.ev f = .own t (t,k) 0 (.fence fence)) ∧ G.po q f ∧ G.po f a' := by
  obtain ⟨y,low,high,path,site⟩ :
      ∃ y, 900 < y ∧ y < pc ∧ intact 900 y [] program.body ∧ program.body[y]? = some (none,.fence fence) := by
    rcases kind with rfl|⟨after,rfl|rfl⟩
    · exact ⟨901,by decide,late,lines.1⟩
    · exact ⟨986,by decide,by omega,lines.2.1⟩
    exact ⟨987,by decide,after,lines.2.2⟩
  obtain ⟨b,lt,wait⟩ := hit.image.acquisition.earlier rfl ⟨hit.lo,hit.hi⟩ hit.live
    (by rw [hit.pc]; omega)
  have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
  obtain ⟨q,g,z,atQ,read,sync,afterWait,prior⟩ :=
    v.index.fencedWait (v.index.heldUnit (v.run t) pos) live issue (v.start t) lt wait.pc
      (hit.image.query wait).2 (h.barrier layout .here (by omega) (by omega))
      low (by rw [hit.pc]; exact high) path site
  have loc := home src.cluster src.atRank h
  refine ⟨q,g,⟨Asked.full worker src.cluster src.atRank ⟨wait,hit.bound⟩ atQ,src.cluster,
    loc,?_,v.index.part.events.po_trans afterWait prior⟩,⟨_,sync⟩,afterWait,prior⟩
  simpa only [location,rank,offset,loc,Nat.zero_add,stage] using read

theorem reacquired {worker : Load.Worker v win t} (src : Sender u win r t)
    (hit : worker.At (fun x => x.copy R d) (turn s n) k) (pos : v.name e = .unit t k i j)
    (issue : G.ev a' = .own t (t,k) 0 (.issue op)) :
    ∃ q, Gate v u win (.empty r,s) n t q a' .cluster := by
  obtain ⟨bound,y,im,now⟩ := hit
  obtain ⟨b,earlier,wait⟩ := im.acquisition.earlier rfl ⟨now.lo,now.hi⟩ now.live
    (by rw [now.pc]; exact lt_trans (by cases y <;> decide) (y.copy_within R d).1)
  have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
  obtain ⟨q,bit,x,atQ,read⟩ := v.index.returned (v.index.heldUnit (v.run t) pos) live earlier
    (im.query wait.lo wait.hi wait.live wait.pc).2 (h.barrier layout .here (by omega) (by omega))
  have loc := home src.cluster src.atRank h
  refine ⟨q,Asked.empty worker src.cluster src.atRank ⟨bound,y,im,wait⟩ atQ,src.cluster,
    loc,⟨b,bit,x,?_⟩,v.index.part.events.order read issue (.inl earlier)⟩
  simpa only [location,rank,offset,loc,stage] using read

end Lachesis.Gemm.Inputs
