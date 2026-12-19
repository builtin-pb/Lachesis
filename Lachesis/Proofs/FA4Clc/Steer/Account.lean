import Proofs.FA4Clc.Steer.Lanes
import Proofs.FA4Clc.Cancellation
import Proofs.Kit.Barriers.Trace.Phases

/-!
# Common control, all phases, and a length bound for every role

Run the independent check to learn the response stream. Prove that
the actual controller follows the resulting itinerary. Keep that
same stream and chart for clients of the memory and progress proofs.
The chart only concerns the specified prefix, including at a stall.
-/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}

def route (v : Fin ℓ.nctas → Stream) (j : Fin ℓ.nctas) :=
  (Work.ofStream (ℓ := ℓ) j (v j)).cuts

def Journey (g : Schedule Cut LocalWord Nat)
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat)
    (h : Blocks description d ℓ "__dynamic_shmem__0" .exit)
    (win : Nat → Nat → Fin 32) (v : Fin ℓ.nctas → Stream) : Prop :=
  ∃ index f,
    Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val) ∧
    Responses G tape (fun t => (description.crew.memberAt (ℓ := ℓ) win t).inp) (.mb 2336) index ∧
    (∀ j, History G index j (v j)) ∧
    Blocks.Follows description g .exit win tape stop (fun t => route (ℓ := ℓ) v t.1) ∧
    h.Complete g win tape G name stop f (fun j => g.expand g.start (route (ℓ := ℓ) v j))

structure Account (g : Schedule Cut LocalWord Nat)
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) : Prop where
  facts : Facts G tape
  loads : LoadedPrefix G tape stop
  length : ∀ t, stop t ≤ bound ℓ d
  delivery : Delivers ℓ G
  placement : g.Placed G
  guarded : Guarded (ℓ := ℓ) G "__dynamic_shmem__0" shared (fun _ => true)
  plan : ∃ h win v, Journey g G name tape stop h win v

variable (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
  (maps : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
  (ha : ℓ.Admits d) (checked : Checked d g) (walk : steering d g)
  (hr : (ℓ.prog d).Runs runs)

include hd block single maps ha checked walk hr

set_option maxHeartbeats 800000 in
theorem account (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (adm : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (facts : Facts G tape) (loads : LoadedPrefix G tape stop)
    (le : ∀ t, stop t ≤ (runs t).length) (reads : CutReads G stop)
    (sends : Includes (runs := runs) G name stop) :
    Account g G name tape stop := by
  obtain ⟨p,ok⟩ := prepared walk
  obtain ⟨win,index,el,R⟩ := facts.reads
  choose v hist using R.history B.events adm
  have h := checked.blocks ℓ block single
  have lane (t) := ok.lane block h ha hr B.events adm loads (le t) el R (hist t.1)
  let cuts := route (ℓ := ℓ) v
  have follows : Blocks.Follows description g .exit win tape stop (fun t => cuts t.1) := by
    refine ⟨le,?_,?_,?_,credited checked.maps maps win⟩
    · intro t
      rw [checked.ready.start]
      exact (Work.legal (Work.ofStream (ℓ := ℓ) t.1 (v t.1))).1
    · intro t
      rw [checked.ready.start]
      exact (Work.legal (Work.ofStream (ℓ := ℓ) t.1 (v t.1))).2
    intro t
    rw [checked.ready.start]
    exact (lane t).1
  obtain ⟨f,all⟩ := h.guided (cuts := cuts) checked.ready checked.opening rfl
    (fun r i w q ne ps => by
      change seed w (32*r+i) q ps = ps
      change q ≠ .boot at ne
      simp [seed,ne]) B adm inj hn sends follows
  have reserved := (checked.confined (spaces hd) block single hr tape hn).1
  have records : Blocks.Recorded (ℓ := ℓ) G "__dynamic_shmem__0" g.mode stop :=
    ⟨by rw [checked.ready.mode]; exact facts.seeds,reads⟩
  obtain ⟨delivery,assigned,protectedWords⟩ := all.placed checked.ready checked.opening hr B adm inj
    (fun _ _ => records) hn reserved (checked.ready.fenced (checked.blocks ℓ block single).unpaired checked.after hr B 0)
  exact ⟨facts,loads,fun t => (lane t).2,delivery,assigned,protectedWords,h,win,v,index,f,el,R,hist,follows,all⟩

#print axioms account
end Lachesis.FA4Clc.Proof
