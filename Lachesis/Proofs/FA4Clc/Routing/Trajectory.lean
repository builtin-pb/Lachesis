import Proofs.FA4Clc.Steer.Account
import Proofs.FA4Clc.Routing.Delivery

/-!
# From the selected response history to the local phase lists

Use the actual stream of the account. Every block contributes one script
for that stream, and the report used to discharge its rules is the one
whose marks are read directly from the lane's instruction tape.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox
open FA4 (Thread)

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {h : Blocks description d ℓ "__dynamic_shmem__0" .exit}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Stream}

def actual (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (win : Nat → Nat → Fin 32) (t : Thread ℓ) :=
  contacts (tape t) (description.crew.memberAt (ℓ := ℓ) win t).inp 0 (runs t).length

def predicted (g : Schedule Cut LocalWord Nat) (win : Nat → Nat → Fin 32)
    (v : Fin ℓ.nctas → Stream) (t : Thread ℓ) :=
  times g (g.expand g.start (route (ℓ := ℓ) v t.1))
    t.2 (elected (Blocks.wins (ℓ := ℓ) win t.1) t.2)

theorem projections (path : Journey g G name tape (fun t => (runs t).length) h win v)
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (checked : Checked d g) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (live : ∀ t, ((tape t).st (runs t).length).fault = false) :
    ∃ r : Report (Thread ℓ) Loc, r.Valid runs name G ∧ r.limit = (fun t => (runs t).length) ∧
      (∀ t, r.marks t = actual tape win t) ∧
      ∀ j, ∃ T, AtBlock j runs G name r (h.thread j) (Blocks.wins (ℓ := ℓ) win j)
        g (g.expand g.start (route (ℓ := ℓ) v j)) T := by
  obtain ⟨_,r,_,_,_,_,account⟩ := path
  have B := Exec.Protocol.Prefix.full he
  have reserved := (checked.confined (spaces hd) block single hr tape hn).1
  have fence := checked.ready.fenced h.unpaired checked.after hr B 0
  obtain ⟨paths,reads,_,_,all⟩ := account
  obtain ⟨_,ok⟩ := checked.ready.phases
  obtain ⟨tr,label⟩ := g.scripts checked.ready.valid ok paths
  have sel := all tr label
  obtain ⟨_,hf,limit,_,_,marks,_⟩ := id sel
  refine ⟨r,hf,limit,?_,?_⟩
  · intro t
    simpa [actual,untilLive,live t] using marks t
  intro j
  have idx := checked.ready.indexed (paths j) (label j) (tr j).checked (reads j).winner
  have th (t : Thread ℓ) (e : t.1 = j) : h.thread j (t.2.val/32) (t.2.val%32) = t :=
    Prod.ext e.symm (Fin.ext (by simp only [Blocks.thread,Nat.div_add_mod,Nat.mod_eq_of_lt t.2.isLt]))
  have pj := sel.projects (sel.whole B inj hn checked.opening) hr B adm inj hn checked.opening reserved fence j
  rw [Blocks.marks_all,label] at pj
  exact ⟨(tr j).trace,th,reads j,idx,pj⟩

end Lachesis.FA4Clc.Proof.Routing
