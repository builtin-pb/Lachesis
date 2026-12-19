import Proofs.FA4Clc.Routing.Index
import Proofs.FA4Clc.Routing.Checked
import Proofs.FA4Clc.Routing.Positions

/-!
# Data hand-offs for one stream

The control proof locates synchronization instructions in a lane and
shows which ones it must reach before a later step. The generated graph
gives their words and phases. The actual profile can stop before a later
key, a later response or the drain.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox
open FA4 (Thread Point Profile)
open FA4.Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {h : Blocks description d ℓ "__dynamic_shmem__0" .exit}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Stream}
  {f : Profile ℓ runs} {w : Work ℓ} {t : Thread ℓ} {p : Point} {s : FA4.Site}

theorem Handoffs.restrict {A B : Thread ℓ → Point → FA4.Site → Prop}
    (h : Handoffs f A G) (sub : ∀ {t p s}, B t p s → A t p s) :
    Handoffs f B G := by
  constructor
  intro t t' p p' s s' b j m seat l r hit same l' r' lt
  exact h.hand (sub l) r hit same (sub l') r' lt

private theorem bounds (block : ℓ.block = (512,1,1)) (t : Thread ℓ) : t.2.val < 512 :=
  Nat.lt_of_lt_of_eq t.2.isLt (by simp [KLaunch.nthreads,block,PTX.vol])

theorem Site.instruction (hl : Site w f t p s)
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (checked : Checked d g) :
    named d p.pc s :=
  (indexed_site (verified hd checked).2 (bounds block t) hl.2.1 hl.2.2).1

theorem Site.commit {a m : Nat} {e : E} (hl : Site w f t p (.commit a m))
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (checked : Checked d g)
    (events : (ℓ.prog d).ExecutesUpTo runs G)
    (pc : ∀ {t n}, n < (runs t).length → (f.pos t n).pc = ((tape t).st n).pc)
    (hp : At f G t p 0 e) : G.asyncOp e = some .commit := by
  refine Routing.commit (tape := tape) (a := a) (m := m) events ?_ hp
  intro n pos hn
  rw [← pc hn,pos]
  exact hl.instruction hd block checked

theorem protocol (path : Journey g G name tape (fun t => (runs t).length) h win v)
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (checked : Checked d g) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (live : ∀ t, ((tape t).st (runs t).length).fault = false) (placed : PlacedLoads tape)
    (wins : ∀ t, f.wins t = elected (Blocks.wins (ℓ := ℓ) win t.1) t.2)
    (pc : ∀ {t n}, n < (runs t).length → (f.pos t n).pc = ((tape t).st n).pc)
    (prior : ∀ {t : Thread ℓ} {p}, marked (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (f.wins t) p → f.Prior d t p)
    (used : ∀ {t n mask i}, n < (runs t).length →
      d.body[((tape t).st n).pc]? = some (mask,i) → directions i ≠ [] →
      marked (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (f.wins t) (f.pos t n))
    (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) :
    Handoffs f (Site w f) G := by
  obtain ⟨balanced,ok⟩ := verified hd checked
  let work (t : Thread ℓ) := Work.ofStream (ℓ := ℓ) t.1 (v t.1)
  let data (t : Thread ℓ) := indexed d g (work t) t.2 (f.wins t)
  refine from_rows (rows := data) path hd block single checked hr he adm inj hn live placed ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    unfold data
    rw [indexed_time ok (bounds block t),wins]
    exact (at_turns checked balanced win v t).symm
  · intro t
    exact indexed_order ok (bounds block t) (work t) (f.wins t)
  · intro t p y mem
    exact prior ((indexed_keys ok (bounds block t)).mp mem).1
  · intro t n mask i hit line y
    change (f.pos t n,y) ∈ keys (indexed d g (work t) t.2 (f.wins t)) ↔ _
    rw [indexed_keys ok (bounds block t)]
    simp only [accesses,List.getElem?_toArray,pc hit,line,Option.map_some,Option.getD_some]
    refine ⟨And.right,fun hy => ⟨used hit line ?_,hy⟩⟩
    intro eq
    rw [eq] at hy
    exact List.not_mem_nil hy
  · intro t p s m hl hm
    have atHome : work t = w := by unfold work; rw [hl.1]; exact home.symm
    unfold data
    rw [atHome]
    exact (indexed_site ok (bounds block t) hl.2.1 hl.2.2).2 m hm
  intro t p s n hl pos hit
  rw [← pc hit,pos]
  exact hl.instruction hd block checked

#print axioms protocol

end Lachesis.FA4Clc.Proof.Routing
