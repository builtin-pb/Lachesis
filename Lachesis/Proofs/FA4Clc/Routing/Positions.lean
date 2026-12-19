import Proofs.FA4Clc.Routing.Alignment

/-!
# The contacts of a lane in execution order

A profile needs only to classify the directions at each decoded position.
The lane observation fixes the phases, including when execution has
stopped before the end of its assigned tiles.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox
open FA4 (Thread Point Profile)

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {h : Blocks description d ℓ "__dynamic_shmem__0" .exit}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Stream}
  {f : Profile ℓ runs} {label : Thread ℓ → Point → FA4.Site → Prop}
  {rows : Thread ℓ → List (Point × Moment LocalWord)}

/-- Each row names its contacts in order. Only sites queried by the
data proof need their opcode and absolute phase recovered. -/
theorem from_rows (path : Journey g G name tape (fun t => (runs t).length) h win v)
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (checked : Checked d g) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (live : ∀ t, ((tape t).st (runs t).length).fault = false) (placed : PlacedLoads tape)
    (phase : ∀ t, (rows t).map Prod.snd = predicted (ℓ := ℓ) g win v t)
    (ordered : ∀ t, (keys (rows t)).Pairwise earlier)
    (prior : ∀ {t p y}, (p,y) ∈ keys (rows t) → f.Prior d t p)
    (used : ∀ {t n mask i}, n < (runs t).length →
      d.body[((tape t).st n).pc]? = some (mask,i) → ∀ y,
      (f.pos t n,y) ∈ keys (rows t) ↔ y ∈ directions i)
    (contains : ∀ {t p s m}, label t p s → m ∈ stamps s → (p,m) ∈ rows t)
    (source : ∀ {t p s n}, label t p s → f.pos t n = p →
      n < (runs t).length → named d ((tape t).st n).pc s) :
    Handoffs f label G := by
  obtain ⟨r,hf,_,marks,blocks⟩ := projections path hd block single checked hr he adm inj hn live
  have seen {t n} (hit : n < (runs t).length) (y : Direction) :
      (f.pos t n,y) ∈ keys (rows t) ↔ ∃ z, (n,z) ∈ actual tape win t ∧ direction z = y := by
    obtain ⟨_,mask,i,line,_⟩ := Warp.stepFacts ((tape t).step (List.getElem?_eq_getElem hit))
    exact (used hit line y).trans (at_step path hd live hit line y).symm
  refine handoffs path hd block single checked hr he adm inj hn live placed ?_
  refine coordinates phase ordered ?_ contains ?_ source
  · intro t
    obtain ⟨_,B⟩ := blocks t.1
    obtain ⟨ha,hi⟩ := h.bounds t
    have obs := B.reads.lane ha hi
    change Observed (r.marks (h.thread t.1 (t.2.val/32) (t.2.val%32))) _ at obs
    rw [B.thread t rfl,marks] at obs
    have bound {n z} (hm : (n,z) ∈ actual tape win t) : n < (runs t).length := by
      rw [← marks] at hm
      exact (Report.mem.mp hm).1.trans_le (hf.bound t)
    refine aligned (ordered t) obs bound ?_ (fun hm => prior hm) ?_
    · intro n z hm
      exact (seen (bound hm) _).mpr ⟨z,hm,rfl⟩
    rintro p y mem ⟨n,hit,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (seen hit y).mp mem
    exact List.mem_map.mpr ⟨(n,z),hz,rfl⟩
  intro t p s w m n hl hs hit hp
  apply (seen hit .wait).mp
  rw [hp]
  have mem : (p,⟨localize w,.wait,m⟩) ∈ rows t := by
    apply contains hl
    rw [stamps,hs]
    exact List.mem_append_right _ List.mem_cons_self
  exact List.mem_map.mpr ⟨_,mem,rfl⟩

end Lachesis.FA4Clc.Proof.Routing
