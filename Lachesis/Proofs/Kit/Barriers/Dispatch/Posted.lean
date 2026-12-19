import Proofs.Kit.Barriers.Dispatch.Handshake
import Proofs.Kit.Barriers.Dispatch.Agreement

/-! # The issue, write and completion of one cancellation request -/

namespace Lachesis.Flow.Barriers.Mailbox.Ledger

open Front Prog Exec.Protocol

variable {E : Type} {ℓ : KLaunch} {d : KDecoded} {m : Monitor} {v : String} {base : Nat}
  {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {j : Fin ℓ.nctas} {n M : Nat}
  {L : Ledger m ℓ v base issued}

structure Posted (L : Ledger m ℓ v base issued)
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc) (j : Fin ℓ.nctas) (n : Nat) where
  lane : Fin ℓ.nthreads
  index : Nat
  lt : index < (issued (j,lane)).length
  act : L.act (j,lane) index = .send
  count : Turns.count (L.act (j,lane)) index = n
  issue : E
  w : E
  a : E
  resp : Nat
  z : Val
  atW : name w = .unit (j,lane) index 0 0
  atA : name a = .unit (j,lane) index 0 1
  event : G.ev issue = .own (j,lane) ((j,lane),index) 0 (.issue (.tryCancel resp))
  write : G.ev w = .unit issue ⟨span v j (m.box-base) 16,.write .weak resp⟩
  signal : G.ev a = .unit issue (.signal (LocalWord.fp v j (.mb (m.full-base))) (.mb 0 (-16)) z)
  valid : resp < 2^128 ∧ (resp.testBit clcSuccess → Inside ℓ.grid (position resp))

theorem Posted.send (P : L.Posted G name j n) : L.send name j n P.a :=
  ⟨P.lane,P.index,P.lt,P.act,P.count,P.atA⟩

variable
  (he : (ℓ.prog d).Executes issued G) (adm : G.Admitted)
  (inj : Function.Injective name)
  (onto : ∀ k, ((ℓ.prog d).evAt issued k).isSome → ∃ e, name e = k)
  (hn : ∀ e, (ℓ.prog d).evAt issued (name e) = some ((G.ev e).mapE name))
  (H : Handshake G M (L.ack name j) (L.send name j) (L.wait name j true) (L.wait name j false))

include inj onto hn in
theorem posted (L : Ledger m ℓ v base issued) (hs : (ℓ.prog d).Scheduled issued)
    {l : Fin ℓ.nthreads} {i} (lt : i < (issued (j,l)).length)
    (act : L.act (j,l) i = .send) (count : Turns.count (L.act (j,l)) i = n) :
    ∃ P : L.Posted G name j n, name P.w = .unit (j,l) i 0 0 ∧ name P.a = .unit (j,l) i 0 1 := by
  have spec := L.record (List.getElem?_eq_getElem lt)
  rw [act,Monitor.Record] at spec
  obtain ⟨r,z,eq⟩ := spec
  have record := (List.getElem?_eq_getElem lt).trans (congrArg some eq)
  have atI : ownAt issued (j,l) i 0 0 = some (.issue (.tryCancel r)) := by rw [ownAt,record]; rfl
  obtain ⟨u,nu⟩ := onto (.own (j,l) i 0 0) (by simp [evAt,atI])
  obtain ⟨w,a,nw,na,wr,sig,_⟩ := request_pair inj (fun _ _ => onto _) hn record nu
  refine ⟨⟨l,i,lt,act,count,u,w,a,r,z,nw,na,ev_own hn nu atI,wr,sig,?_⟩,nw,na⟩
  have ok : (clcAnswer (ℓ.clusters) r).isSome := hs.1 _ _ _ _ atI
  constructor
  · by_contra! le
    simp only [clcAnswer,ite_eq_left le] at ok
    contradiction
  intro yes
  obtain ⟨answer,ans⟩ := Option.isSome_iff_exists.mp ok
  cases answer with
  | none => exact (no_cancel yes ans).elim
  | some c => exact (answer_inside ans).1

include inj H in
theorem Posted.unique {r} (P : L.Posted G name j n) (Q : L.Posted G name j r)
    (lt : n < M) (eq : n = r) : P.w = Q.w := by
  subst r
  have names := P.atA.symm.trans ((congrArg name (H.send_unique lt P.send Q.send)).trans Q.atA)
  obtain ⟨t,i,_,_⟩ := Name.unit.inj names
  exact inj (by rw [P.atW,Q.atW,t,i])

theorem payload (L : Ledger m ℓ v base issued) (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc) :
    ∃ pay : Fin ℓ.nctas → Nat → Nat,
      (∀ j n, (pay j n).testBit clcSuccess → Inside ℓ.grid (position (pay j n))) ∧
      ∀ j n, Nonempty (L.Posted G name j n) → ∃ P : L.Posted G name j n, pay j n = P.resp := by
  have per (j n) : ∃ r : Nat, (r.testBit clcSuccess → Inside ℓ.grid (position r)) ∧
      (Nonempty (L.Posted G name j n) → ∃ P : L.Posted G name j n, r = P.resp) := by
    by_cases h : Nonempty (L.Posted G name j n)
    · obtain ⟨P⟩ := h
      exact ⟨P.resp,P.valid.2,fun _ => ⟨P,rfl⟩⟩
    exact ⟨0,by simp,fun ex => (h ex).elim⟩
  choose pay inside same using per
  exact ⟨pay,inside,same⟩

end Lachesis.Flow.Barriers.Mailbox.Ledger
