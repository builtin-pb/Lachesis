import Proofs.Kit.Barriers.Dispatch.Ordering
import Proofs.Kit.Barriers.Dispatch.Writes

/-! # Recover response registers up to a bound on the sender

Only sends before the bound need to be single. Later writes are
ordered after the read by the reader's own acknowledgment. -/

namespace Lachesis.Flow.Barriers.Mailbox.Ledger

open Front Prog Exec.Protocol

variable {E : Type} {ℓ : KLaunch} {d : KDecoded} {m : Monitor} {v : String} {base : Nat}
  {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {j : Fin ℓ.nctas} {n M : Nat}
  {L : Ledger m ℓ v base issued}

open Walk

variable {Q : Type} {s : Description Q} {finish : Q} {box : Mailbox}
  {win : Nat → Nat → Fin 32}
  {input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {unused : LocalWord}

theorem responses (L : Ledger m ℓ v base issued) (block : Blocks s d ℓ v finish)
    (width : 0 < ℓ.nthreads) (offset : m.box-base = box.offset)
    (full : ∀ t, m.full = (input t).base + box.full)
    (src : ∀ t, (input t).source = requestSources (.mb box.full) unused)
    (baseEq : ∀ t, (s.crew.memberAt (ℓ := ℓ) win t).inp.base = (input t).base)
    (scan : ∀ t, box.Scanned (input t).base (tape t))
    (steps : ∀ t, ∀ {i r}, (runs t)[i]? = some r → Monitor.Label m ((ℓ.prog d).env t)
      ((tape t).st i) r ((tape t).st (i+1)) (L.cursor t i) (L.act t i))
    (clear : ∀ t, runs t ≠ issued t → (L.cursor t (runs t).length).stage ≠ .due)
    (sub : ∀ t, runs t <+: issued t)
    (he : (ℓ.prog d).Executes issued G) (hs : (ℓ.prog d).Scheduled issued)
    (adm : G.Admitted) (unique : L.UniqueThrough M) :
    ∃ pay : Fin ℓ.nctas → Nat → Nat,
      (∀ j n, (pay j n).testBit clcSuccess → Inside ℓ.grid (position (pay j n))) ∧
      ∀ {t i}, i < (runs t).length → observations tape input box.full t i ≤ M →
        ReplyAt (tape t) (input t) (.mb box.full) (pay t.1) i := by
  obtain ⟨name,inj,onto,hn,_⟩ := id he
  obtain ⟨pay,inside,same⟩ := L.payload G name
  refine ⟨pay,inside,?_⟩
  rintro ⟨j,lane⟩ i len limit l h a line
  let t := (j,lane)
  have H := L.handshake j he adm inj onto hn unique (L.counters j he inj hn width)
  obtain ⟨k,rfl,wait⟩ := Monitor.wait_before (x := tape t) (steps t) L.separate.1 (full t) (scan t) len line
  let r := Turns.count (L.act t) k
  have eq : acquires (tape t) (input t) (.mb box.full) (k+1) = r+1 := by
    rw [← Monitor.count_eq (x := tape t) (steps t) L.separate.1 (full t) (src t) len.le]
    exact Turns.count_wait wait
  change acquires (tape t) (input t) (.mb box.full) (k+1) ≤ M at limit
  rw [eq] at limit
  have prior := (Nat.lt_of_succ_lt len).trans_le (sub t).length_le
  obtain ⟨q,ret,_⟩ := L.wait_event (n := r+1) onto hn prior wait rfl
  let _ : Nonempty (Fin ℓ.nthreads) := ⟨lane⟩
  obtain ⟨_,⟨_,_,lt,act,count,_⟩,_⟩ := H.sends adm ret limit r (Nat.lt_succ_self _)
  obtain ⟨post,_⟩ := L.posted inj onto hn hs lt act count
  obtain ⟨P,response⟩ := same j r ⟨post⟩
  have load := P.write
  rw [offset] at load
  have checked := scan t
  rw [← baseEq] at checked
  have tr : turn (tape t) (input t) (.mb box.full) (k+1) = r := by
    rw [turn_eq _ _ len,eq,Nat.add_sub_cancel]
  dsimp only
  rw [tr,response]
  refine halves block checked (sub t) he adm len line load P.valid.1 ?_
  intro y b c ev
  constructor
  · have path := P.release he adm onto hn H limit prior wait rfl ev (Nat.lt_succ_self _)
      (by rw [Exec.tcgen05,ev])
    exact P.forward (by intro e; cases (e ▸ P.write : G.ev y = _).symm.trans ev) (by simp [Exec.proxy,ev])
      (fun same => .inl (same.trans (by rw [Exec.proxy,ev]))) ⟨_,_,.refl,.refl,.single path⟩
  intro e p wr ni hit mem ne
  rw [← offset] at mem
  obtain ⟨u,i,hi,act,nm⟩ := L.writer j he hn wr ni hit mem
  let z := Turns.count (L.act (j,u)) i
  obtain ⟨B,atB,_⟩ := L.posted (n := z) inj onto hn hs hi act rfl
  obtain rfl := inj (nm.trans atB.symm)
  rcases lt_trichotomy z r with lt|eq|gt
  · exact .inl (B.earlier he adm onto hn H P lt (lt.trans_le (Nat.le_of_lt limit)) ne)
  · exact (ne (P.unique inj H B limit eq.symm).symm).elim
  exact .inr (B.later he adm onto hn H (sub t) (scan t) (steps t) (clear t)
    wait (show Turns.count (L.act t) k = r from rfl) len line gt limit ev)

#print axioms responses
end Lachesis.Flow.Barriers.Mailbox.Ledger
