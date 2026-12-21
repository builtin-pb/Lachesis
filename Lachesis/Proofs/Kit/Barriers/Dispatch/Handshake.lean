import Proofs.Kit.Barriers.Dispatch.Ledger
import Proofs.Kit.Barriers.Dispatch.Credits
import Proofs.Kit.Protocol.Count

/-!
# Recover the mailbox handshake from issued events

Both parity words follow the same turn counter on each lane. Relate each
acquire to its predecessor by program order. A send's empty wait precedes
the issue, which in turn precedes the unit's signal.
-/

namespace Lachesis.Flow.Barriers.Mailbox.Ledger

open Front Prog Exec.Protocol

variable {E : Type} {ℓ : KLaunch} {d : KDecoded} {m : Monitor} {v : String} {base : Nat}
  {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  (L : Ledger m ℓ v base issued)
  {j : Fin ℓ.nctas} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i n : Nat} {f : Bool} {q : E}

theorem wait_record (hi : i < (issued t).length) (act : L.act t i = .wait f)
    (level : Turns.count (L.act t) i + f.toNat = n) :
    ∃ z, ownAt issued t i 1 0 = some (.acc
      ⟨LocalWord.fp v t.1 (.mb ((if f then m.full else m.empty)-base)),
        .read (.strong .acquire .cta) (.wait (.parity (n % 2 == 0))) z⟩) := by
  have bit : (if f then (L.cursor t i).odd else !(L.cursor t i).odd) = (n % 2 == 0) := by
    have odd := (L.turns t).odd hi.le
    cases f <;> cases h : (L.cursor t i).odd <;> simp [h] at level odd ⊢ <;> omega
  have spec := L.record (List.getElem?_eq_getElem hi)
  rw [act,Monitor.Record] at spec
  obtain ⟨_,z,h⟩ := spec
  exact ⟨z,by rw [ownAt,List.getElem?_eq_getElem hi,h,← bit]; rfl⟩

private theorem sender (hi : i < (issued t).length) (sent : L.act t i = .send) :
    t.2.val/32 = m.sender ∧ ((L.cursor t i).late = false → L.won t) := by
  have ok := ((L.turns t).step i hi).1
  simp only [sent,Monitor.permits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1,fun early => ok.1.2.resolve_right (by simp [early])⟩

section
variable (he : (ℓ.prog d).Executes issued G) (adm : G.Admitted)
  (onto : ∀ n, ((ℓ.prog d).evAt issued n).isSome → ∃ e, name e = n)
  (hn : ∀ e, (ℓ.prog d).evAt issued (name e) = some ((G.ev e).mapE name))
include hn

include onto in
theorem wait_event (hi : i < (issued t).length) (act : L.act t i = .wait f)
    (level : Turns.count (L.act t) i + f.toNat = n) :
    ∃ e, L.wait name t.1 f n e ∧ name e = .own t i 1 0 ∧ ∃ op, G.ev e = .own t (t,i) 1 op := by
  obtain ⟨_,hit⟩ := L.wait_record hi act level
  obtain ⟨e,nm⟩ := onto (.own t i 1 0) (by simp [evAt,hit])
  exact ⟨e,⟨t.2,i,hi,act,level,nm⟩,nm,_,ev_own hn nm hit⟩

include onto in
theorem prior_empty (hi : i < (issued t).length) (sent : L.act t i = .send)
    (le : n ≤ Turns.count (L.act t) i) :
    ∃ k < i, L.act t k = .wait false ∧ Turns.count (L.act t) k = n ∧
      ∃ e, L.wait name t.1 false n e ∧ name e = .own t k 1 0 ∧ ∃ op, G.ev e = .own t (t,k) 1 op := by
  obtain ⟨k,hk,act,eq⟩ := (L.turns t).prior_empty (L.sender hi sent).1 hi
    (le.lt_or_eq.imp_right fun h => ⟨h,sent⟩)
  exact ⟨k,hk,act,eq,L.wait_event onto hn (hk.trans hi) act eq⟩

include he

private theorem position (ret : L.wait name j f n q) :
    G.fp q = LocalWord.fp v j (.mb ((if f then m.full else m.empty)-base)) ∧
      G.ctaOf q = j.val ∧ Acquire G q (.parity (n % 2 == 0)) := by
  obtain ⟨l,i,hi,act,level,atQ⟩ := ret
  obtain ⟨_,hit⟩ := L.wait_record hi act level
  have ev := ev_own hn atQ hit
  exact ⟨by rw [Exec.fp,ev]; rfl,he.own_cta ev,_,_,_,_,_,_,ev⟩

include onto in
private theorem previous_wait (ret : L.wait name j f (n+2) q) :
    ∃ r, L.wait name j f (n+1) r ∧ G.BasePath r q := by
  obtain ⟨l,i,hi,act,level,atQ⟩ := ret
  obtain ⟨k,hk,prev,eq⟩ : ∃ k < i, L.act (j,l) k = .wait f ∧
      Turns.count (L.act (j,l)) k + f.toNat = n+1 := by
    cases f
    · have role : l.val/32 = m.sender := by
        have ok := ((L.turns (j,l)).step i hi).1
        simp only [act,Monitor.permits,Bool.and_eq_true,beq_iff_eq] at ok
        exact ok.1
      exact (L.turns (j,l)).prior_empty (j := n+1) role hi
        (.inl (by simp only [Bool.toNat_false,Nat.add_zero] at level; omega))
    simp only [Bool.toNat_true] at level ⊢
    obtain ⟨k,hk,prev,eq⟩ := Turns.prior (a := L.act (j,l)) (i := i) (j := n) (by omega)
    exact ⟨k,hk,prev,congrArg Nat.succ eq⟩
  obtain ⟨r,wr,atR,_⟩ := L.wait_event onto hn (hk.trans hi) prev eq
  obtain ⟨_,hr⟩ := L.wait_record (hk.trans hi) prev eq
  obtain ⟨_,hq⟩ := L.wait_record hi act level
  have er := ev_own hn atR hr
  have eq' := ev_own hn atQ hq
  exact ⟨r,wr,(he.access_order er eq' (.inl hk)).base⟩

include adm in
private theorem before_action {a k op} (ret : L.wait name t.1 f n q)
    (ev : G.ev q = .own t (t,k) 1 op) (lt : k < i) (atA : name a = .own t i 0 0) :
    G.Before q a := by
  have hit := hn a
  rw [atA,evAt] at hit
  obtain ⟨_,atI,_⟩ := Option.map_eq_some_iff.mp hit
  have po := he.upTo.order ev (ev_own hn atA atI) (.inl lt)
  have held := (L.position he hn ret).2.2.returns adm
  exact .single (.inl (.inl ⟨.inl held.blocks,po,.inl held.acq⟩))

end

theorem handshake (j : Fin ℓ.nctas) (he : (ℓ.prog d).Executes issued G) (adm : G.Admitted)
    (inj : Function.Injective name)
    (onto : ∀ n, ((ℓ.prog d).evAt issued n).isSome → ∃ e, name e = n)
    (hn : ∀ e, (ℓ.prog d).evAt issued (name e) = some ((G.ev e).mapE name))
    {M} (unique : L.UniqueThrough M)
    (counters :
      (∃ inv, Counter G (LocalWord.fp v j (.mb (m.full-base))) j.val 1 (fun e => ∃ i, L.send name j i e) inv) ∧
      (∃ inv, Counter G (LocalWord.fp v j (.mb (m.empty-base))) j.val ℓ.nthreads
        (fun e => ∃ l i, L.ack name j l i e) inv)) :
    Handshake G M (L.ack name j) (L.send name j) (L.wait name j true) (L.wait name j false) := by
  obtain ⟨⟨_,full⟩,⟨_,empty⟩⟩ := counters
  constructor
  · rintro l n a b ⟨i,hi,ai,ci,na⟩ ⟨k,hk,ak,ck,nb⟩
    obtain rfl := (L.turns (j,l)).ack_unique hi hk ai ak (ci.trans ck.symm)
    exact inj (na.trans nb.symm)
  · rintro n a b bound ⟨l,i,hi,ai,ci,na⟩ ⟨u,k,hk,ak,ck,nb⟩
    obtain ⟨ri,wi⟩ := L.sender hi ai
    obtain ⟨rk,wk⟩ := L.sender hk ak
    have eq : l = u := congrArg Prod.snd (L.one (t := (j,l)) (u := (j,u)) rfl (ri.trans rk.symm)
      (wi (unique _ _ ri hi (ci.trans_lt bound))) (wk (unique _ _ rk hk (ck.trans_lt bound))))
    subst u
    obtain rfl := (L.turns (j,l)).send_unique hi hk ai ak (ci.trans ck.symm)
    exact inj (na.trans nb.symm)
  · rintro l n a ⟨i,hi,_,ci,atA⟩ p le pos
    obtain ⟨k,hk,act,eq⟩ := Turns.prior (a := L.act (j,l)) (i := i) (j := p-1) (by omega)
    have level : Turns.count (L.act (j,l)) k + true.toNat = p := by simp only [Bool.toNat_true]; omega
    obtain ⟨q,ret,_,_,ev⟩ := L.wait_event onto hn (hk.trans hi) act level
    exact ⟨q,ret,L.before_action he adm hn ret ev hk atA⟩
  · rintro n a ⟨l,i,hi,sent,ci,atA⟩ p le _
    obtain ⟨k,hk,_,_,q,ret,_,_,ev⟩ := L.prior_empty onto hn hi sent (le.trans_eq ci.symm)
    have hit := hn a
    rw [atA,evAt] at hit
    obtain ⟨_,record,look⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,atU,_⟩ := Option.map_eq_some_iff.mp look
    obtain ⟨issuer,_,unit,atI,_⟩ := unit_ev hn atA record atU
    have prior := L.before_action he adm hn ret ev hk atI
    exact ⟨q,ret,prior.trans (.single (.inl (.inr (.inl (by rw [Exec.issueOf,unit])))))⟩
  · intro n q ret
    rw [Fintype.card_fin]
    exact empty.acquired adm (wait := L.wait name j false) (fun h => L.position he hn h)
      (fun h => L.previous_wait he onto hn h) ret
  · intro n q ret
    simpa only [one_mul] using full.acquired adm (wait := L.wait name j true) (fun h => L.position he hn h)
      (fun h => L.previous_wait he onto hn h) ret

#print axioms handshake

end Lachesis.Flow.Barriers.Mailbox.Ledger
