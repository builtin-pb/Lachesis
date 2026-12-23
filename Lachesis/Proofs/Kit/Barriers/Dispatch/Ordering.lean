import Proofs.Kit.Barriers.Dispatch.Posted
import Proofs.Kit.Barriers.Dispatch.Positions
import Proofs.Kit.Barriers.Exchange.Transfer

/-! # The causal interval containing a response read

A full wait orders its send before each reader and before a later
request by the sending lane. For the other end, the reader's own
acknowledgment follows its proxy fence. It precedes the empty wait
needed by every later request, including a request after a failure. -/

namespace Lachesis.Flow.Barriers.Mailbox.Ledger

open Front Prog Exec.Protocol

variable {E : Type} {ℓ : KLaunch} {d : KDecoded} {m : Monitor} {v : String} {base : Nat}
  {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {j : Fin ℓ.nctas} {n M : Nat}
  {L : Ledger m ℓ v base issued}
  (he : (ℓ.prog d).Executes issued G) (adm : G.Admitted)
  (inj : Function.Injective name)
  (onto : ∀ k, ((ℓ.prog d).evAt issued k).isSome → ∃ e, name e = k)
  (hn : ∀ e, (ℓ.prog d).evAt issued (name e) = some ((G.ev e).mapE name))
  (H : Handshake G M (L.ack name j) (L.send name j) (L.wait name j true) (L.wait name j false))

theorem Posted.edge (P : L.Posted G name j n) : G.IssueEdge P.issue P.w :=
  ⟨Exec.obj_unit P.write,by rw [Exec.issueOf,P.write]⟩

/-- A response write is in no tensormap proxy. -/
theorem Posted.proxy_ne (P : L.Posted G name j n) : G.proxy P.w ≠ .tensormap :=
  Exec.Writes.proxy_ne (by simp [Exec.Writes,Exec.acc?,P.write,Op.writes])

include he in
/-- A response write is in the asynchronous proxy: its bytes are shared. -/
theorem Posted.async (P : L.Posted G name j n) : G.proxy P.w = .async := by
  obtain ⟨_,_,_,_,_,_,_,sp,_⟩ := he
  refine Exec.proxy_async P.write rfl (by rw [Exec.asyncOp,P.event]) rfl fun l hl => ?_
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rw [sp]; exact (by decide : Space.shared ≠ .tmem)

include he in
/-- A response write's completion forwards it to a generic access, and to an asynchronous one in its CTA. -/
theorem Posted.forward (P : L.Posted G name j n) {y : E} (ne : P.w ≠ y)
    (hy : G.proxy y = .generic ∨ G.proxy y = .async ∧ G.ctaOf P.w = G.ctaOf y)
    (via : G.BasePath P.a y) : G.Cause P.w y := by
  have signal : G.obj P.a := Exec.obj_unit P.signal
  have comp : G.CompletedBy P.w P.a :=
    ⟨P.edge.1,.inl ⟨⟨_,P.edge.2,by rw [Exec.issueOf,P.signal]⟩,signal⟩⟩
  have bulk : G.IsBulk P.w := ⟨_,P.edge.2,by rw [Exec.asyncOp,P.event]; rfl⟩
  refine Exec.Forwards.cross (T := (· = y)) comp.reach ?_ rfl ne via
  rintro _ rfl
  exact hy.symm.imp (fun h => ⟨(P.async he).trans h.1.symm,h.2⟩) fun h =>
    ⟨.inr (.inr (.inr ⟨P.async he,bulk,comp,fun _ _ _ _ e => by cases P.signal.symm.trans e⟩)),.inl h⟩

include he adm onto hn H in
theorem Posted.release (P : L.Posted G name j n) (bound : n < M)
    {l : Fin ℓ.nthreads} {k i y o}
    (lt : k < (issued (j,l)).length) (wait : L.act (j,l) k = .wait true)
    (count : Turns.count (L.act (j,l)) k = n)
    (ev : G.ev y = .own (j,l) ((j,l),i) 0 o) (before : k < i) (plain : G.tcgen05 y = false) :
    G.BasePath P.a y := by
  let _ : Nonempty (Fin ℓ.nthreads) := ⟨l⟩
  have level : Turns.count (L.act (j,l)) k + true.toNat = n+1 := congrArg Nat.succ count
  obtain ⟨q,ret,nq,_⟩ := L.wait_event onto hn lt wait level
  obtain ⟨a,send,_,sync⟩ := H.sends adm ret bound n (Nat.lt_succ_self _)
  obtain rfl := H.send_unique bound P.send send
  obtain ⟨_,hit⟩ := L.wait_record lt wait level
  have atQ := ev_own hn nq hit
  have first : G.BasePath P.a q := sync.base (fun ⟨_,_,_,_,bad⟩ => by cases P.signal.symm.trans bad)
    (Exec.not_restrictedFence_acc atQ)
  exact first.trans (Exec.CausalPo.ordinary (he.upTo.order atQ ev (.inl before))
    (by rw [Exec.tcgen05,atQ]) plain).base

include he adm onto hn H in
theorem Posted.earlier {r} (P : L.Posted G name j n) (Q : L.Posted G name j r)
    (lt : n < r) (bound : n < M) (ne : P.w ≠ Q.w) : G.Cause P.w Q.w := by
  obtain ⟨k,hk,wait,count⟩ := Turns.prior (a := L.act (j,Q.lane)) (i := Q.index) (j := n)
    (by rw [Q.count]; exact lt)
  have path := P.release he adm onto hn H bound (hk.trans Q.lt) wait count Q.event hk
    (by rw [Exec.tcgen05,Q.event]; rfl)
  refine P.forward he ne (.inr ⟨Q.async he,?_⟩) (path.trans Q.edge.base)
  obtain ⟨_,_,_,_,_,cta,_⟩ := he
  simp only [Exec.ctaOf,Exec.thOf,P.write,Q.write,P.event,Q.event,cta]
  rfl

include he adm onto hn H in
theorem Posted.reuse {r} (Q : L.Posted G name j r) (lt : n < r) (bound : n < M)
    (l : Fin ℓ.nthreads) :
    ∃ i, i < (issued (j,l)).length ∧ L.act (j,l) i = .ack ∧ Turns.count (L.act (j,l)) i = n+1 ∧
      ∃ a b, G.ev a = .own (j,l) ((j,l),i) 0 (.acc b) ∧ G.tcgen05 a = false ∧ G.BasePath a Q.issue := by
  obtain ⟨k,hk,wait,count,q,ret,nq,_⟩ := L.prior_empty (n := n+1) onto hn Q.lt Q.act
    (by rw [Q.count]; exact lt)
  obtain ⟨a,ack,_,sync⟩ := H.acks adm ret bound l n (Nat.lt_succ_self _)
  obtain ⟨i,hi,act,eq,na⟩ := ack
  have mark := L.record (List.getElem?_eq_getElem hi)
  rw [act,Monitor.Record] at mark
  obtain ⟨z,record⟩ := mark
  have atA := ev_own hn na (show ownAt issued (j,l) i 0 0 = some (.acc
      ⟨LocalWord.fp v j (.mb (m.empty-base)),.rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) z⟩)
    by rw [ownAt,List.getElem?_eq_getElem hi,record]; rfl)
  refine ⟨i,hi,act,eq,a,_,atA,by rw [Exec.tcgen05,atA],?_⟩
  obtain ⟨_,hit⟩ := L.wait_record (hk.trans Q.lt) wait (n := n+1) count
  have atQ := ev_own hn nq hit
  have first : G.BasePath a q := sync.base (Exec.not_restrictedFence_acc atA) (Exec.not_restrictedFence_acc atQ)
  exact first.trans (Exec.CausalPo.ordinary (he.upTo.order atQ Q.event (.inl hk))
    (by rw [Exec.tcgen05,atQ]) (by rw [Exec.tcgen05,Q.event]; rfl)).base


section

variable {l : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  {x : Tape ((ℓ.prog d).env (j,l)) rs} {box : Mailbox} {offset : Nat}
  {k u v' : Nat} {addr : Src Nat}
  (sub : rs <+: issued (j,l))
  (scan : box.Scanned offset x)
  (steps : ∀ {i r}, rs[i]? = some r → Monitor.Label m ((ℓ.prog d).env (j,l))
    (x.st i) r (x.st (i+1)) (L.cursor (j,l) i) (L.act (j,l) i))
  (clear : rs ≠ issued (j,l) → (L.cursor (j,l) rs.length).stage ≠ .due)
  (wait : L.act (j,l) k = .wait true)
  (count : Turns.count (L.act (j,l)) k = n)
  (len : k+1 < rs.length)
  (line : d.body[(x.st (k+1)).pc]? = some (none,.ld .weak (.sp .shared) 8 [u,v'] addr))

include sub scan steps clear wait count len line in
private theorem fence_before {i} (hi : i < (issued (j,l)).length)
    (act : L.act (j,l) i = .ack) (eq : Turns.count (L.act (j,l)) i = n+1) :
    ∃ p, k+1 < p ∧ p < i ∧ (issued (j,l))[p]? = some ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ := by
  have lt : k < i := by
    by_contra! le
    have h := Turns.count_mono (L.act (j,l)) le
    omega
  have inside : i < rs.length := by
    by_contra! le
    have ne : rs ≠ issued (j,l) := fun same => by rw [same] at le; omega
    have bad := (L.turns (j,l)).before_ack hi (Nat.lt_of_succ_lt len).le le wait
      (by rw [eq,count]) act (clear ne)
    omega
  have tag := steps (List.getElem?_eq_getElem inside)
  rw [act] at tag
  obtain ⟨dst,mb,a,tx,post⟩ := tag.arrive
  have diff : k+1 < i := by
    apply Nat.lt_of_le_of_ne lt
    rintro rfl
    cases line.symm.trans post
  obtain ⟨p,low,high,hit⟩ := Mailbox.after scan line post diff inside
  obtain ⟨_,eq⟩ := sub
  exact ⟨p,low,high,by rw [← eq,List.getElem?_append_left (high.trans inside),hit]⟩

include he adm onto hn H sub scan steps clear wait count len line in
theorem Posted.later {r} (Q : L.Posted G name j r) (lt : n < r) (bound : n < M)
    {y b c} (ev : G.ev y = .own (j,l) ((j,l),k+1) 0
      (.acc ⟨span v j b 8,.read .weak .ret c⟩)) : G.Cause y Q.w := by
  obtain ⟨i,hi,act,eq,a,_,atA,plain,reach⟩ := Q.reuse he adm onto hn H lt bound l
  obtain ⟨p,low,high,hit⟩ := fence_before sub scan steps clear wait count len line hi act eq
  obtain ⟨f,atF⟩ := he.own_event (show ownAt issued (j,l) p 0 0 = some (.fence (.proxy (.sp .shared)))
    by rw [ownAt,hit]; rfl)
  have path := (Exec.CausalPo.ordinary (he.upTo.order ev atF (.inl low))
    (by rw [Exec.tcgen05,ev]) (by rw [Exec.tcgen05,atF])).base
  have tail := (Exec.CausalPo.ordinary (he.upTo.order atF atA (.inl high))
    (by rw [Exec.tcgen05,atF]) plain).base
  have fence : G.ProxyFence f f Q.w := by
    have bytes : ∀ byte, G.In Q.w byte → G.space byte = .shared ∧ G.home byte = G.ctaOf f := fun byte mem => by
      rw [Exec.In,Exec.fp,Q.write] at mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      have cta := he.own_cta atF
      obtain ⟨_,_,_,_,_,_,_,space,home,_⟩ := he
      rw [cta,space,home]
      exact ⟨rfl,rfl⟩
    exact .shared atF (Q.async he) (Exec.ctaOf_shared (Q.async he) bytes (by simp [Exec.fp,Q.write,span])) bytes
  have ne : y ≠ Q.w := by rintro rfl; cases ev.symm.trans Q.write
  exact Exec.Forwards.cross (T := (· = Q.w)) path.reach
    (by rintro _ rfl; exact .inr ⟨.inl (by rw [Exec.proxy,ev]),.inr fence⟩) rfl ne
    ((tail.trans reach).trans Q.edge.base)

end

end Lachesis.Flow.Barriers.Mailbox.Ledger
