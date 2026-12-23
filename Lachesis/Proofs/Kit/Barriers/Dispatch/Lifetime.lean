import Proofs.Kit.Barriers.Dispatch.Streams
import Proofs.Kit.Barriers.Visits.Agreement

/-!
# Cancellation completes while the issuer's CTA is alive

Each request starts two events in its own CTA. The response write
precedes the signal, and a later acquire on the issuing lane waits
for that signal. The lane must read the response before it can exit,
even when the request fails and it will never issue again.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Exec.Protocol Prog Front

/-- A nonempty run ending off the code ends with an exit record.
Every other instruction has all its successors inside the code. -/
private theorem last_exit {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    {x : Tape e rs} (checked : tests e.code) (started : 0 < rs.length)
    (done : Exited e (x.st rs.length)) :
    ∃ k, rs.length = k+1 ∧ e.code[(x.st k).pc]? = some (none,.exit) ∧
      rs[k]? = some ⟨[[.exit]],[]⟩ := by
  let k := rs.length - 1
  have len : rs.length = k+1 := by dsimp only [k]; omega
  have lt : k < rs.length := by omega
  have live := x.until_exit done
  rw [len] at live done
  have step := x.step (List.getElem?_eq_getElem lt)
  obtain ⟨_,g,i,line,facts⟩ := Warp.stepFacts step
  have closed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have atK := List.all_eq_true.mp closed _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  have eq : (g,i) = (none,.exit) := by
    apply beq_iff_eq.mp
    apply (Bool.or_eq_true_iff.mp atK).resolve_right
    intro bound
    exact (not_lt_of_ge (List.getElem?_eq_none_iff.mp done)) (Warp.Cert.stays bound (facts.pc live))
  cases eq
  exact ⟨k,len,line,(List.getElem?_eq_getElem lt).trans (congrArg some (valid_exit line step).1)⟩

namespace Channel

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {u : Channel ℓ d runs G} {j : Fin ℓ.nctas} {m : Nat} {i : E}
  (H : u.Actual)
include H

/-- The acquire before a subsequent response load includes the
request's phase. Its completion holds the lane's exit. -/
private theorem Actual.before_exit (A : u.Issue j m i) (he : (ℓ.prog d).Executes runs G)
    (done : Exited ((ℓ.prog d).env A.t) ((u.tape A.t).st (runs A.t).length)) :
    ∃ e, G.IsExit e ∧ G.ctaOf e = j.val ∧ G.Before A.a e := by
  have issued := H.part.events.own_lt A.event
  obtain ⟨k,len,last,record⟩ := last_exit (x := u.tape A.t) u.tests (Nat.zero_lt_of_lt issued) done
  obtain ⟨_,_,first⟩ := A.line
  have ne : A.n ≠ k := by
    intro eq
    rw [eq] at first
    cases first.symm.trans last
  obtain ⟨n,lo,hi,src,lower,upper,line⟩ := Mailbox.read_after (x := u.tape A.t)
    u.tests first last rfl (by omega) (by omega)
  obtain ⟨v,_,_,_,_,_,row,_⟩ := Mailbox.load u.block (u.scans A.t) (by omega) line rfl
  obtain ⟨b,atB⟩ := he.own_event (show ownAt runs A.t n 0 0 =
    some (.acc ⟨span u.region A.t.1 u.box.offset 8,.read .weak .ret v⟩) from by rw [ownAt,row]; rfl)
  obtain ⟨q,p,o,eq,atQ,ret,_⟩ := H.before atB line
  have distinct : A.n ≠ p := by
    intro same
    rw [← same] at atQ
    obtain ⟨_,_,atI⟩ := Mailbox.issue u.block (u.scans A.t) issued first
    exact Nat.one_ne_zero (request_name u.named atI atQ).2.1
  rw [A.cta] at ret
  have lt := (Chart.Contribution.after (u.reads j) (u.indexed j) u.cycle A.place ret atQ (by omega)).1
  have R := H.rules j
  obtain ⟨a,arr,prior,_⟩ := ((R.good H.admitted q).wait ret).reached m lt 1 (R.bounds A.send)
  have before : G.Before A.a q := (R.unique arr A.send) ▸ prior
  obtain ⟨_,held⟩ := R.returns H.admitted ⟨_,ret⟩
  obtain ⟨e,atE⟩ := he.own_event (show ownAt runs A.t k 0 0 = some .exit from by rw [ownAt,record]; rfl)
  have po := H.part.events.order atQ atE (.inl (by omega))
  exact ⟨e,⟨_,_,_,atE⟩,(H.part.events.own_cta atE).trans (congrArg Fin.val A.cta),
    before.trans (.single (.inl (.inl ⟨.inl held.blocks,po,.inl held.acq⟩)))⟩

/-- The two positions of the unit are the ordinary response write
and the transaction completion on the ready word. -/
private theorem Actual.unit {y : E} {l : Loc} (A : u.Issue j m i) (issued : G.issueOf y = some i)
    (hit : G.In y l) : G.home l = j.val ∧ (y = A.a ∨ G.Before y A.a) := by
  obtain ⟨_,_,line⟩ := A.line
  obtain ⟨r,v,row⟩ := Mailbox.issue u.block (u.scans A.t) (H.part.events.own_lt A.event) line
  obtain ⟨issuer,_,_⟩ := request_name u.named row A.event
  have pair {z} (src : G.issueOf z = some i) :
      G.ev z = .unit i ⟨u.bytes A.t.1,.write .weak r⟩ ∨
        u.name z = .unit A.t A.n 0 1 ∧
        G.ev z = .unit i (.signal (LocalWord.fp u.region A.t.1 u.ready) (.mb 0 (-16)) v) := by
    cases ev : G.ev z with
    | unit b op =>
      have eq : b = i := by simpa [Exec.issueOf,ev] using src
      subst b
      rcases request_units u.named row issuer ev with ⟨_,rfl⟩ | ⟨name,rfl⟩
      · exact .inl rfl
      exact .inr ⟨name,rfl⟩
    | _ => simp [Exec.issueOf,ev] at src
  have read := ((H.rules j).update A.send).modifies (Mode.upd_obj ..) |>.reads
  obtain ⟨name,sig⟩ := (pair A.signal).resolve_left (fun wr => by
    simp [Exec.Reads,Exec.acc?,wr,Op.reads] at read)
  rcases pair issued with wr | ⟨same,atY⟩
  · have mem : l ∈ u.bytes A.t.1 := by simpa only [Exec.In,Exec.fp,wr] using hit
    have completed : G.CompletedBy y A.a :=
      ⟨Exec.obj_unit wr,.inl ⟨⟨i,issued,A.signal⟩,Exec.obj_unit sig⟩⟩
    exact ⟨(H.byte mem).2.trans (congrArg Fin.val A.cta),
      .inr (.single (.inl (.inr (.inr (.inl ⟨completed,by simp [Exec.Reads,Exec.acc?,wr,Op.reads]⟩)))))⟩
  have mem : l ∈ LocalWord.fp u.region A.t.1 u.ready := by
    simpa only [Exec.In,Exec.fp,atY,Access.signal] using hit
  rw [ready,LocalWord.fp,ite_eq_left u.aligned] at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.part.events
  refine ⟨?_,.inl (u.inj (same.trans name.symm))⟩
  rw [home]
  exact congrArg Fin.val A.cta

theorem Actual.lifetime (he : (ℓ.prog d).Executes runs G)
    (finish : ∀ t, (ℓ.prog d).Started runs ((ℓ.prog d).clu ((ℓ.prog d).cta t)) →
      Exited ((ℓ.prog d).env t) ((u.tape t).st (runs t).length))
    {y : E} {l : Loc} (work : G.CancelIn y l) : G.InLifetime (G.home l) y := by
  obtain ⟨hit,i,r,issued,op⟩ := work
  unfold Exec.asyncOp at op
  split at op
  · next t q k c ev =>
      cases op
      have req : G.Request u.index t.1.val (u.index t q) i := ⟨_,_,_,_,ev,H.home t,rfl⟩
      obtain ⟨A⟩ := H.request req
      obtain ⟨home,earlier⟩ := H.unit A issued hit
      obtain ⟨e,exit,cta,later⟩ := H.before_exit A he (finish A.t (he.started A.event))
      rw [home]
      refine ⟨⟨i,⟨_,_,_,_,A.event⟩,(H.part.events.own_cta A.event).trans (congrArg Fin.val A.cta),
        .inr (.single (.inl (.inr (.inl issued))))⟩,e,exit,cta,.inr ?_⟩
      rcases earlier with rfl | before
      · exact later
      exact before.trans later
  · cases op

end Channel

end Lachesis.Flow.Barriers.Mailbox
