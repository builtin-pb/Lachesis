import Kernels.SparseAttention.MeetIndex
import Kernels.SparseAttention.Alloc

/-! # Answers at the first unresolved meeting

Adapted from Kernels.GatedDelta.MeetHistory for the sparse launch.

An offer can already be issued while its lane has not performed the
arrival. Site and operand checks thus concern **all issued** offers.
If those checks pass, the second stage is the wait, even when an
operand supplier is missing. A performed wait at 32 accounts for all
32 lanes, in a complete history or the admitted events of a stall.
Only at this point do we use presence of the supplier.
-/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i m pc arg : Nat}
    {ord : Bool} {u : Told} {v : Pick} {r : Rec}

namespace Tree

theorem meetRecord_wait {tail present}
    (site : u.ins.all (·.site == pc)) :
    ((meetRecord t m pc arg ord true tail present u).own[1]?).bind (·[0]?) =
      some (.acc ⟨[.meet t.1 (wp t) full m],.read (if ord then .strong .acquire .cta else .weak)
        (.wait (.reached 32)) (u.own 1)⟩) := by
  unfold meetRecord
  rw [site]
  cases present <;> rfl

theorem meetRecord_ok {tail ok present}
    (passed : (meetRecord t m pc arg ord ok tail present u).fails = false) :
    u.ins.all (·.site == pc) = true ∧ ok = true ∧ present = true ∧
      meetRecord t m pc arg ord ok tail present u = ⟨met t m pc arg ord u ++ tail,[]⟩ := by
  unfold meetRecord at passed ⊢
  split at passed
  · rename_i tests
    obtain ⟨site,argok⟩ := Bool.and_eq_true_iff.mp tests
    cases present with
    | false => simp at passed
    | true => exact ⟨site,argok,rfl,by rw [site,argok]; rfl⟩
  · contradiction

theorem met_fails {tail : List (List (Ev Loc))} :
    (⟨met t m pc arg ord u ++ tail,[]⟩ : Rec).fails = (⟨tail,[]⟩ : Rec).fails := rfl

theorem met_arrival :
    ((met t m pc arg ord u)[0]?).bind (·[1]?) =
      some (.acc ⟨[.meet t.1 (wp t) full m],.rmw (if ord then .strong (.relaxed,.release) .cta else .weak)
        .rendezvousArrive none (u.own 0)⟩) := rfl

end Tree

namespace History

variable (H : History k d)

/-- Applies to every offer issued at this one meeting word. -/
def OffersAt (t : Thread k) (m : Nat) (P : Fin 32 → Offer → Prop) : Prop :=
  ∀ {t' : Thread k} {i k' j : Nat} {o : Offer} {ins : Offers},
    ownAt H.runs t' i k' j = some (.meet (.meet t.1 (wp t) full m) o ins) →
    P (env k d t').lane o

/-- The warp wait of record i, if present, has been performed.
An early failure omits that wait. A blocked wait does not suffice. -/
def Reaches (t : Thread k) (i m : Nat) : Prop :=
  ∀ {p j : Nat} {sem : Strength Rd} {x : Val},
    ownAt H.runs t i p j = some (.acc ⟨[.meet t.1 (wp t) full m],.read sem (.wait (.reached 32)) x⟩) →
      ∃ e, H.X.ev e = .own t (t,i) p
        (.acc ⟨[.meet t.1 (wp t) full m],.read sem (.wait (.reached 32)) x⟩)

theorem reaches_of_executes (full : (k.prog d).Executes H.runs H.X) : H.Reaches t i m :=
  fun h => full.own_event h

theorem covered_before {e : H.E} {i' p y} (later : H.X.ev e = .own t (t,i') p y) (lt : i < i') :
    H.Reaches t i m :=
  fun h => H.earlier later (.inl lt) h

theorem covered : Warp.Covered H.runs H.X :=
  fun ha lt h => H.earlier ha (.inr ⟨rfl,lt⟩) h

variable {H} {P : Fin 32 → Offer → Prop} {o : Offer} {ins : Offers} {p j : Nat}

theorem OffersAt.heard (off : H.OffersAt t m P)
    (sent : ownAt H.runs t i p j = some (.meet (.meet t.1 (wp t) full m) o ins)) :
    ∀ q o', ins q = some o' → P q o' := by
  intro q o' h
  obtain ⟨t',i',p',j',ins',he,rfl⟩ := (H.issued.2.1 _ _ _ _ _ _ _ sent _ _).mp h
  exact off he

theorem OffersAt.all (off : H.OffersAt t m P)
    (sent : ownAt H.runs t i p j = some (.meet (.meet t.1 (wp t) full m) o ins))
    {f : Offer → Bool} (hf : ∀ q o', P q o' → f o' = true) :
    ins.all f = true := by
  apply List.all_eq_true.mpr
  intro q _
  cases hq : ins q with
  | none => rfl
  | some a => exact hf q a (off.heard sent q a hq)

theorem arg_agrees {a : Nat} (heard : ∀ q o, ins q = some o → P q o)
    (uniform : ∀ q o, P q o → o.arg = a) : ArgOk a ins = true := by
  apply List.all_eq_true.mpr
  intro q _
  cases hq : ins q with
  | none => rfl
  | some o => exact beq_iff_eq.mpr (uniform _ _ (heard q o hq))

theorem OffersAt.complete (off : H.OffersAt t m P)
    (sent : ownAt H.runs t i p j = some (.meet (.meet t.1 (wp t) full m) o ins))
    {e : H.E} {p' sem x}
    (wait : H.X.ev e = .own t (t,i) p'
      (.acc ⟨[.meet t.1 (wp t) full m],.read sem (.wait (.reached 32)) x⟩)) :
    ∀ q, ∃ a, ins q = some a ∧ P q a := by
  have single : d.paired = false := by rw [H.setup.program]; rfl
  have mask : ∀ q : Fin 32, full.testBit q = true := by decide
  rw [← H.setup.peers t] at wait
  intro q
  have present := Warp.instance_full (.unpaired single) H.issued.1 H.issued.2.1 H.graph H.covered
    H.ok sent wait q (by rw [H.setup.lanes t]; exact mask q) (mask q)
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp present
  exact ⟨a,ha,off.heard sent q a ha⟩

/-- The stages preceding a meeting are empty or the issue of a
Tensor Memory load or store. The same argument works for both. -/
theorem OffersAt.record (off : H.OffersAt t m P) (reach : H.Reaches t i m)
    {pre tail : List (List (Ev Loc))} {ok present : Bool}
    (at_ : (H.runs t)[i]? = some r)
    (own : r.own = pre ++ (Tree.meetRecord t m pc arg ord ok tail present u).own)
    (site : ∀ q o, P q o → o.site = pc)
    (agree : (∀ q o, u.ins q = some o → P q o) → ok = true) :
    u.ins.all (·.site == pc) = true ∧ ok = true ∧ ∀ q, ∃ o, u.ins q = some o ∧ P q o := by
  have sent : ownAt H.runs t i pre.length 0 =
      some (.meet (.meet t.1 (wp t) full m) ⟨pc,arg⟩ u.ins) := by
    rw [ownAt,at_,Option.bind_some,own,List.getElem?_append_right le_rfl,Nat.sub_self]
    exact Tree.meetRecord_offer ..
  have hs : u.ins.all (·.site == pc) := off.all sent (fun q a ha => beq_iff_eq.mpr (site q a ha))
  have ok' := agree (off.heard sent)
  have wait : ownAt H.runs t i (pre.length+1) 0 =
      some (.acc ⟨[.meet t.1 (wp t) full m],.read (if ord then .strong .acquire .cta else .weak)
        (.wait (.reached 32)) (u.own 1)⟩) := by
    rw [ownAt,at_,Option.bind_some,own,ok',List.getElem?_append_right (Nat.le_succ _),
      show pre.length.succ - pre.length = 1 by omega]
    exact Tree.meetRecord_wait hs
  obtain ⟨e,hw⟩ := reach wait
  exact ⟨hs,ok',off.complete sent hw⟩

variable (H)

theorem meeting_good {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}
    {present : Told → Pick → Bool} {check : Told → Pick → Prop}
    (at_ : (H.runs t)[i]? = some r)
    (act : (Tree.meeting t pc arg ord ok tail present check).effect m u v r)
    (reach : H.Reaches t i m) (off : H.OffersAt t m P)
    (site : ∀ q o, P q o → o.site = pc)
    (agree : (∀ q o, u.ins q = some o → P q o) → ok u.ins = true)
    (ready : (∀ q, ∃ o, u.ins q = some o ∧ P q o) → present u v = true ∧ check u v)
    (safe : (⟨tail u v,[]⟩ : Rec).fails = false) :
    r = ⟨Tree.met t m pc arg ord u ++ tail u v,[]⟩ ∧ r.fails = false ∧ check u v ∧
      ∀ q, ∃ o, u.ins q = some o ∧ P q o := by
  change r = Tree.meetRecord t m pc arg ord (ok u.ins) (tail u v) (present u v) u at act
  obtain ⟨hs,hok,answers⟩ := off.record (pre := []) reach at_ (congrArg StepOut.own act) site agree
  obtain ⟨hp,checked⟩ := ready answers
  rw [Tree.meetRecord,hs,hok,hp] at act
  subst r
  exact ⟨rfl,safe,checked,answers⟩

theorem shfl_good {y : Nat}
    (at_ : (H.runs t)[i]? = some r)
    (act : (Tree.meeting t pc arg false (fun _ => true) (fun _ _ => [])
      (fun u _ => (u.ins 0).isSome) (fun u _ => (u.ins 0).map Offer.arg = some y)).effect m u v r)
    (reach : H.Reaches t i m) (off : H.OffersAt t m P)
    (site : ∀ q o, P q o → o.site = pc) (zero : ∀ o, P 0 o → o.arg = y) :
    r.fails = false ∧ (u.ins 0).map Offer.arg = some y := by
  obtain ⟨_,hf,hv,_⟩ := H.meeting_good at_ act reach off site (fun _ => rfl) (by
    intro all_
    obtain ⟨a,ha,pa⟩ := all_ 0
    rw [ha,Option.map_some,zero a pa]
    exact ⟨rfl,rfl⟩) rfl
  exact ⟨hf,hv⟩

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.shfl_good
