import Kernels.FA4Backward.Main.Index
import Kernels.FA4Backward.Barrier

/-! # Two kinds of collective control in the main kernel

A broadcast has to return the stated value. Other collective instructions
must pass their argument and site checks on the offers present. A missing
offer at an instruction with no result can delay its wait. The data and
resource proofs handle those waits separately. -/

namespace Lachesis.Backward.Main
open Front Setup Script Warp

structure Active {S : Launches} (D : Setup S) (t : S.Thread) : Prop where
  launch : t.1.val = 1

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {i m pc x : Nat} {r : Record} {l : Place} {o : Offer} {ins : Offers}

theorem Active.threads (h : Active D t) : (job t).ℓ.nthreads = 512 := by
  rw [D.main t h.launch,KLaunch.nthreads,D.inv.main.shape.2.1]
  rfl

theorem Active.text (h : Active D t) :
    Flow.OfText (S.prog.env t) backward.line 3164 ((block t%2)*PTX.ctaSharedWindow) :=
  D.mainText t h.launch

inductive Point where
  | broadcast (pc x : Nat)
  | check (pc x : Nat)

/-- Argument comparison is sufficient. A collective that checks only
sites also passes when all offered pairs coincide. -/
structure Checks (t : S.Thread) (m pc x : Nat) (r : Record) : Prop where
  head : ∃ ins, MeetR r ((S.prog.env t).meet full m) ⟨pc,x⟩ ins
  offer : ∀ ⦃l o ins⦄, MeetR r l o ins → l = (S.prog.env t).meet full m ∧ o = ⟨pc,x⟩
  pass : ∀ ⦃ins⦄, MeetR r ((S.prog.env t).meet full m) ⟨pc,x⟩ ins →
    (∀ j v, ins j = some v → v = ⟨pc,x⟩) → r.fails = false

def Point.form (t : S.Thread) (m : Nat) (r : Record) : Point → Prop
  | .broadcast pc x => ∃ u, r = shuffleRecord t m pc x 0 u
  | .check pc x => Checks t m pc x r

def Point.reply (r : Record) : Point → Prop
  | .broadcast _ x =>
    ∀ l o ins, (r.own[0]?).bind (·[0]?) = some (.meet l o ins) →
      ∀ j : Fin 32, ins j = some ⟨o.site,x%2^32⟩
  | .check .. => r.fails = false

variable {a : Point}

theorem Point.head (h : a.form t m r) : ∃ o ins, MeetR r ((S.prog.env t).meet full m) o ins := by
  cases a with
  | broadcast =>
    obtain ⟨_,rfl⟩ := h
    exact ⟨_,_,0,0,shuffle_head⟩
  | check =>
    obtain ⟨_,h⟩ := Checks.head h
    exact ⟨_,_,h⟩

theorem Point.slot (h : a.form t m r) (hm : MeetR r l o ins) :
    l = (S.prog.env t).meet full m := by
  cases a with
  | broadcast => obtain ⟨_,rfl⟩ := h; exact (Slots.offer hm).1
  | check => exact (Checks.offer h hm).1

private theorem broadcast {u : Told} (h : Active D t) (ok : H.Sound)
    (hr : (H.runs t)[i]? = some (shuffleRecord t m pc x 0 u))
    (hc : H.Covered t i)
    (form : ∀ ⦃v : S.Thread⦄ ⦃n : Nat⦄ ⦃s o ins⦄, (H.runs v)[n]? = some s → H.Present v n →
      MeetR s ((S.prog.env t).meet full m) o ins → ∃ z, s = shuffleRecord v m pc x 0 z) :
    ∀ j, u.ins j = some ⟨pc,x%2^32⟩ := by
  have a : Slots.Aligned H t.1 (block t) (warp t) m pc := by
    intro v n s o ins hs hv hm
    rw [← shuffle_slot] at hm
    obtain ⟨_,rfl⟩ := form hs hv hm
    exact ⟨_,_,_,rfl⟩
  have yes := Slots.ready ok a hr hc
  have hw : (job t).ℓ.nthreads % 32 = 0 := by rw [h.threads]
  have waited : ownAt H.runs t i 1 0 = some (.acc ⟨[(S.prog.env t).meet full m],
      .read .weak (.wait (.reached 32)) (u.own 1)⟩) := by
    rw [ownAt,hr,shuffleRecord]
    conv => rhs; rw [← History.full_peers hw]
    simp only [yes,↓reduceIte]
    split <;> rfl
  obtain ⟨e,he⟩ := hc waited
  rw [shuffle_slot] at he
  intro j
  obtain ⟨b,hb,hj⟩ := Slots.lanes D a he j
  obtain ⟨v,n,y,q,w,hn,eq,hl,ev⟩ := Slots.arrival D a hb
  have slot := eq.trans (shuffle_slot t m).symm
  have met : MeetR (shuffleRecord v m pc y q w)
      ((S.prog.env t).meet full m) ⟨pc,y % 2^32⟩ w.ins :=
    ⟨0,0,by rw [← slot]; exact shuffle_head⟩
  obtain ⟨_,same⟩ := form hn ⟨b,_,_,ev⟩ met
  exact shuffle_from H.issued.2.1 hr (hn.trans (congrArg some same)) slot (hl.symm.trans hj)

theorem Point.resolve (h : Active D t) (ok : H.Sound)
    (hr : (H.runs t)[i]? = some r) (hc : H.Covered t i) (mine : a.form t m r)
    (form : ∀ ⦃v : S.Thread⦄ ⦃n : Nat⦄ ⦃s o ins⦄, (H.runs v)[n]? = some s → H.Present v n →
      MeetR s ((S.prog.env t).meet full m) o ins → a.form v m s) : a.reply r := by
  cases a with
  | broadcast pc x =>
    obtain ⟨u,rfl⟩ := mine
    intro l o ins head j
    rw [shuffle_head] at head
    obtain ⟨rfl,rfl,rfl⟩ := Ev.meet.inj (Option.some.inj head)
    exact Main.broadcast h ok hr hc form j
  | check pc x =>
    change r.fails = false
    rcases ok with all | good
    · obtain ⟨ins,met⟩ := Checks.head mine
      apply Checks.pass mine met
      obtain ⟨k,j,step⟩ := met
      have sent : ownAt H.runs t i k j =
          some (.meet ((S.prog.env t).meet full m) ⟨pc,x⟩ ins) := by
        rw [ownAt,hr,Option.bind_some]
        exact step
      intro u v hv
      obtain ⟨t',i',a,b,ins',ho,_⟩ := (H.issued.2.1 _ _ _ _ _ _ _ sent u v).mp hv
      obtain ⟨e,he⟩ := all.own_event ho
      obtain ⟨r',hv',hk⟩ := Option.bind_eq_some_iff.mp ho
      have met' : MeetR r' ((S.prog.env t).meet full m) v ins' := ⟨a,b,hk⟩
      exact (Checks.offer (form hv' ⟨e,_,_,he⟩ met') met').2
    cases hf : r.fails with
    | false => rfl
    | true =>
      obtain ⟨st,hs,he⟩ := StepOut.fails_iff.mp hf
      obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hs
      obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp he
      have no : ownAt H.runs t i a b = some .fail := by
        rw [ownAt,hr,Option.bind_some,ha,Option.bind_some,hb]
      obtain ⟨e,he⟩ := hc no
      exact (good ⟨e,_,_,_,he⟩).elim

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Point.resolve
