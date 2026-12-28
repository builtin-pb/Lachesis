import Kernels.FA4Backward.Main.Shared

/-! # A warp schedule from individual walks

Skipping work in non-elected lanes changes the action list but not its
sequence of warp rendezvous. Agreement of that projection suffices to
discharge all control answers, even in a partially completed block. -/

namespace Lachesis.Backward.Main
open Front Setup Script Warp Lachesis.Flow

/-- The extra condition on a collective records its other effects, such
as the shared write made by the lane that performs a tensor allocation. -/
inductive Act where
  | handle
  | localStep (body : Record → Prop)
  | broadcast (pc x : Nat)
  | check (pc x : Nat) (body : Nat → Record → Prop)

def point : Act → Option Point
  | .handle | .localStep _ => none
  | .broadcast pc x => some (.broadcast pc x)
  | .check pc x _ => some (.check pc x)

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
    {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}

def handleRead (t : S.Thread) (v : Val) : Record :=
  ⟨[[.acc ⟨sharedBytes (block t) 288 4,.read .weak .ret v⟩]],[]⟩

def shape (t : S.Thread) : Act → Nat → Record → Prop
  | .handle,_,r => ∃ v, r = handleRead t v
  | .localStep body,_,r => body r ∧ ∀ l o ins, ¬MeetR r l o ins
  | .broadcast pc x,m,r => Point.form t m r (.broadcast pc x)
  | .check pc x body,m,r => body m r ∧ Checks t m pc x r

def answer (t : S.Thread) (a : Act) (r : Record) : Prop :=
  match a with
  | .handle => r = handleRead t (.num 0)
  | _ => ∀ p, point a = some p → p.reply r

def script (t : S.Thread) (done : List Record → Prop) : Script Act where
  shape := shape t
  reply a _ r := answer t a r
  meetings a := (point a).toList.length
  finish := done

def route (f : S.Thread → List Act) (t : S.Thread) := (f t).filterMap point

def schedule (f : S.Thread → List Act) (finish : S.Thread → List Record → Prop) (t : S.Thread) :=
  (script t (finish t)).indexed point (route f t)

def meeting (f : S.Thread → List Act) (t : S.Thread) (m : Nat) (r : Record) : Prop :=
  ∃ p, (route f t)[m]? = some p ∧ p.form t m r

private theorem kind {a : Act} {p : Point} {k : Nat} {r : Record}
    (b : shape t a k r) (eq : point a = some p) : p.form t k r := by
  cases a with
  | handle | localStep => cases eq
  | broadcast => cases eq; exact b
  | check => cases eq; exact b.2

def SameWarp (t u : S.Thread) :=
  t.1.val = u.1.val ∧ block t = block u ∧ warp t = warp u

/-- Reading the shared word at 288 is the only data-dependent operand
of the paired free. Handle it separately from the warp replies. -/
def HandleReady (H : History S) :=
  ∀ ⦃t : S.Thread⦄, t.1.val = 1 → ∀ ⦃i v⦄, (H.runs t)[i]? = some (handleRead t v) →
    H.Covered t i → v = .num 0

theorem control (D : Setup S) (ok : H.Sound) (ready : HandleReady H)
    (walk : ∀ t : S.Thread, Active D t → ∃ n, Sim (S.prog.env t) (fun _ _ => True)
      ((script t (finish t)).plan t) n (S.prog.env t).start (f t,[]))
    (agree : ∀ t u : S.Thread, Active D t → SameWarp t u → route f t = route f u) :
    Slots.Uniform (schedule f finish) (meeting f) H 1 where
  walk t ht := by
    obtain ⟨n,h⟩ := walk t ⟨ht⟩
    refine ⟨n,f t,reindex (fun _ => rfl) h ?_⟩
    rfl
  seen := by
    rintro t _ a k r m o ins ⟨hs,index⟩ hm
    cases e : point a with
    | none =>
      cases a with
      | handle =>
        obtain ⟨_,rfl⟩ := hs
        obtain ⟨st,hs,he⟩ := hm.mem
        obtain rfl := List.mem_singleton.mp hs
        simp at he
      | localStep => exact (hs.2 _ _ _ hm).elim
      | broadcast | check => cases e
    | some p =>
      have form := kind hs e
      have eq := Point.slot form hm
      simp only [shuffle_slot,Prod.mk.injEq,Loc.meet.injEq,true_and] at eq
      subst m
      exact ⟨p,index _ e,form⟩
  bad := by
    rintro t ht a k r ⟨hs,index⟩ no i hr hc
    have notReply : ¬∀ p, point a = some p → p.reply r := by
      cases a with
      | handle =>
        obtain ⟨v,rfl⟩ := hs
        obtain rfl := ready ht hr hc
        exact (no rfl).elim
      | localStep | broadcast | check => exact no
    obtain ⟨p,ne⟩ := not_forall.mp notReply
    obtain ⟨e,bad⟩ := not_imp.mp ne
    have form := kind hs e
    obtain ⟨o,ins,head⟩ := Point.head form
    refine ⟨k,o,ins,head,?_⟩
    intro group
    apply bad
    refine Point.resolve (D:=D) ⟨ht⟩ ok hr hc form ?_
    intro u j q o ins hu pe hm
    obtain ⟨p',atU,shape'⟩ := group hu pe hm
    rw [shuffle_slot] at hm
    obtain ⟨launch,blockEq,warpEq⟩ := Slots.loc hu hm
    rw [← agree t u ⟨ht⟩ ⟨launch.symm,blockEq.symm,warpEq.symm⟩,index p e] at atU
    cases atU
    exact shape'

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.control
