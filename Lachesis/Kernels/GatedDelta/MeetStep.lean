import Kernels.GatedDelta.Rules
import Kernels.GatedDelta.HostBytes

/-! # Full-mask rendezvous

There are two failure points. A mismatch of sites or operands leaves
only the offer. A missing result (such as an absent shuffle source)
fails *after* the rendezvous wait. Every offer, including either kind
of failure, is available to the launch's `Met` condition. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded}

namespace Tree

def met (t : Thread k) (m pc arg : Nat) (ord : Bool) (u : Told) : List (List (Ev Loc)) :=
  let l := Loc.meet t.1 (wp t) full m
  [[.meet l ⟨pc,arg⟩ u.ins,
    .acc ⟨[l], .rmw (if ord then .strong (.relaxed,.release) .cta else .weak)
      .rendezvousArrive none (u.own 0)⟩],
   [.acc ⟨[l], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) (u.own 1)⟩]]

def meetRecord (t : Thread k) (m pc arg : Nat) (ord : Bool) (ok : Bool)
    (tail : List (List (Ev Loc))) (present : Bool) (u : Told) : Rec :=
  if u.ins.all (·.site == pc) && ok then
    let r : Rec := ⟨met t m pc arg ord u ++ tail, []⟩
    if present then r else r.fail
  else
    ⟨[[.meet (.meet t.1 (wp t) full m) ⟨pc,arg⟩ u.ins], [.fail]], []⟩

def meeting (t : Thread k) (pc arg : Nat) (ord : Bool) (ok : Offers → Bool)
    (tail : Told → Pick → List (List (Ev Loc))) (present : Told → Pick → Bool)
    (check : Told → Pick → Prop) : Action where
  effect m u v r := r = meetRecord t m pc arg ord (ok u.ins) (tail u v) (present u v) u
  check := check
  meets := 1

theorem meetRecord_offer (t : Thread k) (m pc arg : Nat) (ord ok : Bool) (tail present u) :
    (meetRecord t m pc arg ord ok tail present u).own[0]?.bind (·[0]?) =
      some (.meet (.meet t.1 (wp t) full m) ⟨pc,arg⟩ u.ins) := by
  unfold meetRecord
  split
  · cases present <;> rfl
  · rfl

end Tree

namespace Walk
variable {t : Thread k} {pc m n : Nat} {b : Regs} {i : Instr Nat}

theorem meet_can {s : State} {arg : Nat} {ord ok : Bool} {u v tail after}
    (hk : i.mask = some (.imm full)) :
    ∃ r z, meetStep (env k d t) s i arg ord u v tail after ok = some (r,z) := by
  have mask : ∀ l : Fin 32, (full % 2^32).testBit l = true := by decide
  simp only [meetStep, hk, show s.val (env k d t) (.imm full) = some full from rfl,
    Option.bind_eq_bind, Option.bind_some, guard, mask, ↓reduceIte, Option.pure_def]
  exact ⟨_,_,rfl⟩

theorem meet_result (h : Setup k d) {s z : State} {r : Rec} {arg : Nat}
    {ord ok : Bool} {u v tail after}
    (hs : At (fun _ => True) s pc m b) (hk : i.mask = some (.imm full))
    (step : meetStep (env k d t) s i arg ord u v tail after ok = some (r,z)) :
    r = Tree.meetRecord t m pc arg ord ok tail after.isSome u ∧
    (r.fails = false → ∃ y, after = some y ∧ z = {y.adv with meets := m + 1}) := by
  simp only [meetStep, hk, show s.val (env k d t) (.imm full) = some full from rfl,
    Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some',
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at step
  obtain ⟨_,-,rfl,rfl⟩ := step
  simp only [show full % 2^32 = full from rfl, MeetOk, hs.pc, Tree.meetRecord]
  cases a : u.ins.all (·.site == pc) && ok with
  | false =>
    exact ⟨by simp [meetEv, hs.pc, hs.mt, StepOut.fail]; rfl, by simp⟩
  | true =>
    have ev : syncEvs (env k d t) s full arg ord u = Tree.met t m pc arg ord u := by
      simp only [syncEvs, meetEv, Tree.met, hs.pc, hs.mt, h.peers t]; rfl
    rw [ev]
    cases after with
    | none => exact ⟨rfl, by simp⟩
    | some y => exact ⟨rfl, fun _ => ⟨y,rfl,by rw [hs.mt]; rfl⟩⟩

theorem meet (h : Setup k d) {arg : Nat} {ord : Bool} {ok : Offers → Bool}
    {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool}
    {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    {after : State → Told → Pick → Option State}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,i))
    (hk : i.mask = some (.imm full))
    (step : ∀ s, At (fun _ => True) s pc m b → ∀ u v, Instr.step (env k d t) s u v i =
      meetStep (env k d t) s i arg ord u v (tail u v) (after s u v) (ok u.ins))
    (seen : ∀ s u v, (after s u v).isSome = present u v)
    (post : ∀ s u v z, At (fun _ => True) s pc m b → after s u v = some z → check u v →
      ∃ b', At (fun _ => True) z pc m b' ∧ Walk (env k d t) n (pc+1) (m+1) b' (next u v)) :
    Walk (env k d t) (n+1) pc m b (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine issue (h.ofText t) hp hc ?_ ?_
  · intro s hs
    refine ⟨.all,.all,?_⟩
    simp only [step s hs]
    exact meet_can hk
  intro s r z u v hs hv
  rw [step s hs] at hv
  obtain ⟨hr,hz⟩ := meet_result h hs hk hv
  rw [seen] at hr
  refine ⟨hr,fun pass good => ?_⟩
  obtain ⟨y,hy,rfl⟩ := hz pass
  obtain ⟨b',h',go⟩ := post s u v y hs hy good
  exact ⟨rfl,go _ ⟨h'.next.pc,rfl,h'.kn,trivial⟩⟩

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.meet
