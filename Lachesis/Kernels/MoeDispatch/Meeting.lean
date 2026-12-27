import Kernels.MoeDispatch.Entry
import Proofs.Kit.StepFacts

/-! # Paths through a meeting

Each instance starts with the two warp stages. A CTA barrier has two
more stages, its arrival and its wait. For the prepare kernel the single
warp is partial. Keep the model's own participant counts and weights. -/

namespace Lachesis
open Front Flow Dispatch
namespace Dispatch

variable {S : Launches}

def rendezvous (t : S.Thread) (m pc x : Nat) (u : Told) (ord := false) :
    List (List (Ev Location)) :=
  let env := S.prog.env t
  let l := env.meet full m
  [[.meet l ⟨pc,x⟩ u.ins, .acc ⟨[l],.rmw (if ord then .strong (.relaxed,.release) .cta else .weak)
      .rendezvousArrive none (u.own 0)⟩],
   [.acc ⟨[l],.read (if ord then .strong .acquire .cta else .weak)
      (.wait (.reached (env.peers full))) (u.own 1)⟩]]

def barrier (t : S.Thread) (m pc : Nat) (u : Told) : Record :=
  let env := S.prog.env t
  ⟨rendezvous (S := S) t m pc 0 u ++
    barEvs (env.bar 0) (0,none) 0 env.ctaSize (weight env) true (u.own 2) (u.own 3),[]⟩

def ballot (t : S.Thread) (m pc x : Nat) (u : Told) : Record :=
  ⟨rendezvous (S := S) t m pc x u,[]⟩

def offer (s : State) (x : Nat) : Told :=
  { Told.all with ins := fun _ => some ⟨s.pc,x⟩ }

def AllowsMeet (allow : Record → Prop) : Prop :=
  ∀ l x a b c d, allow ⟨(.meet l x a :: b)::c, d⟩

theorem all_offers {ins : Offers} {p : Offer → Bool} (h : ∀ i x, ins i = some x → p x = true) :
    ins.all p = true := by
  apply List.all_eq_true.mpr
  intro i _
  cases he : ins i with
  | none => rfl
  | some x => exact h i x he
theorem meet_offer (s : State) (x : Nat) : MeetOk s (offer s x).ins = true :=
  all_offers (by intro i o h; cases h; simp)

theorem arg_offer (s : State) (x : Nat) : ArgOk x (offer s x).ins = true :=
  all_offers (by intro i o h; cases h; simp)

variable {t : S.Thread} {allow : Record → Prop}

theorem follows_meet (ha : AllowsMeet allow) (m pc x : Nat) (u : Told)
    (rest : List (List (Ev Location))) (ord : Bool) :
    Follows (S := S) t.1 allow ⟨rendezvous (S := S) t m pc x u ord ++ rest, []⟩ := by
  refine ⟨?_,?_,ha _ _ _ _ _ _⟩
  · intro _ _ _ _ _ _ _ h
    simp [argumentRead,rendezvous] at h
  · intro _ _ _ h
    simp [refused,rendezvous] at h

theorem sync {s : State} {m pc : Nat} (hm : s.meets = m) (hs : s.pc = pc)
    (x : Nat) (u : Told) (ord : Bool) :
    syncEvs (S.prog.env t) s full x ord u = rendezvous (S := S) t m pc x u ord := by
  simp only [syncEvs,meetEv,hm,hs]
  rfl

variable {i : Nat} {op : Instr Reg} {x : Nat} {r : Record} {z : State}
theorem picked (T : Track (S.prog.env t) (Follows (S := S) t.1 allow))
    (line : (S.prog.env t).code[(T.state i).pc]? = some (none,op))
    (d : Instr.step (S.prog.env t) (T.state i) (offer (T.state i) x) .all op = some (r,z))
    (good : Follows (S := S) t.1 allow r) :
    ∃ u c, Instr.step (S.prog.env t) (T.state i) u c op = some (T.recd i, T.state (i+1)) ∧
      Follows (S := S) t.1 allow (T.recd i) := by
  obtain ⟨u,c,h⟩ := T.took line ⟨_,_,_,_,d⟩
  exact ⟨u,c,h,T.prefer i ⟨_,_,valid_of line d,good⟩⟩

def trigger (i : Nat) (first : Bool) : Actions := [(i,⟨[[.launchDependents first]],[]⟩)]

end Dispatch

namespace AllReduce.Track.Walk

theorem launchDependents {e : Env Reg Location} {good} {T : Track e good}
    {i j pc m N : Nat} {line : Nat → Flow.Line} {s : Regs} {rs : Actions}
    (p : T.Walk i j pc m s rs) (h : OfText e line N 0)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.launchDependents)) :
    ∃ first, T.Walk i (j+1) (pc+1) m s (rs ++ Dispatch.trigger j first) := by
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc)
    (show Can e (T.state j) .launchDependents from ⟨.all,.all,⟨[[.launchDependents (Pick.all.num 0 != 0)]],[]⟩,
      (T.state j).adv,rfl⟩)
  have eq : some ((⟨[[.launchDependents (c.num 0 != 0)]],[]⟩ : Record), (T.state j).adv) = _ := hs
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨_,p.path.act (p.live h hp) hr.symm,by rw [← hz]; exact p.here.next⟩

variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Dispatch.Follows (S := S) t.1 allow)}
    {i j pc m N : Nat} {line : Nat → Flow.Line} {b : Regs} {rs : Actions}
    (p : T.Walk i j pc m b rs) (h : OfText (S.prog.env t) line N 0)
    (hp : Nat.blt pc N = true)
include p h hp

theorem barSync (hc : line pc = (none,.bar (.imm 0) (.imm 0) .sync))
    (ha : AllowsMeet allow) :
    ∃ u, T.Walk i (j+1) (pc+1) (m+1) b (rs ++ [(j,barrier (S := S) t m pc u)]) := by
  let env := S.prog.env t
  let op : Instr Reg := .bar (.imm 0) (.imm 0) .sync
  have hm : op.mask = some (.imm full) := rfl
  let rest (u : Told) := barEvs (env.bar 0) (0,none) 0 env.ctaSize (weight env) true (u.own 2) (u.own 3)
  have step (u c) : Instr.step env (T.state j) u c op =
      meetStep env (T.state j) op 0 false u c (rest u) (some (T.state j)) (ArgOk 0 u.ins) := rfl
  let v := offer (T.state j) 0
  have ready : Instr.step env (T.state j) v .all op =
      some (barrier (S := S) t m pc v, {T.state j with meets := (T.state j).meets + 1}.adv) := by
    rw [step,meetStep_some (by rw [hm]; rfl) (names_full hm)
      (by unfold v; rw [meet_offer,arg_offer]; rfl),maskAt_full hm]
    unfold env
    rw [sync p.here.mt p.here.pc]
    rfl
  obtain ⟨u,c,hstep,good⟩ := picked T (p.here.fetch h hp hc) ready
    (follows_meet ha m pc _ v (rest v) false)
  rw [step] at hstep
  rcases meetStep_cases hstep with ⟨_,eq,hz⟩|⟨_,eq,_⟩
  · rw [maskAt_full hm,sync p.here.mt p.here.pc] at eq
    refine ⟨u,p.path.act (p.live h hp) eq,?_⟩
    rw [hz]
    exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,p.here.kn,trivial⟩
  · exact (good.2.1 _ _ _ eq).elim

end AllReduce.Track.Walk
end Lachesis
