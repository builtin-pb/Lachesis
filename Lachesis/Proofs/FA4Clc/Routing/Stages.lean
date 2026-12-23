import Proofs.FA4Clc.Routing.Instructions

/-!
# Locating a synchronization event inside one instruction

The schedule gives the word and absolute phase. The decoded instruction
gives the stage of a thread event, or the position of a unit signal and
its issue. An address calculation is unnecessary here.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Prog Front Flow Flow.Barriers
open FA4 (Thread Point Profile)
open FA4.Protocol (At)

def accepts : FA4.Site → Instr Nat → Bool
  | .arrive .. | .expect .. => fun i => (i matches .arrive ..)
  | .wait .. => fun i => (i matches .waitLoop ..)
  | .bar _ _ sync .. => fun i => match i with
    | .bar _ _ f => f == if sync then .sync else .arrive
    | _ => false
  | .commit .. => fun i => (i matches .commit _ none)
  | .load .. => fun i =>
    (i matches .cpBulk (.sp .shared) (.sp .global) _ _ (.tile [_]) (some _) none false)
  | .init .. => fun _ => false

def named (d : KDecoded) (pc : Nat) (s : FA4.Site) :=
  (d.body[pc]?).any fun (g,i) => g.isNone && accepts s i

section Instruction

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Thread ℓ} {n : Nat} {s : FA4.Site} {x : StepOut Loc}

theorem selected (site : named d ((tape t).st n).pc s) (hit : (runs t)[n]? = some x) :
    ∃ i, d.body[((tape t).st n).pc]? = some (none,i) ∧ accepts s i ∧
      Took ((ℓ.prog d).env t) ((tape t).st n) i x ((tape t).st (n+1)) := by
  simp only [named,Option.any_eq_true] at site
  obtain ⟨⟨g,i⟩,atPC,ok⟩ := site
  obtain ⟨hg,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain rfl : g = none := Option.isNone_iff_eq_none.mp hg
  have step := (tape t).step hit
  exact ⟨i,atPC,valid,Flow.took (e := (ℓ.prog d).env t) (s := (tape t).st n) atPC rfl step.fault step⟩

variable (tape) in
/-- Each tile load of these runs names a map the launch places (`Env.tmap`), not one in memory. -/
def PlacedLoads : Prop :=
  ∀ t n dst src cs mb, n < (runs t).length →
    d.body[((tape t).st n).pc]? = some (none,.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false) →
    (((ℓ.prog d).env t).tmap (((tape t).st n).num ((ℓ.prog d).env t) src)).isSome

end Instruction

section Stage

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L}

theorem arrival_stage {sem sp d a k tx}
    (ht : Took e s (.arrive sem sp d a k tx) r s') :
    ∃ fp count credit v, (r.own[0]?).bind (·[0]?) =
      some (.acc ⟨fp,.rmw sem (.mb count credit) (some .ret) v⟩) := by
  obtain ⟨⟨v,_⟩,step⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
  exact ⟨_,_,_,v,rfl⟩

theorem parity_stage {o sc d a ph q body p pos hint}
    (ht : Took e s (.waitLoop o sc d a ph q body p pos hint) r s') :
    ∃ fp bit v, (r.own[1]?).bind (·[0]?) =
      some (.acc ⟨fp,.read (.strong o sc) (.wait (.parity bit)) v⟩) := by
  obtain ⟨⟨_,v⟩,step⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
  exact ⟨_,_,v,rfl⟩

theorem bar_stage {b n f} (ht : Took e s (.bar b n f) r s') (ok : s'.fault = false) :
    ∃ l k x c w u v,
      (r.own[2]?).bind (·[0]?) =
        some (.acc ⟨[l],.rmw (.strong (.relaxed,.release) .cta) (.bar k x c w) none u⟩) ∧
      (f ≠ .arrive → (r.own[3]?).bind (·[0]?) =
        some (.acc ⟨[l],.read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩)) := by
  obtain ⟨⟨mt,u,v⟩,step⟩ := ht
  have : ∃ (id : Fin 16) (k : _) (x : _) (c : _) (z : _), meetStep e s (.bar b n f) id.val false mt
      (barEvs (e.bar id) k x c (weight e) (f != .arrive) u v) z (ArgOk id.val mt.1) = some (r,s') := by
    cases f <;> simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.bind_some] at step <;> cases_type* Exists And <;> exact ⟨_,_,_,_,_,by assumption⟩
  obtain ⟨_,_,_,_,_,step⟩ := this
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,step⟩ := step
  split at step <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
  case isFalse => contradiction
  cases f <;> exact ⟨_,_,_,_,_,u,v,rfl,by intro h; first | contradiction | rfl⟩

theorem commit_stage {mb} (ht : Took e s (.commit mb none) r s') :
    r.own[0]? = some [.issue .commit] ∧
    ∃ fp v, (r.unit[0]?).bind (·[0]?) = some (.signal fp (.mb 1 0) v) := by
  obtain ⟨ws,step⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.mapM_none,Option.bind_some,Option.pure_def,
    Env.dests_none,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,⟨⟩,hw,_,hu,rfl,_⟩ := step
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show ws.length = 1 from (Option.guard_eq_some' _).mp hw)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_some,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hu
  obtain ⟨_,⟨fp,_,rfl⟩,_,rfl,rfl⟩ := hu
  exact ⟨rfl,fp,v,rfl⟩

/-- A tile load issues once; through a map the launch places, its unit's third event is its signal. -/
theorem load_stage {d a cs mb}
    (ht : Took e s (.cpBulk (.sp .shared) (.sp .global) d a (.tile [cs]) (some mb) none false) r s') :
    r.own[0]? = some [.issue .bulkMb] ∧ ((e.tmap (s.num e a)).isSome →
      ∃ fp tx v, (r.unit[0]?).bind (·[2]?) = some (.signal fp (.mb 0 tx) v)) := by
  obtain ⟨⟨vm,vs⟩,step⟩ := ht
  refine ⟨?_,fun placed => ?_⟩
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Option.mapM_none,Env.dests_none,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,hmb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨⟩,hw,us,hu,rfl,_⟩ := step
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hmb
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp (show vs.length = 1 from (Option.guard_eq_some' _).mp hw)
    simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hu
    obtain ⟨_,_,_,rfl,rfl⟩ := hu
    rfl
  obtain ⟨_,_,_,_,_,lm,_,w,-,-,-,-,-,-,rfl,-⟩ := step_cpTile placed step
  exact ⟨lm,_,w,rfl⟩

end Stage

/-- Only the issue opcode is needed in the matrix proof. -/
theorem commit {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
    {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
    {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {f : Profile ℓ runs}
    {t : Thread ℓ} {p : Point} {a m : Nat} {e : E}
    (events : (ℓ.prog d).ExecutesUpTo runs G)
    (source : ∀ {n}, f.pos t n = p → n < (runs t).length →
      named d ((tape t).st n).pc (.commit a m)) (hp : At f G t p 0 e) :
    G.asyncOp e = some .commit := by
  obtain ⟨n,x,small,pos,he⟩ := hp
  obtain ⟨n',j,r,hn,hr,hx⟩ := events.own_at he
  obtain ⟨-,rfl⟩ := Prod.mk.inj hn
  obtain ⟨i,-,cmd,ht⟩ := selected (source pos small) hr
  simp only [accepts] at cmd
  split at cmd <;> try contradiction
  rw [(commit_stage ht).1] at hx
  cases j <;> simp at hx
  subst x
  simp [Exec.asyncOp,he]

end Lachesis.FA4Clc.Proof.Routing
