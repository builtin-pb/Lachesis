import Kernels.SparseAttention.Tree
import Proofs.Kit.Warp.Count

/-! # Full-mask rendezvous

There are two failure points. A mismatch of sites or operands leaves
only the offer. A missing result (such as an absent shuffle source)
fails *after* the rendezvous wait. Every offer, including either kind
of failure, is available to the launch's `Met` condition. -/

namespace Lachesis.SparseAttention
open Front Flow

variable {k : KLaunch} {d : KDecoded}

def startRegs (t : Thread k) : Regs := [(0,t.2),(1,t.1),(2,0)]

namespace Setup
variable (s : Setup k d) (t : Thread k)
include s

theorem peers : (env k d t).peers full = 32 :=
  Warp.peers (d := d) (by rw [s.nthreads]) t

theorem initial : (env k d t).start.regs = fun r => [t.2.val,t.1.val,0][r]? := by
  have hx : k.grid.1 = k.nctas := s.nctas.symm
  funext r
  have regs := (k.kenv d t.1 t.2).initial r
  rw [s.sregs] at regs
  change (k.env d t.1 t.2).initial r = _
  rw [regs]
  rcases r with _ | _ | _ | r
  · change some (t.2.val % k.block.1) = some t.2.val
    rw [s.host.block]
    exact congrArg some (Nat.mod_eq_of_lt (s.thread t))
  · change some (t.1.val % k.grid.1) = some t.1.val
    rw [hx, Nat.mod_eq_of_lt t.1.isLt]
  · exact congrArg some (s.rank t.1.val)
  · simp

theorem start : At (fun _ => True) (env k d t).start 0 0 (startRegs t) := by
  refine ⟨rfl,rfl,?_,trivial⟩
  intro x v hv
  rw [s.initial]
  rcases x with _ | _ | _ | x <;> exact hv

end Setup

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
    {maskArg : Src Nat} (hk : i.mask = some maskArg) (hm : s.val (env k d t) maskArg = some full) :
    ∃ r z, meetStep (env k d t) s i arg ord u v tail after ok = some (r,z) := by
  have mask : ∀ l : Fin 32, (full % 2^32).testBit l = true := by decide
  simp only [meetStep, hk, hm,
    Option.bind_eq_bind, Option.bind_some, guard, mask, ↓reduceIte, Option.pure_def]
  exact ⟨_,_,rfl⟩

theorem meet_result (h : Setup k d) {s z : State} {r : Rec} {arg : Nat}
    {ord ok : Bool} {u v tail after}
    (hs : At (fun _ => True) s pc m b) {maskArg : Src Nat} (hk : i.mask = some maskArg) (hm : s.val (env k d t) maskArg = some full)
    (step : meetStep (env k d t) s i arg ord u v tail after ok = some (r,z)) :
    r = Tree.meetRecord t m pc arg ord ok tail after.isSome u ∧
    (r.fails = false → ∃ y, after = some y ∧ z = {y.adv with meets := m + 1}) := by
  simp only [meetStep, hk, hm,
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
    {maskArg : Src Nat} (hk : i.mask = some maskArg) (hm : opd 0 b maskArg = some full)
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
    exact meet_can hk (hs.kn.opd (h.ofText t) hm)
  intro s r z u v hs hv
  rw [step s hs] at hv
  obtain ⟨hr,hz⟩ := meet_result h hs hk (hs.kn.opd (h.ofText t) hm) hv
  rw [seen] at hr
  refine ⟨hr,fun pass good => ?_⟩
  obtain ⟨y,hy,rfl⟩ := hz pass
  obtain ⟨b',h',go⟩ := post s u v y hs hy good
  exact ⟨rfl,go _ ⟨h'.next.pc,rfl,h'.kn,trivial⟩⟩

end Walk

namespace Tree

def shuffle (t : Thread k) (pc arg : Nat) (j : Fin 32) (y : Nat) (q : Tree) : Tree :=
  .ask (meeting t pc arg false (fun _ => true) (fun _ _ => []) (fun u _ => (u.ins j).isSome)
    (fun u _ => (u.ins j).map Offer.arg = some y)) fun _ _ => q

def shfl (t : Thread k) (pc arg y : Nat) (q : Tree) : Tree :=
  shuffle t pc arg 0 y q

def elect (t : Thread k) (pc : Nat) (q : Tree) : Tree :=
  .ask (meeting t pc 0 false (fun _ => true) (fun _ _ => []) (fun _ _ => true)
    (fun _ _ => True)) fun _ _ => q

end Tree

namespace Walk
variable {t : Thread k} {pc m n : Nat} {b : Regs} {q : Tree}

/-- General shuffle, including the partially active first lanes of an up-shuffle. -/
theorem shuffle (h : Setup k d) {x p v y j sh bound : Nat} {good : Bool}
    {a : Src Nat} {md : ShflMode}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .shfl md x p a (.imm sh) (.imm bound) (.imm full)))
    (ha : opd 0 b a = some v) (src : shflSrc md (ln t) sh bound = (j,good))
    (cont : Walk (env k d t) n (pc+1) (m+1) ((p, if good then 1 else 0)::(x,y)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.shuffle t pc (v % 2^32) (Fin.ofNat 32 j) y q) := by
  refine meet h (after := fun s u _ => (u.ins (Fin.ofNat 32 j)).map fun o =>
    (s.set x o.arg).set p (if good then 1 else 0)) hp hc rfl rfl ?_ ?_ ?_
  · intro s hs u pick
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,
      show s.val (env k d t) (.imm sh) = some sh from rfl,
      show s.val (env k d t) (.imm bound) = some bound from rfl,
      show (env k d t).lane.val = ln t from rfl,src,Option.bind_eq_bind,Option.bind_some]
    rfl
  · intros
    exact Option.isSome_map
  · intro s u v z hs step got
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp step
    rw [ho,Option.map_some,Option.some.injEq] at got
    subst y
    exact ⟨_,(hs.set x o.arg).set p _,cont⟩

theorem shfl (h : Setup k d) {x p v y : Nat} {a : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .shfl .idx x p a (.imm 0) (.imm 31) (.imm full)))
    (ha : opd 0 b a = some v)
    (cont : Walk (env k d t) n (pc+1) (m+1) ((p,1)::(x,y)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.shfl t pc (v % 2^32) y q) :=
  shuffle h (j := 0) (good := true) hp hc ha (by simp [shflSrc]) cont

theorem elect (h : Setup k d) {r p x : Nat} {a : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .elect r p a)) (ha : opd 0 b a = some full)
    (hx : x = k.leader t.1 (wp t) full % 32)
    (cont : Walk (env k d t) n (pc+1) (m+1) ((p,if x = ln t then 1 else 0)::(r,x)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.elect t pc q) := by
  refine meet h (after := fun s _ _ => some ((s.set r x).set p (if x = ln t then 1 else 0)))
    hp hc rfl ha ?_ (fun _ _ _ => rfl) ?_
  · intro s hs u pick
    subst x
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,Option.bind_eq_bind,Option.bind_some,
      show full % 2^32 = full from rfl]
    rw [show (env k d t).elected full = _ from k.env_elected d t.1
      (by have := h.thread t; have := h.nthreads; omega)]
    simp only [Option.bind_some,Fin.ext_iff]
    rfl
  · intro s u v z hs step _
    obtain rfl := Option.some.inj step
    exact ⟨_,(hs.set r x).set p _,cont⟩

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.shfl
#print axioms Lachesis.SparseAttention.Walk.elect
