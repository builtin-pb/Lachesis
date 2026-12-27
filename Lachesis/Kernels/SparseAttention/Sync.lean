import Kernels.SparseAttention.Alloc

/-! # From a phase of a channel to events on a word

The test and the acquiring read are two different stages. For
commits only the signal belongs to the unit. An ordinary arrival is
an exchange by the issuing thread.
-/

namespace Lachesis.SparseAttention
open Front Flow

theorem Setup.word {k : KLaunch} {d : KDecoded} (h : Setup k d) (t : Thread k)
    {sp : Win} (hs : sp = .sp .shared ∨ sp = .cluster) {o : Nat}
    (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) :
    (env k d t).mbar sp (adr o) = some (mb t.1 o) :=
  h.bytesOwn t hs ho.1 (by decide) ho.2 (by decide)

namespace Tree

def record (a : Option MbOp) (f : Told → Rec) (q : Tree) : Tree :=
  .ask { tick := a, effect := fun _ u _ r => r = f u } fun _ _ => q

def wait (c : Nat) (w : Nat) (phase : Nat) : Tree → Tree :=
  let cond := Cond.parity (phase % 2 == 0)
  record (some (.wait w phase)) fun u =>
    ⟨[[.acc ⟨mb c w, .read (.strong .relaxed .cta) (.test cond) (u.own 0)⟩],
      [.acc ⟨mb c w, .read (.strong .acquire .cta) (.wait cond) (u.own 1)⟩]], []⟩

def arrive (c : Nat) (w : Nat) (phase seat tx : Nat) : Tree → Tree :=
  record (some (.arrive w phase seat)) fun u =>
    ⟨[[.acc ⟨mb c w, .rmw (.strong (.relaxed,.release) .cta)
      (.mb 1 (tx % 2^32 : Nat)) (some .ret) (u.own 0)⟩]], []⟩

def init (c o : Nat) (count : MbCount) : Tree → Tree :=
  record none fun _ => ⟨[[.acc ⟨mb c o, .fresh count⟩]], []⟩

def fence (f : Fence) : Tree → Tree :=
  record none fun _ => ⟨[[.fence f]], []⟩

end Tree

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {pc m n : Nat} {b : Regs} {q : Tree} {w : Nat} {phase seat : Nat}

theorem record (h : Setup k d) {i : Instr Nat} {tick : Option MbOp} {f : Told → Rec}
    {after : Told → Pick → State → State}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,i))
    (step : ∀ s, At (fun _ => True) s pc m b → ∀ u v,
      Instr.step (env k d t) s u v i = some (f u, after u v s))
    (post : ∀ s u v, At (fun _ => True) s pc m b →
      ∃ b', At (fun _ => True) (after u v s) (pc+1) m b' ∧
        Walk (env k d t) n (pc+1) m b' q) :
    Walk (env k d t) (n+1) pc m b (Tree.record tick f q) := by
  refine issue (h.ofText t) hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  intro s r z u v hs ht
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans ht))
  obtain ⟨b',hz,go⟩ := post s u v hs
  exact ⟨rfl, fun _ _ => ⟨hz.mt, go _ hz⟩⟩

theorem fence (h : Setup k d) {f : Fence}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .fence f))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.fence f q) := by
  exact record h (after := fun _ _ s => s.adv) hp hc (fun _ _ _ _ => rfl)
    fun _ _ _ hs => ⟨_, hs.next, cont⟩

theorem init (h : Setup k d) {o : Nat} {cnt : MbCount} {a c : Src Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .mbInit a c))
    (ha : opd 0 b a = some (adr o)) (hv : opd 0 b c = some cnt.val)
    (ho : o + 8 ≤ smBytes ∧ o % 8 = 0)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.init t.1 o cnt q) := by
  have hu : mbCount (cnt.val % 2 ^ 32) = some cnt := by
    have := cnt.property
    rw [Nat.mod_eq_of_lt (by omega), mbCount, dite_eq_left this]
  refine record h (after := fun _ _ s => s.adv) hp hc ?_ (fun _ _ _ hs => ⟨_, hs.next, cont⟩)
  intro s hs u v
  simp only [Instr.step, hs.kn.opd (h.ofText t) ha, hs.kn.opd (h.ofText t) hv,
    h.word t (.inl rfl) ho, hu, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem wait (h : Setup k d) {x v : Nat} {a p hint : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .waitLoop .acquire .cta x a .parity p [] x false (some hint)))
    (ha : opd 0 b a = some (adr w)) (hb : opd 0 b p = some v) (hu : (opd 0 b hint).isSome)
    (hw : w + 8 ≤ smBytes ∧ w % 8 = 0) (hv : Phase.odd .parity v = (phase % 2 == 0))
    (cont : Walk (env k d t) n (pc+1) m ((x,1)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.wait t.1 w phase q) := by
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hu
  refine record h (after := fun _ _ s => (s.set x 1).adv) hp hc ?_
    (fun _ _ _ hs => ⟨_, (hs.set _ _).next,cont⟩)
  intro s hs u z
  have hex : (Exits (env k d t) x false (s.set x 1) &&
      (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true := by
    simp [Exits, Guard.eval, TState.val, TState.set]
  simp only [Instr.step, hs.kn.opd (h.ofText t) ha, hs.kn.opd (h.ofText t) hb,
    hs.kn.opd (h.ofText t) hy, h.word t (.inl rfl) hw, hv,
    Option.bind_eq_bind, Option.bind_some, Option.mapM_some, Option.map_eq_map, Option.map_some, iter, runBody, hex]
  rfl

theorem arrive (h : Setup k d) {x tx : Nat} {sp : Win} {a c src : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .arrive (.strong (.relaxed,.release) .cta) sp x a c src))
    (hs : sp = .sp .shared ∨ sp = .cluster)
    (ha : opd 0 b a = some (adr w)) (h1 : opd 0 b c = some 1) (hb : opd 0 b src = some tx)
    (hw : w + 8 ≤ smBytes ∧ w % 8 = 0)
    (cont : ∀ v, Walk (env k d t) n (pc+1) m ((x,v)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.arrive t.1 w phase seat tx q) := by
  refine record h (after := fun u v s => (s.set x (Phase.state (u.own 0) (v.num 0))).adv)
    hp hc ?_ (fun _ _ _ hst => ⟨_, (hst.set _ _).next,cont _⟩)
  intro s hst u v
  simp only [Instr.step, hst.kn.opd (h.ofText t) ha, hst.kn.opd (h.ofText t) h1,
    hst.kn.opd (h.ofText t) hb, h.word t hs hw,
    show mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ from rfl, Option.bind_eq_bind, Option.bind_some]
  rfl

end Walk
end Lachesis.SparseAttention

/-! ## The CTA, all four softmax warps, or a pair trading scores. -/

namespace Lachesis.SparseAttention
open Front Flow

inductive Bar
  | start | all | even | odd
  deriving DecidableEq

def Bar.id : Bar → Fin 16
  | .start => 0 | .all => 8 | .even => 9 | .odd => 10

def Bar.count : Bar → Nat
  | .start => 0 | .all => 128 | .even | .odd => 64

def Bar.size (x : Bar) : Nat := if x.count = 0 then 384 else x.count

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.bar (t : Thread k) (pc : Nat) (x : Bar) (q : Tree) : Tree :=
  .ask (meeting t pc x.id.val false (ArgOk x.id.val)
    (fun u _ => barEvs (.bar t.1 x.id) (x.count,none) 0 x.size 1 true (u.own 2) (u.own 3))
    (fun _ _ => true) (fun _ _ => True)) fun _ _ => q

theorem Walk.bar (h : Setup k d) {b : Regs} {n pc m : Nat} {q : Tree} {x : Bar} {a c : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .bar a c .sync))
    (ha : opd 0 b a = some x.id.val) (hv : opd 0 b c = some x.count)
    (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.bar t pc x q) := by
  refine fixedMeet h hp hc rfl ?_ cont
  · intro s hs u v
    have hid : s.barId (env k d t) a = some x.id := by
      simp only [TState.barId,hs.kn.opd (h.ofText t) ha,Option.bind_eq_bind,Option.bind_some]
      cases x <;> rfl
    have hsz : (env k d t).ctaSize = 384 := by
      change 32 * ((k.nthreads + 31) / 32) = 384
      rw [h.nthreads]
    have hw : weight (env k d t) = 1 := by unfold weight; rw [h.peers t]; split <;> rfl
    have hc : (env k d t).barCount (x.count % 2 ^ 32) true = some x.size := by
      cases x <;> simp [Env.barCount, hsz, Bar.count, Bar.size]
    have hk : x.count % 2 ^ 32 = x.count := by cases x <;> rfl
    change ((s.barId (env k d t) a).bind fun id => (s.val (env k d t) c).bind fun cnt =>
      ((env k d t).barCount (cnt % 2 ^ 32) true).bind fun c => _) = _
    rw [hid, hs.kn.opd (h.ofText t) hv, Option.bind_some, Option.bind_some, hc, Option.bind_some, hw, hk]
    rfl

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.bar
