import Kernels.GatedDelta.Rules

/-! # From a phase of a channel to events on a word

The test and the acquiring read are two different stages. For
commits only the signal belongs to the unit. An ordinary arrival is
an exchange by the issuing thread.
-/

namespace Lachesis.GatedDelta
open Front Flow

def mb (c o : Nat) := (List.range 8).map fun i => sm c (o+i)

theorem MbWord.room {w : MbWord} (hw : w.stage < w.channel.depth) :
    w.off + 8 ≤ smBytes ∧ w.off % 8 = 0 := by
  obtain ⟨x,b,j⟩ := w
  cases x <;> cases b <;>
    simp [MbWord.off, Channel.base, Channel.depth, smBytes] at hw ⊢ <;> omega

theorem Setup.word {k : KLaunch} {d : KDecoded} (h : Setup k d) (t : Thread k)
    {sp : Win} (hs : sp = .sp .shared ∨ sp = .cluster) {o : Nat}
    (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) :
    (env k d t).mbar sp (adr o) = some (mb t.1 o) :=
  h.bytesOwn t hs ho.1 (by decide) ho.2 (by decide)

namespace Tree

def record (a : Option MbOp) (f : Told → Rec) (q : Tree) : Tree :=
  .ask { tick := a, effect := fun _ u _ r => r = f u } fun _ _ => q

def wait (c : Nat) (w : MbWord) (phase : Nat) : Tree → Tree :=
  let cond := Cond.parity (phase % 2 == 0)
  record (some (.wait w phase)) fun u =>
    ⟨[[.acc ⟨mb c w.off, .read (.strong .relaxed .cta) (.test cond) (u.own 0)⟩],
      [.acc ⟨mb c w.off, .read (.strong .acquire .cta) (.wait cond) (u.own 1)⟩]], []⟩

def arrive (c : Nat) (w : MbWord) (phase seat : Nat) : Tree → Tree :=
  record (some (.arrive w phase seat)) fun u =>
    ⟨[[.acc ⟨mb c w.off, .rmw (.strong (.relaxed,.release) .cta)
      (w.mode.upd seat) (some .ret) (u.own 0)⟩]], []⟩

def commit (c : Nat) (w : MbWord) (phase seat : Nat) : Tree → Tree :=
  record (some (.arrive w phase seat)) fun u =>
    ⟨[[.issue .commit]], [[.signal (mb c w.off) (w.mode.upd seat) (u.unit 0 0)]]⟩

def init (c o : Nat) (count : MbCount) : Tree → Tree :=
  record none fun _ => ⟨[[.acc ⟨mb c o, .fresh count⟩]], []⟩

def fence (f : Fence) : Tree → Tree :=
  record none fun _ => ⟨[[.fence f]], []⟩

end Tree

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {pc m n : Nat} {b : Regs} {q : Tree} {w : MbWord} {phase seat : Nat}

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
    (ha : opd 0 b a = some (adr w.off)) (hb : opd 0 b p = some v) (hu : (opd 0 b hint).isSome)
    (hw : w.stage < w.channel.depth) (hv : Phase.odd .parity v = (phase % 2 == 0))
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
    hs.kn.opd (h.ofText t) hy, h.word t (.inl rfl) (MbWord.room hw), hv,
    Option.bind_eq_bind, Option.bind_some, Option.mapM_some, Option.map_eq_map, Option.map_some, iter, runBody, hex]
  rfl

theorem arrive (h : Setup k d) {x tx : Nat} {sp : Win} {a c src : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .arrive (.strong (.relaxed,.release) .cta) sp x a c src))
    (hs : sp = .sp .shared ∨ sp = .cluster)
    (ha : opd 0 b a = some (adr w.off)) (h1 : opd 0 b c = some 1) (hb : opd 0 b src = some tx)
    (hw : w.stage < w.channel.depth) (hu : w.mode.upd seat = .mb 1 (tx % 2 ^ 32 : Nat))
    (cont : ∀ v, Walk (env k d t) n (pc+1) m ((x,v)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.arrive t.1 w phase seat q) := by
  refine record h (after := fun u v s => (s.set x (Phase.state (u.own 0) (v.num 0))).adv)
    hp hc ?_ (fun _ _ _ hst => ⟨_, (hst.set _ _).next,cont _⟩)
  intro s hst u v
  simp only [Instr.step, hst.kn.opd (h.ofText t) ha, hst.kn.opd (h.ofText t) h1,
    hst.kn.opd (h.ofText t) hb, h.word t hs (MbWord.room hw), hu,
    show mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ from rfl, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem commit (h : Setup k d) {a : Src Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .commit a none))
    (ha : opd 0 b a = some (adr w.off)) (hw : w.stage < w.channel.depth)
    (hu : w.mode.upd seat = .mb 1 0)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.commit t.1 w phase seat q) := by
  refine record h (after := fun _ _ s => s.adv) hp hc ?_ (fun _ _ _ hs => ⟨_, hs.next, cont⟩)
  intro s hs u v
  simp [Instr.step, hs.kn.opd (h.ofText t) ha, h.word t (.inr rfl) (MbWord.room hw), hu]

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.wait
#print axioms Lachesis.GatedDelta.Walk.arrive
#print axioms Lachesis.GatedDelta.Walk.commit
