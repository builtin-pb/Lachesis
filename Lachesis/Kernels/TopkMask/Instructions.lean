import Kernels.TopkMask.Script
import Kernels.TopkMask.Spin

/-! # From a text line to an action of a thread

The same rules handle scalars and vectors, including the four
separate read values of a vector load. The two returning adds in
shared and global space have the same step. The reductions at the
meeting counter don't consume the returned word. -/

namespace Lachesis.TopkMask
open Flow

namespace Action

variable {L Q T : Type} {P : Plan L Q T} {e : Env Nat L} {pc n m : Nat}
    {q q' : Q} {b : Regs} {a : Src Nat} {addr : Nat} {w : Win}
    {xs : List (Src Nat)} {vs ds : List Nat} {ls : List (List L)}
    {fp : List L} {i : Instr Nat}

private theorem simple (h : OfText e text.line Site.length 0) (live : Nat.blt pc Site.length = true)
    (line : text.line pc = (none, i))
    {effect : Told → Pick → StepOut L} {regs : Told → Pick → Regs}
    (step : ∀ s, At (fun _ => True) s pc m b → ∀ t p, ∃ z,
      i.step e s t p = some (effect t p, z) ∧ At (fun _ => True) z (pc + 1) m (regs t p))
    (cont : ∀ t p, ∃ tag u, P.does m q (effect t p) tag m u ∧
      Go e (fun _ _ => True) P (fun _ => True) n (pc+1) m (regs t p) u) :
    Go e (fun _ _ => True) P (fun _ => True) (n+1) pc m b q := by
  refine Go.step h live line ?_ ?_
  · intro s hs
    obtain ⟨z, hz, _⟩ := step s hs .all .all
    exact ⟨.all, .all, _, _, hz⟩
  · rintro s r z hs ⟨t, p, ht⟩ _
    obtain ⟨y, hy, hnext⟩ := step s hs t p
    rw [hy] at ht
    cases ht
    obtain ⟨tag, u, hu, go⟩ := cont t p
    rw [hnext.mt]
    exact .inl ⟨tag, u, _, _, _, hu, hnext, go⟩

def reads (ls : List (List L)) (t : Told) : StepOut L :=
  ⟨[ls.zipIdx.map fun (l, j) => .acc ⟨l, .read .weak .ret (t.own j)⟩], []⟩

def writes (sem : Strength Wr) (ls : List (List L)) (vs : List Nat) : StepOut L :=
  ⟨[(ls.zip vs).map fun (l,v) => .acc ⟨l, .write sem (v % 2^32)⟩], []⟩

def loadRegs (b : Regs) (ds : List (Nat × Nat)) (t : Told) (p : Pick) : Regs :=
  ds.foldl (fun r (d,j) => (d, (t.own j).loaded 4 (p.num j)) :: r) b

private theorem loaded {s : State} (h : At (fun _ => True) s pc m b)
    (l : List (Nat × Nat)) (t : Told) (p : Pick) :
    At (fun _ => True)
      (l.foldl (fun r (d,j) => r.set d ((t.own j).loaded 4 (p.num j))) s) pc m
      (loadRegs b l t p) := by
  induction l generalizing s b with
  | nil => exact h
  | cons z l ih => exact ih (h.set _ _)

theorem load (h : OfText e text.line Site.length 0) (live : Nat.blt pc Site.length = true)
    (line : text.line pc = (none, .ld .weak w 4 ds a)) (ha : opd 0 b a = some addr)
    (hl : e.elems w 4 ds.length addr = some ls)
    (cont : ∀ t p, ∃ tag u, P.does m q (reads ls t) tag m u ∧
      Go e (fun _ _ => True) P (fun _ => True) n (pc+1) m (loadRegs b ds.zipIdx t p) u) :
    Go e (fun _ _ => True) P (fun _ => True) (n+1) pc m b q := by
  refine simple h live line (effect := fun t _ => reads ls t)
    (regs := loadRegs b ds.zipIdx) ?_ cont
  intro s hs t p
  refine ⟨_, ?_, (loaded hs ds.zipIdx t p).next⟩
  simp only [Instr.step, loadStep, hs.kn.opd h ha, hl, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem store {sem : Strength Wr} (h : OfText e text.line Site.length 0)
    (live : Nat.blt pc Site.length = true) (line : text.line pc = (none, .st sem w 4 a xs))
    (ha : opd 0 b a = some addr) (hv : vals 0 b xs = some vs)
    (hl : e.elems w 4 xs.length addr = some ls)
    {tag} (put : P.does m q (writes sem ls vs) tag m q')
    (cont : Go e (fun _ _ => True) P (fun _ => True) n (pc+1) m b q') :
    Go e (fun _ _ => True) P (fun _ => True) (n+1) pc m b q := by
  refine simple h live line (effect := fun _ _ => writes sem ls vs)
    (regs := fun _ _ => b) ?_ (fun _ _ => ⟨_, _, put, cont⟩)
  intro s hs t p
  refine ⟨_, ?_, hs.next⟩
  simp only [Instr.step, hs.kn.opd h ha, hs.kn.opds h hv, hl, Option.bind_eq_bind, Option.bind_some]
  rfl

def add (fp : List L) (v : Nat) (old : Val) (ret : Bool) : StepOut L :=
  ⟨[[.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu)
    (.atom (.alu (.add 32)) [v % 2^32] 4) (if ret then some .ret else none) old⟩]], []⟩

theorem atom {x v : Nat} (h : OfText e text.line Site.length 0) (live : Nat.blt pc Site.length = true)
    (line : text.line pc = (none, .atom (.strong (.relaxed, .relaxed) .gpu)
      w 4 (.alu (.add 32)) x a xs))
    (ha : opd 0 b a = some addr) (hv : vals 0 b xs = some [v])
    (hl : e.bytes w 4 4 addr = some fp)
    (cont : ∀ old pick, ∃ tag u, P.does m q (add fp v old true) tag m u ∧
      Go e (fun _ _ => True) P (fun _ => True) n (pc+1) m ((x, old.loaded 4 pick)::b) u) :
    Go e (fun _ _ => True) P (fun _ => True) (n+1) pc m b q := by
  refine simple h live line (effect := fun t _ => add fp v (t.own 0) true)
    (regs := fun t p => (x, (t.own 0).loaded 4 (p.num 0))::b)
    ?_ (fun _ _ => cont _ _)
  intro s hs t p
  refine ⟨_, ?_, (hs.set _ _).next⟩
  simp only [Instr.step, hs.kn.opd h ha, hs.kn.opds h hv, hl, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem reduce (h : OfText e text.line Site.length 0) (live : Nat.blt pc Site.length = true)
    (line : text.line pc = (none, .red (.strong (.relaxed, .relaxed) .gpu)
      (.sp .global) 4 1 (.alu (.add 32)) a xs))
    (ha : opd 0 b a = some addr) (hv : vals 0 b xs = some [1])
    (hl : e.bytes (.sp .global) 4 4 addr = some fp)
    (cont : ∀ old, ∃ tag u, P.does m q (add fp 1 old false) tag m u ∧
      Go e (fun _ _ => True) P (fun _ => True) n (pc+1) m b u) :
    Go e (fun _ _ => True) P (fun _ => True) (n+1) pc m b q := by
  refine simple h live line (effect := fun t _ => add fp 1 (t.own 0) false)
    (regs := fun _ _ => b) ?_ (fun _ _ => cont _)
  intro s hs t p
  refine ⟨_, ?_, hs.next⟩
  simp only [Instr.step, hs.kn.opd h ha, hs.kn.opds h hv, Env.elems_one, hl, Option.map_some,
    Option.bind_eq_bind, Option.bind_some]
  simp [guard, AtomOp.arity, AluOp.arity, add, bits]

theorem fence {f : Fence} (h : OfText e text.line Site.length 0)
    (live : Nat.blt pc Site.length = true) (line : text.line pc = (none, .fence f))
    {tag} (put : P.does m q ⟨[[.fence f]], []⟩ tag m q')
    (cont : Go e (fun _ _ => True) P (fun _ => True) n (pc+1) m b q') :
    Go e (fun _ _ => True) P (fun _ => True) (n+1) pc m b q := by
  refine simple h live line (effect := fun _ _ => ⟨[[.fence f]], []⟩)
    (regs := fun _ _ => b) ?_ (fun _ _ => ⟨_, _, put, cont⟩)
  exact fun s hs _ _ => ⟨_, rfl, hs.next⟩

def waiting (fp : List L) (threshold : Nat) (x y : Val) : StepOut L :=
  let c := Cond.cmp .lt 32 true threshold true
  ⟨[[.acc ⟨fp, .read (.strong .acquire .gpu) (.test c) x⟩],
    [.acc ⟨fp, .read (.strong .acquire .gpu) (.wait c) y⟩]], []⟩

theorem spin {d threshold : Nat} (h : OfText e text.line Site.length 0)
    (live : Nat.blt pc Site.length = true) (line : text.line pc = (none, poll d))
    (hd : 0 < d) (ha : opd 0 b (.disp 35 64 0) = some addr)
    (hl : e.bytes (.sp .global) 4 4 addr = some fp)
    (ht : b.lookup (d-1) = some threshold) (hn : 0 < threshold) (hu : threshold < 2^31)
    (cont : ∀ x y v, ∃ tag u, P.does m q (waiting fp threshold x y) tag m u ∧
      Go e (fun _ _ => True) P (fun _ => True) n (pc+1) m
        ((d+1, AluOp.apply (.setp .lt 32 true) [v,threshold])::(d,v)::b) u) :
    Go e (fun _ _ => True) P (fun _ => True) (n+1) pc m b q := by
  refine Go.step h live line ?_ ?_
  · exact fun _ hs => poll_can hd (hs.kn.opd h ha) hl (hs.kn ht) hn hu
  · intro s r z hs took _
    obtain ⟨x, y, v, rfl, rfl⟩ := poll_did hd (hs.kn.opd h ha) hl (hs.kn ht) took
    obtain ⟨tag, u, does, go⟩ := cont x y v
    have hm := ((hs.set d v).set (d+1) (AluOp.apply (.setp .lt 32 true) [v,threshold])).next
    rw [hm.mt]
    exact .inl ⟨tag, u, _, _, _, does, hm, go⟩

end Action
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Action.load
#print axioms Lachesis.TopkMask.Action.atom
