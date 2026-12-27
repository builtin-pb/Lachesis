import Kernels.AllReduce.Actions

/-!
# A vector read through a possibly wrong address

Before proving the turn words, the address calculation may have chosen
any number. A failed load goes on to the next instruction, with numbers
in its four destinations. Supplying an unwritten register cannot repair
the fault since the address operand was already known.
-/

namespace Lachesis.AllReduce.Poll
open Front Flow

def load (d a : Nat) : Instr Reg :=
  .ld (.strong .relaxed .sys) (.sp .global) 4 [d,d+1,d+2,d+3] (.disp a 64 0)

def put4 (d : Nat) (V : Nat → Nat) (b : Regs) : Regs :=
  (d+3,V 3)::(d+2,V 2)::(d+1,V 1)::(d,V 0)::b

theorem lookup_ne {x d u : Nat} {b : Regs} (hne : x ≠ d) :
    ((d,u)::b).lookup x = b.lookup x := by
  simp only [List.lookup_cons,show (x == d) = false by simpa]

theorem lookup_head {x u : Nat} {b : Regs} :
    ((x,u)::b).lookup x = some u := by simp

theorem put4_here {d i : Nat} {V : Nat → Nat} {b : Regs} (hi : i < 4) :
    (put4 d V b).lookup (d+i) = some (V i) := by
  interval_cases i <;> simp (disch := omega) only [put4,lookup_ne,lookup_head,Nat.add_zero]

theorem put4_else {d i : Nat} {V : Nat → Nat} {b : Regs} (h : i < d ∨ d+4 ≤ i) :
    (put4 d V b).lookup i = b.lookup i := by
  unfold put4
  iterate 4 rw [lookup_ne (by omega)]

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
  {line : Nat → Flow.Line} {N i j pc m a v d : Nat} {b : Regs} {rs : List (Nat × Record)}
  (p : T.Walk i j pc m b rs)

include p

theorem broken {op : Instr Reg} (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,op))
    (stuck : ∀ s : State, Knows s b → ∀ u c, Instr.step e s u c op = none) :
    ∃ c, T.recd j = .fail ⟨[],[]⟩ ∧ T.state (j+1) = (T.state j).past e op c := by
  have line := p.here.fetch h hp hc
  have bad (s : State) (pc' : s.pc = (T.state j).pc) (kn : Knows s b) (r z) :
      ¬Valid e s r z := by
    rw [Valid,pc',line]
    rintro ⟨u,c,step⟩
    change Instr.step e s u c op = some _ at step
    rw [stuck s kn u c] at step
    contradiction
  rcases T.live line with v | fail
  · exact (bad _ rfl p.here.kn _ _ v).elim
  generalize T.recd j = r, T.state (j+1) = z at fail ⊢
  cases fail with
  | error c same _ =>
    have eq := Option.some.inj (line.symm.trans same)
    cases eq
    exact ⟨c,rfl,rfl⟩
  | @unset _ _ _ _ full _ _ _ fill does _ =>
    exact (bad { T.state j with regs := full } rfl (fun _ _ hx => fill _ _ (p.here.kn hx)) _ _ does).elim

theorem read (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,load d a)) (addr : opd 0 b (.disp a 64 0) = some v) :
    ∃ (V : Nat → Nat) (r : Record), T.Walk i (j+1) (pc+1) m (put4 d V b) (rs ++ [(j,r)]) ∧
      (r = .fail ⟨[],[]⟩ ∧ e.elems (.sp .global) 4 4 v = none ∨
        ∃ ls u c, e.elems (.sp .global) 4 4 v = some ls ∧
          r = readVec ls (.strong .relaxed .sys) u ∧ V = reply u c) := by
  cases mem : e.elems (.sp .global) 4 4 v with
  | some ls =>
    unfold load at hc
    obtain ⟨u,c,next⟩ := p.read4 h hp hc addr mem
    exact ⟨_,_,next,.inr ⟨ls,u,c,rfl,rfl,rfl⟩⟩
  | none =>
    obtain ⟨c,hr,hs⟩ := broken p h hp hc (fun s kn u c => by
      simp only [load,Instr.step,loadStep,kn.opd h addr,Option.bind_eq_bind,Option.bind_some,
        List.length_cons,List.length_nil,mem,Option.bind_none])
    let V := fun w => c.num ([d,d+1,d+2,d+3].idxOf (d+w))
    refine ⟨V,_,⟨p.path.act (p.live h hp) hr,?_⟩,.inl ⟨rfl,rfl⟩⟩
    rw [hs]
    refine ⟨p.here.next.pc,p.here.mt,?_,trivial⟩
    intro x w hw
    by_cases inside : d ≤ x ∧ x < d+4
    · let y := x-d
      have eq : x = d+y := by unfold y; omega
      rw [eq,put4_here (by unfold y; omega)] at hw
      obtain rfl := Option.some.inj hw
      have hit : x ∈ [d,d+1,d+2,d+3] := by simp; omega
      change (if x ∈ [d,d+1,d+2,d+3] then some (c.num ([d,d+1,d+2,d+3].idxOf x))
        else (T.state j).regs x) = _
      rw [ite_eq_left hit]
      exact congrArg (fun u => some (c.num ([d,d+1,d+2,d+3].idxOf u))) eq
    · rw [put4_else (by omega)] at hw
      have miss : x ∉ [d,d+1,d+2,d+3] := by simp; omega
      change (if x ∈ [d,d+1,d+2,d+3] then some (c.num ([d,d+1,d+2,d+3].idxOf x))
        else (T.state j).regs x) = _
      rw [ite_eq_right miss]
      exact p.here.kn hw

end Lachesis.AllReduce.Poll
