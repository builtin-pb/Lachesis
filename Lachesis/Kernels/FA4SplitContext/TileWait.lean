import Kernels.FA4SplitContext.PreparePlan

/-! # Waiting for and releasing eight-byte objects

The wait records its relaxed test and final acquiring observation.
The observer never uses a returned state word as a register operand.
Interpreting a successful wait still needs the object history.
-/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

def observe {L} (pc : Nat) (bytes : List L) (odd : Bool) : Entry L where
  pc := pc
  shape _ r := ∃ v w,
    r = ⟨[[.acc ⟨bytes, .read (.strong .relaxed .cta) (.test (.parity odd)) v⟩],
          [.acc ⟨bytes, .read (.strong .acquire .cta) (.wait (.parity odd)) w⟩]],[]⟩

def release {L} (pc : Nat) (bytes : List L) (tx : Nat := 0) : Entry L where
  pc := pc
  shape _ r := ∃ v,
    r = ⟨[[.acc ⟨bytes,.rmw (.strong (.relaxed,.release) .cta) (.mb 1 tx) (some .ret) v⟩]],[]⟩

variable {L : Type} {e : Env Reg L} {n m pc x v addr : Nat}
  {r : Regs} {tail : List (Entry L)} {a p : Src Reg} {bytes : List L}
  (text : OfText e forward.line 5309 0)

include text

theorem wait (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.waitLoop .acquire .cta x a .parity p [] x false (some (.imm 10000000))))
    (ha : opd 0 r a = some addr) (mem : e.mbar (.sp .shared) addr = some bytes)
    (hv : opd 0 r p = some v)
    (next : Walk e n (pc+1) m ((x,1)::r) tail) :
    Walk e (n+1) pc m r (observe pc bytes (Phase.odd .parity v) :: tail) := by
  let i : Instr Reg := .waitLoop .acquire .cta x a .parity p [] x false (some (.imm 10000000))
  let odd := Phase.odd .parity v
  have step (s : State) (hs : At (fun _ => True) s pc m r) (u : Told) (d : Pick) :
      Instr.step e s u d i =
        some (⟨[[.acc ⟨bytes, .read (.strong .relaxed .cta) (.test (.parity odd)) (u.own 0)⟩],
                [.acc ⟨bytes, .read (.strong .acquire .cta) (.wait (.parity odd)) (u.own 1)⟩]],[]⟩,
          (s.set x 1).adv) := by
    have done : (Exits e x false (s.set x 1) && (some (s.set x 0)).any (!Exits e x false ·)) = true := by
      simp [Exits,Guard.eval,TState.val,TState.set]
    change ((s.val e a).bind fun A => (e.mbar (.sp .shared) A).bind fun ls =>
      (guard ((Exits e x false (s.set x 1) && (some (s.set x 0)).any (!Exits e x false ·)) = true) :
        Option Unit).bind fun _ => (s.val e p).bind fun B =>
        some ((⟨[[.acc ⟨ls,.read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity B))) (u.own 0)⟩],
          [.acc ⟨ls,.read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity B))) (u.own 1)⟩]],[]⟩ :
            StepOut L), (s.set x 1).adv)) = _
    rw [hs.kn.opd text ha,Option.bind_some,mem,Option.bind_some,done,hs.kn.opd text hv]
    rfl
  refine act text hp line (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s out z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨_,_,rfl⟩,fun _ => ⟨_,_,(hs.set _ _).next,next⟩⟩

theorem arrive {z : Src Reg} {tx : Nat} (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.arrive (.strong (.relaxed,.release) .cta)
      (.sp .shared) x a p z))
    (ha : opd 0 r a = some addr) (mem : e.mbar (.sp .shared) addr = some bytes)
    (one : opd 0 r p = some 1) (expect : opd 0 r z = some tx) (fit : tx < 2^32)
    (next : ∀ y, Walk e n (pc+1) m ((x,y)::r) tail) :
    Walk e (n+1) pc m r (release pc bytes tx :: tail) := by
  let i : Instr Reg := .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) x a p z
  have step (s : State) (hs : At (fun _ => True) s pc m r) (u : Told) (d : Pick) :
      Instr.step e s u d i = some (⟨[[.acc ⟨bytes,.rmw (.strong (.relaxed,.release) .cta)
        (.mb 1 tx) (some .ret) (u.own 0)⟩]],[]⟩,
        (s.set x (Phase.state (u.own 0) (d.num 0))).adv) := by
    simp only [i,Instr.step,hs.kn.opd text ha,hs.kn.opd text one,hs.kn.opd text expect,Nat.mod_eq_of_lt fit,mem,
      show mbCount (1 % 2^32) = some ⟨1,by decide⟩ from rfl,Option.bind_eq_bind,Option.bind_some]
    try rfl
  refine act text hp line (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s out z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨_,rfl⟩,fun _ => ⟨_,_,(hs.set _ _).next,next _⟩⟩

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.wait
#print axioms Lachesis.FA4SplitContext.Tile.arrive
