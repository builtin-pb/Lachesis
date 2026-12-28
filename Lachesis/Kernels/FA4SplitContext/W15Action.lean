import Kernels.FA4SplitContext.W15Rules
import Kernels.FA4SplitContext.W15Zone

/-! # Certifying one step that touches the mailbox -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j n h pc k m n' h' : Nat} {s z : State} {rec : Record}
  {b b' : Regs} {ds : List Nat} {op : Instr Reg} {item : Entry Location}
  (ht : t.1.val = 1)
include ht

theorem action (bound : Nat.blt pc 5309)
    (code : forward.line pc = (none,op))
    (can : ∀ s, At (fun _ => True) s pc s.meets b → Can (S.prog.env t) s op)
    (did : ∀ s r z, At (fun _ => True) s pc s.meets b → Took (S.prog.env t) s op r z →
      item.shape 0 r ∧ z.pc = pc+1 ∧ Knows z b')
    (last : ∀ {i r}, Ready H t i n h → item.shape 0 r → Legal H t i r)
    (step : ∀ {i r}, Ready H t i n h → item.shape 0 r →
      (H.runs t)[i]? = some r → H.Visible t i r → Ready H t (i+1) n' h')
    (next : Proof H t n' h' m (pc+1) b') : Proof H t n h m pc b := by
  intro s eq kn j Q i r k le path
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch (Tile.text H ht) bound code
  have go {w y} (h : Next (S.prog.env t) s w y) :=
    did _ _ _ at_ (took line rfl (Combine.Control.real h ((can _ at_).valid line rfl)))
  cases path with
  | here _ h => exact last Q (go h).1
  | more _ h hr vis rest =>
    obtain ⟨sh,eq',kn'⟩ := go h
    exact next eq' kn' (step Q sh hr vis) (Nat.le_of_succ_le le) rest

variable {x addr v : Nat} {r : Regs} {a' p' : Src Reg} {bytes : List Location}


theorem watch (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.waitLoop .acquire .cta x a' .parity p' [] x false (some (.imm 10000000))))
    (ha : opd 0 r a' = some addr) (mem : (S.prog.env t).mbar (.sp .shared) addr = some bytes)
    (hv : opd 0 r p' = some v)
    (last : ∀ {j b}, Ready H t j n h →
      (Tile.observe pc bytes (Phase.odd .parity v)).shape 0 b → Legal H t j b)
    (proceed : ∀ {j b}, Ready H t j n h →
      (Tile.observe pc bytes (Phase.odd .parity v)).shape 0 b →
      (H.runs t)[j]? = some b → H.Visible t j b → Ready H t (j+1) n' h')
    (next : Proof H t n' h' m (pc+1) ((x,1)::r)) : Proof H t n h m pc r := by
  let e := S.prog.env t
  have text : OfText e forward.line 5309 0 := Tile.text H ht
  let i : Instr Reg := .waitLoop .acquire .cta x a' .parity p' [] x false (some (.imm 10000000))
  let odd := Phase.odd .parity v
  have step (s : State) (hs : At (fun _ => True) s pc s.meets r) (u : Told) (d : Pick) :
      Instr.step e s u d i =
        some (⟨[[.acc ⟨bytes, .read (.strong .relaxed .cta) (.test (.parity odd)) (u.own 0)⟩],
                [.acc ⟨bytes, .read (.strong .acquire .cta) (.wait (.parity odd)) (u.own 1)⟩]],[]⟩,
          (s.set x 1).adv) := by
    have done : (Exits e x false (s.set x 1) && (some (s.set x 0)).any (!Exits e x false ·)) = true := by
      simp [Exits,Guard.eval,TState.val,TState.set]
    change ((s.val e a').bind fun A => (e.mbar (.sp .shared) A).bind fun ls =>
      (guard ((Exits e x false (s.set x 1) && (some (s.set x 0)).any (!Exits e x false ·)) = true) :
        Option Unit).bind fun _ => (s.val e p').bind fun B =>
        some ((⟨[[.acc ⟨ls,.read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity B))) (u.own 0)⟩],
          [.acc ⟨ls,.read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity B))) (u.own 1)⟩]],[]⟩ :
            StepOut Location), (s.set x 1).adv)) = _
    rw [hs.kn.opd text ha,Option.bind_some,mem,Option.bind_some,done,hs.kn.opd text hv]
    rfl
  refine action ht (item:=Tile.observe pc bytes (Phase.odd .parity v)) hp line
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_ last proceed next
  rintro s out y hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨_,_,rfl⟩,(hs.set x 1).next.pc,(hs.set x 1).next.kn⟩

theorem signal {z : Src Reg} {tx : Nat} (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.arrive (.strong (.relaxed,.release) .cta)
      (.sp .shared) x a' p' z))
    (ha : opd 0 r a' = some addr) (mem : (S.prog.env t).mbar (.sp .shared) addr = some bytes)
    (one : opd 0 r p' = some 1) (expect : opd 0 r z = some tx) (fit : tx < 2^32)
    (last : ∀ {j b}, Ready H t j n h →
      (Tile.release pc bytes tx).shape 0 b → Legal H t j b)
    (proceed : ∀ {j b}, Ready H t j n h →
      (Tile.release pc bytes tx).shape 0 b →
      (H.runs t)[j]? = some b → H.Visible t j b → Ready H t (j+1) n' h')
    (save : x ∉ r.map Prod.fst)
    (next : Proof H t n' h' m (pc+1) r) : Proof H t n h m pc r := by
  let e := S.prog.env t
  have text : OfText e forward.line 5309 0 := Tile.text H ht
  let i : Instr Reg := .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) x a' p' z
  change e.mbar (.sp .shared) addr = some bytes at mem
  have step (s : State) (hs : At (fun _ => True) s pc s.meets r) (u : Told) (d : Pick) :
      Instr.step e s u d i = some (⟨[[.acc ⟨bytes,.rmw (.strong (.relaxed,.release) .cta)
        (.mb 1 tx) (some .ret) (u.own 0)⟩]],[]⟩,
        (s.set x (Phase.state (u.own 0) (d.num 0))).adv) := by
    simp only [i,Instr.step,hs.kn.opd text ha,hs.kn.opd text one,hs.kn.opd text expect,Nat.mod_eq_of_lt fit,mem,
      show mbCount (1 % 2^32) = some ⟨1,by decide⟩ from rfl,Option.bind_eq_bind,Option.bind_some]
    try rfl
  refine action ht (item:=Tile.release pc bytes tx) hp line
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_ last proceed next
  rintro s out y hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨⟨_,rfl⟩,congrArg (·+1) hs.pc,?_⟩
  intro d' v hv
  have ne : d' ≠ x := by
    rintro rfl
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
    apply save
    rw [eq]; simp
  simpa [TState.adv,TState.set,ne,Ne.symm ne] using hs.kn hv

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.signal
