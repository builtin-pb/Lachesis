import Kernels.FA4SplitContext.TileWait
import Kernels.FA4SplitContext.TileRegion
import Kernels.FA4SplitContext.TileExchange
import Kernels.FA4SplitContext.PrepareRead

/-! # The only writer of the end reply -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {n m : Nat} {r : Regs} {tail : List (Entry L)}
  {B : Nat → Nat → List L} {winner : Fin 32}
  (text : OfText e forward.line 5309 0)

include text in
set_option maxHeartbeats 1400000 in
theorem elect {pc x y : Nat} (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.elect x y (.imm full)))
    (pick : e.elected full = some winner)
    (next : Walk e n (pc+1) (m+1)
      ((y,ind (winner = e.lane))::(x,winner.val)::r) tail) :
    Walk e (n+1) pc m r (exchange e pc (fun _ => 0) :: tail) := by
  let i : Instr Reg := .elect x y (.imm full)
  let after := fun s : State => (s.set x winner.val).set y (ind (winner = e.lane))
  have step (s : State) (u : Told) (d : Pick) : Instr.step e s u d i =
      meetStep e s i 0 false u d [] (some (after s)) := by
    change ((e.elected full).bind fun _ => _) = _
    rw [pick]
    rfl
  refine act text hp line (fun s _ => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s]
    simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val e (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit e.lane = true from allLanes _,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s out z hs ⟨u,d,h⟩
  rw [step s] at h
  simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val e (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit e.lane = true from allLanes _,↓reduceIte,Option.pure_def,
    show full % 2^32 = full from rfl,List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at h
  have head : (out.own[0]?).bind (·[0]?) = some (meetEv e s full 0 u.ins) := by
    rw [← h.1]
    cases eq : MeetOk s u.ins <;> rfl
  constructor
  · refine ⟨s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases eq : MeetOk s u.ins
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inl rfl
  intro reply
  change heard pc (fun _ => 0) out at reply
  have all := reply _ _ u.ins head
  have ready : MeetOk s u.ins = true := by
    simp only [MeetOk,Offers.all,List.all_eq_true]
    intro j _
    simp [all,hs.pc]
  rw [ready,if_pos rfl] at h
  rw [← h.2]
  refine ⟨pc+1,(y,ind (winner = e.lane))::(x,winner.val)::r,?_,next⟩
  exact ⟨hs.next.pc,congrArg (· + 1) hs.mt,((hs.set _ _).set _ _).kn,trivial⟩

def written (B : Nat → Nat → List L) (batch : Nat) : Entry L where
  pc := 731
  shape _ out := out = ⟨[[.acc ⟨B 2384 4,.write .weak 0⟩,.acc ⟨B 2388 4,.write .weak 0⟩,
    .acc ⟨B 2392 4,.write .weak batch⟩,.acc ⟨B 2396 4,.write .weak 0⟩]],[]⟩

include text in
theorem publish (box : Mail e B) {batch : Nat} (fit : batch < 2^32)
    (dst : r.lookup 37 = some 1024) (m0 : r.lookup 587 = some 0)
    (m1 : r.lookup 588 = some 0) (m2 : r.lookup 369 = some batch) (m3 : r.lookup 635 = some 0)
    (next : Walk e n 732 m r tail) :
    Walk e (n+1) 731 m r (written B batch :: tail) := by
  let xs : List (Src Reg) := [.reg 587,.reg 588,.reg 369,.reg 635]
  let i : Instr Reg := .st .weak (.sp .shared) 4 (.disp 37 32 2384) xs
  have step (s : State) (hs : At (fun _ => True) s 731 m r) (u : Told) (d : Pick) :
      Instr.step e s u d i = some (⟨[[.acc ⟨B 2384 4,.write .weak 0⟩,.acc ⟨B 2388 4,.write .weak 0⟩,
        .acc ⟨B 2392 4,.write .weak batch⟩,.acc ⟨B 2396 4,.write .weak 0⟩]],[]⟩,s.adv) := by
    have dst' : opd 0 r (.disp 37 32 2384) = some 3408 := by rw [opd,dst]; rfl
    have data : vals 0 r xs = some [0,0,batch,0] := by simp [xs,vals,opd,m0,m1,m2,m3]
    simp only [i,Instr.step,hs.kn.opd text dst',show xs.length = 4 from rfl,box.words,
      hs.kn.opds text data,Option.bind_eq_bind,Option.bind_some]
    change some ((⟨[[.acc ⟨B 2384 4,.write .weak 0⟩,.acc ⟨B 2388 4,.write .weak 0⟩,
        .acc ⟨B 2392 4,.write .weak (batch%2^32)⟩,.acc ⟨B 2396 4,.write .weak 0⟩]],[]⟩ : StepOut L),s.adv) = _
    rw [Nat.mod_eq_of_lt fit]
  refine act text rfl (i:=i) rfl (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s out z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

def leave : Entry L := {pc:=5307, shape := fun _ out => out = ⟨[[.exit]],[]⟩}

include text in
theorem exit : Walk e (n+2) 5307 m r [leave] := by
  refine act text rfl (i:=.exit) rfl (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s out z hs ⟨_,_,h⟩
  cases h
  refine ⟨rfl,fun _ => ⟨e.code.length,[],⟨rfl,hs.mt,nofun,trivial⟩,?_⟩⟩
  intro t ht
  have done : Exited e t := by simp [Exited,ht.pc]
  exact .inl ⟨⟨rfl,done⟩,Exited.stuck done⟩

include text in
set_option maxRecDepth 16384 in
theorem drain (box : Mail e B) {parity : Nat}
    (phase : r.lookup 466 = some parity) (word : r.lookup 137 = some 3400)
    (warp : r.lookup 43 = some 15) :
    Walk e (n+9) 742 m r [observe 742 (B 2376 8) (Phase.odd .parity parity),leave] := by
  have addr : opd 0 r (.disp 137 32 0) = some 3400 := by rw [opd,word]; rfl
  refine wait (pc:=742) text rfl rfl addr box.empty phase ?_
  refine Go.jump (pc:=743) text rfl rfl ?_
  refine Go.sel (b':=[(43,15)]) ⟨by simp [List.lookup_cons,warp],trivial⟩ ?_
  refine Go.alu (pc:=2163) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=2164) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=3318) (w:=12) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3319) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=3320) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact exit text

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.elect
#print axioms Lachesis.FA4SplitContext.Tile.drain
