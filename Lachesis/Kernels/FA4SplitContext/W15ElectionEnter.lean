import Kernels.FA4SplitContext.W15ElectionOpen
import Kernels.FA4SplitContext.W15ElectionRoute

/-! # The lane reaching a seventh meeting entered both scan loops' code -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow
open Combine.Control (real)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m i k j n pc x v d : Nat} {o : Offer} {ins : Offers}
  {s : State} {b : Regs} {op : AluOp} {as : List (Src Nat)} {ns : List Nat}

def core (c : FA4SplitContext.Call) (x : Nat) : Regs := [(1,x),(3,c.grid),(43,15)]

variable {Q : Prop}
def Continue (Q : Prop) (H : History c S p f a) (t : S.Thread) (m i : Nat) (o : Offer)
    (pc n : Nat) (b : Regs) : Prop :=
  ∀ ⦃j s⦄, Journey H t m i o j s → At (fun _ => True) s pc n b → Q

abbrev Enter (H : History c S p f a) (t : S.Thread) (m i : Nat) (o : Offer) :=
  Continue (
    ∃ j s, Journey H t m i o j s ∧ At (fun _ => True) s 370 6 (core c t.2.1.val) ) H t m i o

namespace Enter
theorem alu (bound : Nat.blt pc 5309) (code : forward.line pc = (none,.alu op x as))
    (src : vals 0 b as = some ns) (len : as.length = op.arity)
    (sure : op.unspec ns = none) (eval : op.apply ns = v)
    (next : Continue Q H t m i o (pc+1) n ((x,v)::b)) : Continue Q H t m i o pc n b := by
  intro j s P hs
  have text := Tile.text H P.ht
  have line := hs.fetch text bound code
  obtain ⟨r,z,_,h,⟨_,bad,_⟩|rest⟩ := P.one
  · rw [(Tile.line_of H P.ht line).2] at bad; contradiction
  have valid := real h ((alu_can text hs src len ((gives_apply sure).2 eval.symm)).valid line rfl)
  obtain ⟨_,w,gives,hy⟩ := alu_did text hs src len (took line rfl valid)
  rw [(gives_apply sure).1 gives,eval] at hy
  exact next rest hy

theorem branch (bound : Nat.blt pc 5309) (code : forward.line pc = (some (x,true),.bra d))
    (loc : b.lookup x = some v)
    (next : Continue Q H t m i o (if v=0 then pc+1 else d) n b) : Continue Q H t m i o pc n b := by
  intro j s P hs
  have line := hs.fetch (Tile.text H P.ht) bound code
  obtain ⟨r,z,_,h,⟨_,bad,_⟩|rest⟩ := P.one
  · rw [(Tile.line_of H P.ht line).2] at bad; contradiction
  let future := if v = 0 then pc+1 else d
  have steps (u a) : step (S.prog.env t) s u a (some (x,true)) (.bra d) =
      some (⟨[],[]⟩,{s with pc:=future}) := by
    by_cases pred : v = 0 <;> simp [step,hs.guard loc,hs.pc,future,Instr.step,TState.adv,pred]
  have valid := real h (by
    refine ⟨⟨[],[]⟩,{s with pc:=future},?_⟩
    unfold Valid
    rw [line]
    exact ⟨.all,.all,steps ..⟩)
  unfold Valid at valid
  rw [line] at valid
  obtain ⟨u,a,st⟩ := valid
  rw [steps u a] at st
  cases st
  exact next rest ⟨rfl,hs.mt,hs.kn,trivial⟩

theorem pass {fop : Instr Reg} (bound : Nat.blt pc 5309) (code : forward.line pc = (none,fop))
    (upper : n < m) (ds : fop.dsts = [])
    (step : Combine.Control.targets pc 5311 fop = [pc+1,5311])
    (meeting : fop.mask.isSome = true → ∀ y : State, Can (S.prog.env t) y fop)
    (next : Continue Q H t m i o (pc+1) (n+if fop.mask.isSome then 1 else 0) b) :
    Continue Q H t m i o pc n b := by
  intro j s P hs
  have line := hs.fetch (Tile.text H P.ht) bound code
  obtain ⟨r,z,_,h,⟨eq,_⟩|rest⟩ := P.one
  · exact (upper.ne (hs.mt.symm.trans eq)).elim
  obtain ⟨mem,keep⟩ := Tile.edge H P.ht line h
  rw [hs.pc,step] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with pc'|end_
  · refine next rest ⟨pc',?_,?_,trivial⟩
    · rw [←hs.mt]
      cases hm : fop.mask.isSome
      · have no : ¬∃ l o ins, Warp.MeetR r l o ins := by
          rintro ⟨l,w,ins,hx⟩
          have bad := (met H P.ht h hx).1
          rw [(Tile.line_of H P.ht line).2] at bad
          exact Bool.noConfusion (hm.symm.trans bad)
        rw [(Warp.next_meets h).1,if_neg no]
        rfl
      obtain ⟨_,_,hc,facts⟩ := Warp.stepFacts (real h ((meeting hm s).valid line rfl))
      cases Option.some.inj (hc.symm.trans line)
      rw [facts.meets,if_pos ⟨rfl,hm⟩]
      rfl
    intro d w hw
    rw [keep d (by simp [ds])]
    exact hs.kn hw
  obtain ⟨_,_,_,ne,_⟩ := rest.one
  have no := (Tile.decoded_step H P.ht ne).1
  omega

include H in
theorem arrive (ht : t.1.val = 1) (s : State) :
    Can (S.prog.env t) s (.bar (.imm 0) (.imm 0) .sync) := by
  let e := S.prog.env t
  let op : Instr Reg := .bar (.imm 0) (.imm 0) .sync
  have wt : Lachesis.weight e = 1 := by unfold Lachesis.weight; unfold e; rw [(Tile.units H ht).1]; split <;> rfl
  have action (u : Told) (d : Pick) :
      Instr.step e s u d op = meetStep e s op 0 false u d
      (barEvs (e.bar 0) (0,none) 0 e.ctaSize 1 true (u.own 2) (u.own 3)) (some s) (ArgOk 0 u.ins) := by
    change ((s.barId e (.imm 0)).bind fun id => (some (0:Nat)).bind fun kk =>
      (e.barCount (kk % 2^32) true).bind fun cnt => _) = _
    rw [wt]
    rfl
  refine ⟨.all,.all,?_⟩
  rw [action]
  simp only [meetStep,show op.mask = some (.imm full) from rfl,
    show s.val e (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
    guard,Prepare.allLanes,↓reduceIte,Option.pure_def]
  exact ⟨_,_,rfl⟩

include H in
theorem adjust (ht : t.1.val = 1) (s : State) : Can (S.prog.env t) s .setmaxnreg := by
  have word := (Tile.units H ht).2.2
  refine ⟨.all,.all,?_⟩
  simp only [Instr.step,word,Option.bind_eq_bind,Option.bind_some,meetStep,
    show (Instr.setmaxnreg (R:=Reg)).mask = some (.imm full) from rfl,
    show s.val (S.prog.env t) (.imm full) = some full from rfl,guard,Prepare.allLanes,↓reduceIte,
    Option.pure_def]
  exact ⟨_,_,rfl⟩

end Enter
end Lachesis.FA4SplitContext.W15.Uniform
