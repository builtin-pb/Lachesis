import Kernels.FA4SplitContext.W15Inspect

/-! # Following the guards and arithmetic that determine the mailbox payload -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
open Combine.Control (real targets)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {s z : State} {i n hh m cap pc j x v : Nat} {b : Regs}
  {o : AluOp} {as : List (Src Nat)} {ns : List Nat}
  (ht : t.1.val = 1)
include ht

theorem alu (bound : Nat.blt pc 5309)
    (code : forward.line pc = (none,.alu o x as))
    (src : vals 0 b as = some ns) (len : as.length = o.arity)
    (sure : o.unspec ns = none) (eval : o.apply ns = v)
    (next : Proof H t n hh cap (pc+1) ((x,v)::b)) : Proof H t n hh cap pc b := by
  intro s eq kn l Q i r m le path
  have text := Tile.text H ht
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch text bound code
  cases path with
  | here live h => exact .other (clear rfl line h)
  | more _ h hr _ rest =>
    have q := silent_step Q hr (clear rfl line h)
    have valid := real h ((alu_can text at_ src len ((gives_apply sure).2 eval.symm)).valid line rfl)
    obtain ⟨_,w,gives,hy⟩ := alu_did text at_ src len (took line rfl valid)
    rw [(gives_apply sure).1 gives,eval] at hy
    exact next hy.pc hy.kn q (Nat.le_of_succ_le le) rest

theorem branch (bound : Nat.blt pc 5309)
    (code : forward.line pc = (some (x,true),.bra j))
    (loc : b.lookup x = some v)
    (yes : v ≠ 0 → Proof H t n hh cap j b)
    (no : v = 0 → Proof H t n hh cap (pc+1) b) : Proof H t n hh cap pc b := by
  intro s eq kn l Q i r m le path
  have text := Tile.text H ht
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch text bound code
  cases path with
  | here live h => exact .other (clear rfl line h)
  | more _ h hr _ rest =>
    have q := silent_step Q hr (clear rfl line h)
    let future := if v = 0 then pc+1 else j
    have steps (u d) : step (S.prog.env t) s u d (some (x,true)) (.bra j) =
        some (⟨[],[]⟩,{s with pc:=future}) := by
      by_cases pred : v = 0 <;> simp [step,at_.guard loc,eq,future,Instr.step,TState.adv,pred]
    have valid := real h (by
      refine ⟨⟨[],[]⟩,{s with pc:=future},?_⟩
      unfold Valid
      rw [line]
      exact ⟨.all,.all,steps ..⟩)
    unfold Valid at valid
    rw [line] at valid
    obtain ⟨u,d,st⟩ := valid
    rw [steps u d] at st
    cases st
    by_cases pred : v = 0
    · exact no pred (s:={s with pc:=future}) (if_pos pred) kn q (Nat.le_of_succ_le le) rest
    exact yes pred (s:={s with pc:=future}) (if_neg pred) kn q (Nat.le_of_succ_le le) rest

theorem fork (bound : Nat.blt pc 5309)
    (code : forward.line pc = (some (x,true),.bra j))
    (yes : Proof H t n hh cap j b)
    (no : Proof H t n hh cap (pc+1) b) : Proof H t n hh cap pc b := by
  intro s eq kn l Q i r m le path
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch (Tile.text H ht) bound code
  cases path with
  | here live h => exact .other (clear rfl line h)
  | @more _ _ y _ _ _ h hr _ rest =>
    have q := silent_step Q hr (clear rfl line h)
    obtain ⟨jump,keep⟩ := Tile.edge H ht line h
    simp only [targets,eq,List.mem_cons,List.not_mem_nil,or_false] at jump
    have data : Knows y b := by
      intro d w hh
      rw [keep d (by simp [Instr.dsts])]
      exact kn hh
    rcases jump with past|go|end_
    · exact no past data q (Nat.le_of_succ_le le) rest
    · exact yes go data q (Nat.le_of_succ_le le) rest
    exact (end_code ht end_ rest).elim


theorem jump (bound : Nat.blt pc 5309) (code : forward.line pc = (none,.bra j))
    (next : Proof H t n hh cap j b) : Proof H t n hh cap pc b := by
  intro s eq kn l Q i r m le path
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch (Tile.text H ht) bound code
  cases path with
  | here live h => exact .other (clear rfl line h)
  | more _ h hr _ rest =>
    have q := silent_step Q hr (clear rfl line h)
    have can : Can (S.prog.env t) s (.bra j) := ⟨.all,.all,_,_,rfl⟩
    obtain ⟨_,_,st⟩ := took line rfl (real h (can.valid line rfl))
    cases st
    exact next (s:={s with pc:=j}) rfl kn q (Nat.le_of_succ_le le) rest

theorem halt : Proof H t n hh cap 5307 b := by
  intro s eq kn l Q i r m le path
  have line : (S.prog.env t).code[s.pc]? = some (none,.exit) := by
    rw [eq]; exact (Tile.text H ht).code rfl
  cases path with
  | here live h => exact .other (clear rfl line h)
  | more _ h _ _ rest =>
    have can : Can (S.prog.env t) s .exit := ⟨.all,.all,_,_,rfl⟩
    obtain ⟨_,_,st⟩ := took line rfl (real h (can.valid line rfl))
    cases st
    exact (end_code ht (by
      change (S.prog.env t).code.length = 5311
      rw [(Tile.code H ht).1,forward.body]; simp) rest).elim

end Lachesis.FA4SplitContext.W15.Check
