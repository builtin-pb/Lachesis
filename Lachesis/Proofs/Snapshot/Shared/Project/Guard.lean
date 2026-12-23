import Proofs.Snapshot.Shared.Project.Gap
import Proofs.Snapshot.Shared.Project.Stretch

/-! # Branches selected by known operands between mandatory meetings -/

namespace Lachesis.Project.Frontier
open Warp Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {p q i j m c d v : Nat} {g : Guard Nat}

omit [DecidableEq L] in
theorem unique (a : Frontier x i p m c) (b : Frontier x j p m c) (live : i < rs.length) :
    j = i := by
  rcases lt_trichotomy j i with lt | eq | gt
  · exact ((a.before lt (by omega)).ne (b.active (by omega)).1).elim
  · exact eq
  exact ((b.before gt live.le).ne (a.active live).1).elim

omit [DecidableEq L] in
theorem alu {op : AluOp} {args : List (Src Nat)} {vs : List Nat} {on : Bool}
    (f : Frontier x i p m c) (line : e.code[p]? = some (g,.alu op d args))
    (cond : i < rs.length → Guard.eval e (x.st i) g = some on)
    (operands : i < rs.length → args.mapM ((x.st i).val e) = some vs)
    (arity : args.length = op.arity := by rfl)
    (det : op.unspec vs = none := by rfl) :
    Frontier x (i+1) (p+1) m c ∧
      (i < rs.length → (x.st (i+1)).regs =
        (if on then (x.st i).set d (op.apply vs) else x.st i).regs) := by
  suffices go : i < rs.length → x.st (i+1) =
      (if on then (x.st i).set d (op.apply vs) else x.st i).adv by
    refine ⟨f.next (by omega) le_rfl ?_,fun h => by rw [go h]; rfl⟩
    intro lt
    obtain ⟨pc,k⟩ := f.active lt
    rw [go lt]
    split <;> exact ⟨congrArg Nat.succ pc,k.clean,k.word,k.round,k.eligible⟩
  intro lt
  obtain ⟨pc,k⟩ := f.active lt
  rw [← pc] at line
  have step := x.step (List.getElem?_eq_getElem lt)
  exact step.alu line k.clean (cond lt) (operands lt) arity det

theorem jump (f : Frontier x i p m c) (start : x.st 0 = e.start)
    (line : e.code[p]? = some (some (d,true),.bra q))
    (read : i < rs.length → (x.st i).regs d = some v)
    (lt : p < q) :
    Frontier x (i+1) (if v = 0 then p+1 else q) m c := by
  apply f.next (by split <;> omega) le_rfl
  intro live
  obtain ⟨pc,k⟩ := f.active live
  refine ⟨(x.jump start line pc (read live) live).1,?_⟩
  rw [← pc] at line
  exact k.preserve line rfl (x.step (List.getElem?_eq_getElem live))

theorem frame {o : Instr Nat} (f : Frontier x i p m c)
    (line : e.code[p]? = some (g,o)) (keep : d ∉ Instr.dsts o) (live : i < rs.length) :
    (x.st (i+1)).regs d = (x.st i).regs d := by
  obtain ⟨_,_,whereAt,_,pr⟩ := (x.step (List.getElem?_eq_getElem live)).frame
  rw [(f.active live).1] at whereAt
  cases whereAt.symm.trans line
  exact pr _ keep

theorem beyond (f : Frontier x i p m c) (once : Interval.check ⟨0,p-1,[]⟩ e.code)
    (after : i ≤ j) (live : j < rs.length) : p ≤ (x.st j).pc := by
  by_cases z : p = 0
  · omega
  have pc := (f.active (by omega)).1
  have := x.past_head (k := i) once (by omega) after live.le
  omega

end Lachesis.Project.Frontier
