import Kernels.FA4SplitContext.InitPath
import Kernels.FA4SplitContext.CombineProtect

/-! # Register state after the compulsory forward argument prefix

Every later record that could access shared data, barrier zero or
global memory has already seen all 25 argument lines and three
broadcasts. Neither the other blocks' decisions nor memory read by the
body of forward enters this argument. -/
namespace Lachesis.FA4SplitContext.Tile.Seed
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {i j pc k m : Nat} {y : Ev Location} {rs : Regs}

/-- Records that could matter to confinement. -/
def Quiet (r : Record) := r.unit = [] ∧ ∀ st ∈ r.own, ∀ e ∈ st, ∀ l ∈ e.fp,
  (∃ n off, l.2 = .byte n none off) ∨ (∃ x w μ m, l.2 = .meet x w μ m)

def AtStep (H : History c S p f a) (t : S.Thread) (i j pc m : Nat) (rs : Regs) :=
  ∃ s z, At (fun _ => True) s pc m rs ∧ j ≤ i ∧ Issues (S.prog.env t) s ((H.runs t).drop j) z

variable (H : History c S p f a) {d : H.E}
  (ev : H.X.ev d = .own t (t,i) k y) (use : ∀ r, (H.runs t)[i]? = some r → ¬ Quiet r)
include H ev use

theorem before {op : Instr Reg} {pc' m' : Nat} {after : Regs}
    (at_ : AtStep H t i j pc m rs)
    (line : (S.prog.env t).code[pc]? = some (none,op))
    (can : ∀ s, At (fun _ => True) s pc m rs → Can (S.prog.env t) s op)
    (did : ∀ s r z, At (fun _ => True) s pc m rs → Took (S.prog.env t) s op r z →
      Quiet r ∧ ((H.runs t)[j]? = some r → H.Visible t j r → At (fun _ => True) z pc' m' after)) :
    AtStep H t i (j+1) pc' m' after := by
  obtain ⟨s,z,state,le,run⟩ := at_
  obtain ⟨i',l,eq,hx⟩ := H.own ev
  have idx : i' = i := (Prod.mk.inj eq.symm).2
  subst i'
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp hx
  have bound := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  have recd := List.getElem?_eq_getElem bound
  rw [List.drop_eq_getElem_cons bound] at run
  obtain ⟨s',step,rest⟩ := run
  have fetch : (S.prog.env t).code[s.pc]? = some (none,op) := state.pc.symm ▸ line
  have valid := Combine.Control.real step ((can s state).valid fetch rfl)
  obtain ⟨no,next⟩ := did _ _ _ state (took fetch rfl valid)
  have lt : j < i := le.lt_of_ne (by intro eq; subst j; exact use _ recd no)
  exact ⟨_,_,next recd (H.visible_before ev lt recd),lt,rest⟩

theorem cursor (ht : t.1.val = 1) : AtStep H t i 2 0 0 (initial t.2.2.val t.2.1.val c.grid) := by
  have start : AtStep H t i 0 5309 0 (initial t.2.2.val t.2.1.val c.grid) := by
    obtain ⟨z,run⟩ := H.issued.1 t
    exact ⟨_,_,beginAt H ht,Nat.zero_le _,run⟩
  have next : AtStep H t i 1 5310 0 (initial t.2.2.val t.2.1.val c.grid) := by
    refine before H ev use (op:=.asyncWait .start) start
      ((lateText H ht).code (pc:=5309) rfl) (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
    rintro s r z hs ⟨_,_,step⟩
    cases step
    exact ⟨by simp [Quiet,Ev.fp],fun _ _ => hs.next⟩
  refine before H ev use (op:=.bra 0) next
    ((lateText H ht).code (pc:=5310) rfl) (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨_,_,step⟩
  cases step
  exact ⟨by simp [Quiet],fun _ _ => ⟨rfl,hs.mt,hs.kn,trivial⟩⟩

variable (ht : t.1.val = 1)
include ht

theorem alu {o : AluOp} {x v : Nat} {xs : List (Src Reg)} {vs : List Nat}
    (prev : AtStep H t i j pc m rs)
    (hp : Nat.blt pc 5309 = true)
    (hc : forward.line pc = (none,.alu o x xs))
    (args : vals 0 rs xs = some vs)
    (arity : xs.length = o.arity) (quiet : o.unspec vs = none)
    (eq : o.apply vs = v) :
    AtStep H t i (j+1) (pc+1) m ((x,v)::rs) := by
  have text := Tile.text H ht
  refine before H ev use prev ((text.code hp).trans (congrArg some hc))
    (fun _ hs => alu_can text hs args arity ((gives_apply quiet).2 eq.symm)) ?_
  intro s r z hs took
  obtain ⟨rfl,w,gives,hy⟩ := alu_did text hs args arity took
  rw [(gives_apply quiet).1 gives,eq] at hy
  exact ⟨by simp [Quiet], fun _ _ => hy⟩

end Lachesis.FA4SplitContext.Tile.Seed
