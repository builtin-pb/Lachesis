import Proofs.Router.Code

/-! # Operand reads, scalar instructions and register-only control transfers -/

namespace Lachesis.Router
open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {s : State}
  {pc m k δ x v : Nat} {b : Regs} {a : Src Reg}

/-- The launch has window zero. Use the model's operand reader with
the register bindings of the cut. -/
def operand (y : Challenge ℓ d) (b : Regs) : Src Reg → Option Nat :=
  TState.val {y.env with window := 0} {pc := 0, regs := fun x => b.lookup x}

theorem Knows.operand (y : Challenge ℓ d) (h : Knows s b) (he : Router.operand y b a = some v) :
    s.val y.env a = some v := by
  cases a with
  | reg => exact h he
  | imm => exact he
  | shared => simpa only [Router.operand,TState.val, y.window,Nat.zero_add] using he
  | disp r w k =>
    cases hr : b.lookup r with
    | none => simp [Router.operand,TState.val,hr] at he
    | some n => simpa [Router.operand,hr,TState.val,h hr] using he

variable {as : List (Src Reg)} {ns : List Nat} {o : AluOp}

theorem Knows.operands (y : Challenge ℓ d) (h : Knows s b)
    (he : as.mapM (Router.operand y b) = some ns) : as.mapM (s.val y.env) = some ns := by
  induction as generalizing ns with
  | nil => exact he
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at he
    obtain ⟨n,hn,xs,hx,rfl⟩ := he
    simp [h.operand y hn,ih hx]

/-- Only singleton BF16 conversions are needed beyond AluTotal's formats.
A NaN result can always take the BF16 canonical NaN. -/
theorem bf16_gives (src : CvtSrc) (a : Nat) :
    ∃ v, AluOp.gives (.fcvt src Float.bf16 1 1 .rn false false false) [a] v := by
  let op := AluOp.fcvt src Float.bf16 1 1 .rn false false false
  cases hu : op.unspec [a] with
  | none => exact ⟨op.apply [a],by rw [AluOp.gives,show AluOp.unspec _ _ = _ from hu]; exact beq_self_eq_true _⟩
  | some p =>
    refine ⟨Float.bf16.canon,?_⟩
    change op.gives [a] _ = true
    simp only [AluOp.gives,hu]
    simp only [op,AluOp.unspec,AluOp.lanes,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      show List.range 1 = [0] by rfl,List.map_cons,List.map_nil] at hu
    generalize Float.Fmt.round _ _ _ _ _ = r at hu
    cases r <;> simp at hu
    subst p
    decide +kernel

namespace Point

theorem alu (h : Point y pc m k δ b) (hc : instruction pc = (none,.alu o x as))
    (ha : as.mapM (operand y b) = some ns) (hlen : as.length = o.arity)
    (ht : ∃ n, o.gives ns n) (hp : pc < 692) (hb : pc + δ ≤ 800) :
    ∃ n, o.gives ns n ∧ Point y (pc+1) m k δ ((x,n)::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← hs.place] at hl
  have he := hr.operands y ha
  obtain ⟨n,hn⟩ := ht
  have can : Can y.env s (.alu o x as) := by
    refine ⟨n,⟨[],[]⟩,(s.set x n).adv,?_⟩
    simp [Instr.step,he,hlen,hn,guard]
  obtain ⟨z,hz,c,hc,hz'⟩ := hs.silent (p := pc+1) (ε := δ)
    (P := fun z => ∃ v, o.gives ns v ∧ Knows z ((x,v)::b)) hb (by omega)
    (can.valid hl rfl hs.clear) (by
      intro r z hv
      obtain ⟨v,hv⟩ := took hl rfl hs.clear hv
      change Nat at v
      simp [Instr.step,he,hlen,Option.guard_eq_some',Option.bind_eq_some_iff] at hv
      obtain ⟨hg,rfl,rfl⟩ := hv
      exact ⟨rfl,congrArg Nat.succ hs.place,hs.clear,v,hg,hr.add _ _⟩)
  exact ⟨c,hc,_,hz,hz'⟩

theorem compute (h : Point y pc m k δ b) (hc : instruction pc = (none,.alu o x as))
    (ha : as.mapM (operand y b) = some ns) (hd : detOp o)
    (hlen : as.length = o.arity) (hp : pc < 692) (hb : pc + δ ≤ 800) :
    Point y (pc+1) m k δ ((x,o.apply ns)::b) := by
  have hu := detOp_unspec hd ns
  obtain ⟨v,hg,hz⟩ := h.alu hc ha hlen ⟨o.apply ns,by simp [AluOp.gives,hu]⟩ hp hb
  simp [AluOp.gives,hu] at hg
  rwa [hg] at hz

theorem unpack (h : Point y pc m k δ b) {x' : Nat}
    (hc : instruction pc = (none,.unpack 32 [x,x'] a)) (ha : operand y b a = some v)
    (hp : pc < 692) (hb : pc + δ ≤ 800) :
    Point y (pc+1) m k δ ((x',bits v 32 32)::(x,bits v 0 32)::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← hs.place] at hl
  have he := hr.operand y ha
  have can : Can y.env s (.unpack 32 [x,x'] a) :=
    ⟨(),⟨[],[]⟩,((s.set x (bits v 0 32)).set x' (bits v 32 32)).adv,by
      rw [Instr.step,he]; rfl⟩
  exact hs.silent hb (by omega) (can.valid hl rfl hs.clear) (by
    intro r z hv
    obtain ⟨c,hv⟩ := took hl rfl hs.clear hv
    cases c; rw [Instr.step,he] at hv; cases hv
    exact ⟨rfl,congrArg Nat.succ hs.place,hs.clear,(hr.add _ _).add _ _⟩)

end Point

/-- A string of deterministic ALU operations, looked up in the checked
code. The count is the number of instructions. -/
macro "router_alu " h:ident n:num : tactic =>
  `(tactic| iterate $n
    have $h := Point.compute $h rfl rfl rfl rfl (by decide) (by first | decide | omega))

end Lachesis.Router
