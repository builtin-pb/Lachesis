import Kernels.FA4SplitContext.FStep
import Kernels.FA4SplitContext.CorrZone
import Kernels.FA4SplitContext.MapPlace

/-! # Register 659 at every visit to the V descriptor
The only entry into the writer's block passes the straight-line calculation.
The descriptor base stays live even across arbitrary replies and failed
steps in the scan. -/
namespace Lachesis.FA4SplitContext.Tile.MapProtect
open Front Flow Combine.Control
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {s z : State} {i n pc x v : Nat} {b : Regs}

def initial (c : FA4SplitContext.Call) (x : Nat) : Regs :=
  [(1,x),(3,c.grid),(4,0),(5,0),(6,1),(13,16),(14,c.slots),(16,c.base .maps)]

def Track (H : History c S p f a) (t : S.Thread) (pc : Nat) (b : Regs) : Prop :=
  ∀ ⦃s : State⦄, s.pc = pc → Knows s b → ∀ ⦃i n z⦄, Corr.Route H t i s n z →
    761 ≤ z.pc → z.pc ≤ 1011 → z.regs 659 = some (c.base .maps+128*t.2.1.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem kept :
    (List.range 5311).all (fun pc => !(Nat.ble 758 pc && Nat.blt pc 5309) ||
      (Corr.away [659] (lineAt pc).2 &&
        (targets pc 5311 (lineAt pc).2).all (Nat.ble 758))) = true := by decide +kernel

variable (ht : t.1.val = 1)
include ht

theorem held (top : b.lookup 659 = some (c.base .maps+128*t.2.1.val)) :
    Track H t 758 b := by
  intro s eq kn i n z path lo hi
  clear lo hi
  have ptr := kn top
  have guard : body s.pc = true := by rw [eq]; rfl
  have ge := eq.ge
  clear kn eq
  induction path with
  | done => exact ptr
  | @step i s m z y r h vis rest ih =>
    obtain ⟨lt,_,target,frame⟩ := decoded_step H ht h
    have cert := List.all_eq_true.mp kept s.pc (List.mem_range.mpr lt)
    have below : s.pc < 5309 := by
      simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at guard
      omega
    rw [Nat.ble_eq.mpr ge,Nat.blt_eq.mpr below,Bool.and_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
    have keep : y.regs 659 = s.regs 659 := frame _ (by
      intro h
      have bad := List.any_eq_true.mpr ⟨659,h,show [659].contains 659 by rfl⟩
      unfold Corr.away at cert
      rw [bad] at cert
      cases cert.1)
    exact ih (keep.trans ptr) (inside H ht h guard) (Nat.ble_eq.mp (List.all_eq_true.mp cert.2 _ target))

theorem calculate {o : AluOp} {as : List (Src Nat)} {ns : List Nat}
    (early : Nat.blt pc 761)
    (code : forward.line pc = (none,.alu o x as))
    (src : vals 0 b as = some ns) (len : as.length = o.arity)
    (sure : o.unspec ns = none) (eval : o.apply ns = v)
    (next : Track H t (pc+1) ((x,v)::b)) : Track H t pc b := by
  intro s eq kn i m z path lo hi
  have text := Tile.text H ht
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch text (Nat.blt_eq.mpr ((Nat.blt_eq.mp early).trans (by decide))) code
  cases path with
  | done => exact ((Nat.blt_eq.mp early).not_ge (lo.trans eq.le)).elim
  | step h _ rest =>
    have valid := real h ((alu_can text at_ src len ((gives_apply sure).2 eval.symm)).valid line rfl)
    obtain ⟨_,w,gives,hy⟩ := alu_did text at_ src len (took line rfl valid)
    rw [(gives_apply sure).1 gives,eval] at hy
    exact next hy.pc hy.kn rest lo hi

theorem enough (loc : b.lookup 655 = some 1)
    (next : Track H t 754 b) : Track H t 752 b := by
  intro s eq kn i m z path lo hi
  have text := Tile.text H ht
  have at_ : At (fun _ => True) s 752 s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch text rfl (show forward.line 752 = (some (655,true),.bra 754) from rfl)
  cases path with
  | done => omega
  | step h _ rest =>
    have steps (u d) : step (S.prog.env t) s u d (some (655,true)) (.bra 754) =
        some (⟨[],[]⟩,{s with pc:=754}) := by simp [step,at_.guard loc,Instr.step]
    have valid := real h (by
      refine ⟨⟨[],[]⟩,{s with pc:=754},?_⟩
      unfold Valid
      rw [line]
      exact ⟨.all,.all,steps ..⟩)
    unfold Valid at valid
    rw [line] at valid
    obtain ⟨u,d,st⟩ := valid
    rw [steps u d] at st
    cases st
    exact next (s:={s with pc:=754}) rfl kn rest lo hi

end Lachesis.FA4SplitContext.Tile.MapProtect
