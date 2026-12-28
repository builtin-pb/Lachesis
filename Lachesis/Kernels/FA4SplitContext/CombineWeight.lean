import Kernels.FA4SplitContext.CombinePeak
import Proofs.Kit.ApproxTotal

/-! # From a loaded log to the unnormalized weight

C328–334 use a zero centre when the warp maximum is minus infinity.
With ordinary finite data the two rounded products share the multiplier
log₂(e). The exponential is the model's approximate operation with FTZ.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open FA4Causal (G negInf)
open Lachesis.Float (f32)

variable {L : Type} {e : Env Reg L} {n m W pc : Nat} {tail : List (Entry L)}
  {b : Regs} {c : Call} {t sh r h live top x : Nat}

def Scaled (x top wt : Nat) : Prop :=
  ∃ p a b c z,
    (AluOp.fsetp ⟨false,true,false,false⟩ f32 false 1).gives [top,negInf] p ∧
    G .mul [x,0x3fb8aa3b] a ∧ G .mul [top,0x3fb8aa3b] b ∧
    AluOp.selp.gives [0,b,p] c ∧ G .sub [a,c] z ∧ Float.Holds .ex2 true [z] wt

variable (code : OfText e combine.line 567 W)
include code

theorem approx {fn : Float.Fn} {v dst : Nat} {src : Src Reg}
    (hp : Nat.blt pc 567 = true)
    (hc : combine.line pc = (none,.approx fn true dst [src]))
    (arity : fn.arity = 1) (op : vals W b [src] = some [v])
    (next : ∀ w, Float.Holds fn true [v] w → Walk e n (pc+1) m ((dst,w)::b) tail) :
    Walk e (n+1) pc m b tail := by
  refine Go.silent (pc':=pc+1) code hp hc (fun _ _ => rfl) ?_ ?_
  · intro s hs
    refine ⟨.all, {num := fun _ => 0, approx := fun g ftz xs => some ⟨_, (Float.holds_total g ftz xs).choose_spec⟩},
      ⟨[],[]⟩, (s.set dst (Float.holds_total fn true [v]).choose).adv, ?_⟩
    simp [Instr.step,arity,hs.kn.opds code op,guard] <;> rfl
  rintro s r z hs ⟨_,picked,step⟩
  cases hw : picked.approx fn true [v] with
  | none => simp [Instr.step,arity,hs.kn.opds code op,guard,hw] at step
  | some w =>
    simp [Instr.step,arity,hs.kn.opds code op,guard,hw] at step
    obtain ⟨rfl,rfl⟩ := step
    exact ⟨rfl,_,(hs.set dst w.val).next,next w.val w.property⟩

set_option maxHeartbeats 900000 in
theorem scale (next : ∀ wt start, Scaled x top wt → G .add [wt,0] start →
    Walk e n 283 m ((271,start)::(270,wt)::(264,live)::(247,top)::logs_loaded c t sh r h x) tail) :
    Walk e (n+7) 276 m ((264,live)::(247,top)::logs_loaded c t sh r h x) tail := by
  refine Go.any (ns:=[top,negInf]) code rfl rfl rfl rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  intro pred test
  refine Go.any (ns:=[x,0x3fb8aa3b]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro a a'
  refine Go.any (ns:=[top,0x3fb8aa3b]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro b b'
  refine Go.any (ns:=[0,b,pred]) code rfl rfl rfl rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  intro mid sel
  refine Go.any (ns:=[a,mid]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro z sub
  refine approx (pc:=281) (v:=z) code rfl rfl rfl rfl ?_
  intro wt ex
  refine Go.any (ns:=[wt,0]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro start add
  refine Go.sel ?_ (next wt start ⟨pred,a,b,mid,z,test,a',b',sel,sub,ex⟩ add)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine
