import Kernels.MoeDispatch.Send.Shared
import Kernels.MoeDispatch.Send.Store
import Kernels.MoeDispatch.Send.Fields
import Kernels.MoeDispatch.Send.Head

/-! # Read a destination and conditionally forward one vector

The unrolled column is an argument. The data occupies four registers.
Until the shared-memory handoff has been proved the destination is
arbitrary, so the store is described by the model's address resolution. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow
open AllReduce (sharedVec)

def pointer (d : VectorRead) := (d.told.own 0).loaded 8 (d.pick.num 0)
def quad (x : VectorRead) := [x.get 0,x.get 1,x.get 2,x.get 3]
def fanPC (a : Nat) := 336 + 5*a
def fanReg (a : Nat) := 233 + 3*a

def vector (p n r u z base v : Nat) (x : VectorRead) : Regs :=
  [(232,x.get 3),(231,x.get 2),(230,x.get 1),(229,x.get 0),(227,v),(226,v),
    (222,1024+64*p),(219,base),(216,width p),(209,p),(208,4096),(207,16*u)] ++
    block n r u z

def skip (d : VectorRead) := pointer d % 2^64 = 0
instance (d : VectorRead) : Decidable (skip d) := inferInstanceAs (Decidable (pointer d % 2^64 = 0))

def after (i : Nat) (d : VectorRead) := if skip d then i+3 else i+5

variable {S : Launches} {C : Calls} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good}
    {i j r n z u m p a v base : Nat} {x : VectorRead}

def destRead (t : S.Thread) (p a : Nat) (d : VectorRead) : Record :=
  readVec (sharedVec t.1.val t.2.1.val destName (8*a+64*p) 8 1) .weak d.told

def forward (t : S.Thread) (p a i v : Nat) (x d : VectorRead) : Actions :=
  [(i,destRead (S := S) t p a d)] ++
  if skip d then [] else
    [(i+4,vectorStore (S.prog.env t) ((pointer d+v)%2^64) (quad x))]

private theorem read (H : History S C) (hk : t.1.val/8%6 = 1) (hp : p < 4) (ha : a < 8)
    (w : T.Walk i i (fanPC a) m (vector p n r u z base v x) []) :
    ∃ d, T.Walk i (i+1) (fanPC a+1) m
      ((fanReg a,pointer d)::vector p n r u z base v x)
      [(i,destRead (S := S) t p a d)] := by
  have h := H.kernel_text t hk
  let b := vector p n r u z base v x
  let src := Src.disp 222 32 (8*a)
  have line : kernelText.line (fanPC a) =
      (none,.ld .weak (.sp .shared) 8 [fanReg a] src) := by
    unfold src
    interval_cases a <;> rfl
  have addr : opd 0 b src = some (1024+(8*a+64*p)) := by
    change some (ofInt 32 (↑(1024+64*p)+(8*(a : Int)))) = _
    exact congrArg some (ofInt_add (by omega) (by omega))
  have mem := H.dest_vec t hk (o := 8*a+64*p) (by omega) (by omega)
  have step (f : Told) (c : Pick) :
      Instr.step (S.prog.env t) (T.state i) f c (.ld .weak (.sp .shared) 8 [fanReg a] src) =
        some (destRead (S := S) t p a ⟨f,c⟩, ((T.state i).set (fanReg a) (pointer ⟨f,c⟩)).adv) := by
    simp only [Instr.step,loadStep,w.here.kn.opd h addr,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  have lt : Nat.blt (fanPC a) Site.kernelEnd = true := Nat.blt_eq.mpr (by unfold fanPC Site.kernelEnd; omega)
  obtain ⟨f,c,hs⟩ := T.took (w.here.fetch h lt line) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step f c)))
  exact ⟨⟨f,c⟩,w.path.act (w.live h lt) hr,by rw [hz]; exact (w.here.set _ _).next⟩

private theorem eq64 (d : VectorRead) :
    AluOp.apply (.setp .eq 64 true) [pointer d,0] = ind (skip d) := by
  have eq : toInt 64 (pointer d) = toInt 64 0 ↔ skip d := by
    rw [show toInt 64 0 = 0 from rfl]
    unfold toInt skip
    split <;> omega
  simp [AluOp.apply,Cmp.on,Cmp.test,ind,eq]

set_option maxRecDepth 8500
set_option maxHeartbeats 2200000

theorem column (H : History S C) (hk : t.1.val/8%6 = 1) (hp : p < 4) (ha : a < 8)
    (w : T.Walk i i (fanPC a) m (vector p n r u z base v x) []) :
    ∃ d, T.Walk i (after i d) (fanPC (a+1)) m (vector p n r u z base v x)
      (forward (S := S) t p a i v x d) := by
  have h := H.kernel_text t hk
  obtain ⟨d,w⟩ := read H hk hp ha w
  have w := w.alu (o := .setp .eq 64 true) (as := [.reg (fanReg a),.imm 0]) (x := fanReg a+1)
    (ns := [pointer d,0]) (w := ind (skip d)) h (by interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) rfl rfl (eq64 d)
  have w := w.branch (x := fanReg a+1) (k := fanPC (a+1)) (w := ind (skip d))
    h (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) (by interval_cases a <;> rfl)
  refine ⟨d,?_⟩
  by_cases dead : skip d
  · rw [ite_eq_right (ind_ne.mpr dead)] at w
    rw [forward,after,ite_eq_left dead,ite_eq_left dead]
    exact w.keep _ (by interval_cases a <;> repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero dead)] at w
  let b := (pointer d+v)%2^64
  have w := w.alu (o := .add 64) (as := [.reg (fanReg a),.reg 227]) (x := fanReg a+2)
    (ns := [pointer d,v]) (w := b) h (by interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) rfl rfl rfl
  have addr : ofInt 64 (↑b+0) = b :=
    ofInt_add (by omega) (Nat.mod_lt _ (by decide))
  have w := w.scatter (a := .disp (fanReg a+2) 64 0) (v := b)
    (as := [.reg 229,.reg 230,.reg 231,.reg 232]) (xs := quad x) h
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl)
    (by rw [show some b = some (ofInt 64 (↑b+0)) from congrArg some addr.symm]
        interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) rfl
  rw [forward,after,ite_eq_right dead,ite_eq_right dead]
  rw [show fanPC (a+1) = fanPC a+1+1+1+1+1 by unfold fanPC; omega]
  exact w.keep _ (by interval_cases a <;> repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.column
