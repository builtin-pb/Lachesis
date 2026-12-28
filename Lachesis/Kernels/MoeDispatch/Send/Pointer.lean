import Kernels.MoeDispatch.Send.Shared
import Kernels.MoeDispatch.Send.Store
import Kernels.MoeDispatch.Send.Vector

/-! # Read a destination and conditionally forward its vectors

The unrolled column is an argument. The pointer serves both stores.
Until the shared-memory handoff has been proved the destination is
arbitrary, so the store is described by the model's address resolution. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow
open AllReduce (sharedVec)

def pointer (d : VectorRead) := (d.told.own 0).loaded 8 (d.pick.num 0)
def quad (x : VectorRead) := [x.get 0,x.get 1,x.get 2,x.get 3]
def fanPC (a : Nat) := if a = 8 then Site.copied else 359 + 10*a
def fanReg (a : Nat) := 252 + 6*a

def vector (n r u : Nat) (x : Inputs) : Regs :=
  [(251,1024+64*plane u),(225,u-firstLane (plane u))] ++ args n r u ++ x.regs u

def skip (d : VectorRead) := pointer d % 2^64 = 0
instance (d : VectorRead) : Decidable (skip d) := inferInstanceAs (Decidable (pointer d % 2^64 = 0))

def nextCol (u a i : Nat) (d : VectorRead) :=
  if skip d then i+3 else if 223 < u then i+8 else if a=7 then i+11 else i+10

variable {S : Launches} {C : Calls} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good}
    {i r n u m a : Nat} {x : Inputs}

def destRead (t : S.Thread) (p a : Nat) (d : VectorRead) : Record :=
  readVec (sharedVec t.1.val t.2.1.val destName (8*a+64*p) 8 1) .weak d.told

def forward (t : S.Thread) (u : Nat) (x : Inputs) (a i : Nat) (d : VectorRead) : Actions :=
  [(i,destRead (S := S) t (plane u) a d)] ++
  if skip d then [] else
    [(i+6,vectorStore (S.prog.env t) ((pointer d+byteAt u 0)%2^64) (quad x.lo))] ++
    if 223 < u then [] else
      [(i+9,vectorStore (S.prog.env t) ((pointer d+byteAt u 1)%2^64) (quad x.hi))]

private theorem read (H : History S C) (hk : t.1.val/8%6 = 1) (ha : a < 8)
    (w : T.Walk i i (fanPC a) m (vector n r u x) []) :
    ∃ d, T.Walk i (i+1) (fanPC a+1) m
      ((fanReg a,pointer d)::vector n r u x)
      [(i,destRead (S := S) t (plane u) a d)] := by
  have h := H.kernel_text t hk
  let p := plane u
  have hp := plane_lt u
  let b := vector n r u x
  let src := Src.disp 251 32 (8*a)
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
        some (destRead (S := S) t (plane u) a ⟨f,c⟩, ((T.state i).set (fanReg a) (pointer ⟨f,c⟩)).adv) := by
    simp only [Instr.step,loadStep,w.here.kn.opd h addr,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  have lt : Nat.blt (fanPC a) Site.kernelEnd = true := Nat.blt_eq.mpr (by interval_cases a <;> decide)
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
set_option maxHeartbeats 3600000

theorem column (H : History S C) (hk : t.1.val/8%6 = 1) (hu : u < 256) (ha : a < 8)
    (w : T.Walk i i (fanPC a) m (vector n r u x) []) :
    ∃ d, T.Walk i (nextCol u a i d) (fanPC (a+1)) m (vector n r u x)
      (forward (S := S) t u x a i d) := by
  have h := H.kernel_text t hk
  obtain ⟨d,w⟩ := read H hk ha w
  have w := w.alu (o := .setp .eq 64 true) (as := [.reg (fanReg a),.imm 0]) (x := fanReg a+1)
    (ns := [pointer d,0]) (w := ind (skip d)) h (by interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) rfl rfl (eq64 d)
  have w := w.branch (x := fanReg a+1) (k := fanPC (a+1)) (w := ind (skip d))
    h (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) (by interval_cases a <;> rfl)
  refine ⟨d,?_⟩
  by_cases dead : skip d
  · rw [ite_eq_right (ind_ne.mpr dead)] at w
    rw [forward,nextCol,ite_eq_left dead,ite_eq_left dead]
    exact w.keep _ (by
      unfold vector Inputs.regs
      split <;> interval_cases a <;> repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero dead)] at w
  rw [forward,nextCol,ite_eq_right dead,ite_eq_right dead]
  have w := w.alu (o := .setp .gt 32 false) (as := [.reg 12,.imm 223]) (x := fanReg a+2)
    (ns := [u,223]) (w := ind (223 < u)) h (by interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (show u < 2^32 by omega)]; rfl)
  let v := byteAt u 0
  have w := w.alu (o := .mulWide 32 true) (as := [.reg 225,.imm 16]) (x := fanReg a+3)
    (ns := [u-firstLane (plane u),16]) (w := v) h (by interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) rfl rfl
    (wideSigned (by omega) (by decide))
  let b := (pointer d+v)%2^64
  have w := w.alu (o := .add 64) (as := [.reg (fanReg a),.reg (fanReg a+3)]) (x := fanReg a+4)
    (ns := [pointer d,v]) (w := b) h (by interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) rfl rfl rfl
  have addr : ofInt 64 (↑b+0) = b :=
    ofInt_add (by omega) (Nat.mod_lt _ (by decide))
  have w := w.scatter (a := .disp (fanReg a+4) 64 0) (v := b)
    (as := [.reg 240,.reg 241,.reg 242,.reg 243]) (xs := quad x.lo) h
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl)
    (by rw [show some b = some (ofInt 64 (↑b+0)) from congrArg some addr.symm]
        interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) rfl
  have w := w.branch (x := fanReg a+2) (k := fanPC (a+1)) (w := ind (223 < u))
    h (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) (by interval_cases a <;> rfl)
  by_cases single : 223 < u
  · rw [ite_eq_right (ind_ne.mpr single)] at w
    rw [ite_eq_left single,ite_eq_left single]
    exact w.keep _ (by
      unfold vector Inputs.regs
      rw [ite_eq_left single]
      interval_cases a <;> repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero single)] at w
  rw [ite_eq_right single,ite_eq_right single]
  let c := (pointer d+byteAt u 1)%2^64
  have w := w.alu (o := .add 64) (as := [.reg (fanReg a+4),.imm 3584]) (x := fanReg a+5)
    (ns := [b,3584]) (w := c) h (by interval_cases a <;> rfl)
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl) rfl rfl
    (by rw [a_add]; unfold b; rw [Nat.mod_add_mod,Nat.add_assoc]; rfl)
  have addr : ofInt 64 (↑c+0) = c :=
    ofInt_add (by omega) (Nat.mod_lt _ (by decide))
  have w := w.scatter (a := .disp (fanReg a+5) 64 0) (v := c)
    (as := [.reg 244,.reg 245,.reg 246,.reg 247]) (xs := quad x.hi) h
    (by interval_cases a <;> rfl) (by interval_cases a <;> rfl)
    (by rw [show some c = some (ofInt 64 (↑c+0)) from congrArg some addr.symm]
        interval_cases a <;> rfl)
    (by unfold vector Inputs.regs; rw [ite_eq_right single]; interval_cases a <;> rfl) rfl
  by_cases last : a=7
  · subst a
    have w := w.jump h rfl rfl
    exact w.keep _ (by unfold vector Inputs.regs; rw [ite_eq_right single]
                       repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_right last,show fanPC (a+1) = fanPC a+10 by unfold fanPC; split_ifs <;> omega]
  have : a < 7 := by omega
  exact w.keep _ (by
    unfold vector Inputs.regs
    rw [ite_eq_right single]
    interval_cases a <;> repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.column
