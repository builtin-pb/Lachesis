import Kernels.FA4SplitContext.CorrTensorCells
import Kernels.FA4SplitContext.CorrWrite4

/-! # Checking a transcript at a publication

A prefix ending at either instruction already has its exact footprint.
The following instructions need only be simulation steps for the
observed values. A transcript taken from that same run will meet these
value tests automatically.
-/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare
variable {L : Type} {e : Env Reg L} {pc m n a : Nat} {b : Regs} {tail : List (Entry L)}

def part (e : Env Reg L) (pc a : Nat) (ls : List L) (v : Nat → Nat) : Entry L where
  pc := pc
  shape m r := ∃ vs, vs.length = 16 ∧ (tcWrite e pc a ls vs).shape m r
  reply r := (tcWrite e pc a ls []).reply r ∧
    ∀ us ∈ r.unit, ∀ i < 16, (us[i]?).map Access.op = some (.write .weak (v i))
  meets := 1

set_option maxHeartbeats 1200000 in
theorem write_part (text : OfText e forward.line 5309 0) {xs : List (Src Reg)}
    {v w : Nat → Nat} {ls : List L} {src : Src Reg}
    (hp : Nat.blt pc 5309) (hc : forward.line pc = (none,.tcSt .s32x32b false src 0 0 xs))
    (addr : opd 0 b src = some a) (small : a < 2^32)
    (cells : e.tcCells .s32x32b false xs.length a 0 = some ls)
    (len : xs.length = 16) (values : vals 0 b xs = some ((List.range 16).map w))
    (fits : ∀ i < 16, w i < 2^32)
    (next : (∀ i < 16, w i = v i) → Walk e n (pc+1) (m+1) b tail) :
    Walk e (n+1) pc m b (part e pc a ls v :: tail) := by
  let op : Instr Reg := .tcSt .s32x32b false src 0 0 xs
  let vs := (List.range 16).map w
  let us : List (Access L Nat .unit) := (ls.zip (vs.map (· % 2^32))).map
    fun (l,x) => ⟨[l],.write .weak x⟩
  have step (s) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step e s u d op = tcIssue e s op a u d .tcSt us s := by
    simp only [op,Instr.step,hs.kn.opd text addr,Option.bind_eq_bind,Option.bind_some,
      tmemAt_zero_row,Nat.add_zero,Nat.mod_eq_of_lt small,cells,hs.kn.opds text values,
      Front.flatMap_tcUnpack_false]
    try rfl
  refine act text hp hc (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s hs]
    simp only [tcIssue,meetStep,show op.mask = some (.imm full) from rfl,
      show s.val e (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
      guard,allLanes,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,d,h⟩
  rw [step s hs] at h
  have hm : op.maskAt e s = full := by rw [Instr.maskAt]; rfl
  have hlen : vs.length = 16 := by simp [vs]
  rcases tcIssue_cases h with ⟨ok,rec_,after⟩|⟨ok,rec_,after⟩
  · rw [hm] at rec_
    refine ⟨⟨vs,hlen,s,u,hs.pc,hs.mt,.inl rec_⟩,fun reply => ?_⟩
    rw [after]
    refine ⟨_,_,⟨hs.next.pc,congrArg (· + 1) hs.mt,hs.kn,trivial⟩,next ?_⟩
    intro i hi
    have l : ls.length = 16 := by simpa [len] using Front.tcCells_length cells
    have eq := reply.2 us (by rw [rec_]; simp) i hi
    rw [List.getElem?_eq_getElem (by simp [us,hlen,l,hi])] at eq
    simp [us,vs,hi,l] at eq
    exact (Nat.mod_eq_of_lt (fits i hi)).symm.trans eq
  rw [hm] at rec_
  refine ⟨⟨vs,hlen,s,u,hs.pc,hs.mt,.inr ⟨rec_,ok⟩⟩,fun reply => ?_⟩
  have all := reply.1.1 _ _ u.ins (by rw [rec_]; rfl)
  have ready : (MeetOk s u.ins && ArgOk a u.ins) = true := by
    simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,Bool.and_eq_true]
    constructor <;> intro j _ <;> simp [all,hs.pc]
  cases ready.symm.trans ok

def scalar (pc : Nat) (ls : List L) (allow : Nat → Prop) (v : Option Nat) : Entry L where
  pc := pc
  shape _ r := ∃ x, x < 2^32 ∧ allow x ∧ r = ⟨[[.acc ⟨ls,.write .weak x⟩]],[]⟩
  reply r := ∀ y, v = some y → r = ⟨[[.acc ⟨ls,.write .weak y⟩]],[]⟩

theorem write_scalar (text : OfText e forward.line 5309 0)
    {src dst : Src Reg} {ls : List L} {v : Option Nat} {w : Nat} {allow : Nat → Prop}
    (hp : Nat.blt pc 5309)
    (hc : forward.line pc = (none,.st .weak (.sp .shared) 4 dst [src]))
    (addr : opd 0 b dst = some a) (val : vals 0 b [src] = some [w])
    (mem : e.bytes (.sp .shared) 4 4 a = some ls)
    (small : w < 2^32) (yes : allow w)
    (next : (∀ y, v = some y → w = y) → Walk e n (pc+1) m b tail) :
    Walk e (n+1) pc m b (scalar pc ls allow v :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step e s u d (.st .weak (.sp .shared) 4 dst [src]) =
        some (⟨[[.acc ⟨ls,.write .weak w⟩]],[]⟩,s.adv) := by
    simp only [Instr.step,hs.kn.opd text addr,hs.kn.opds text val,List.length_singleton,
      Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some]
    conv => rhs; rw [←Nat.mod_eq_of_lt small]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨⟨w,small,yes,rfl⟩,fun reply => ⟨_,_,hs.next,next ?_⟩⟩
  intro y eq
  cases reply y eq
  rfl

end Lachesis.FA4SplitContext.Soft
