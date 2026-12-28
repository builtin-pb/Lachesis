import Kernels.FA4SplitContext.CombineConsume
import Kernels.FA4Causal.Num

/-! # The final wait, bf16 conversion and output placement

Only the zero-trip path bypasses the conversions. It already has zero
in both 32-bit registers. The store has two adjacent four-byte events.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open FA4Causal.V (cvt2)

variable {L : Type} {e : Env Reg L} {n m W : Nat} {b : Regs}
  {c : Call} {t r h x y visits : Nat} {B : Inputs L}
  {left right : List L}

def Rounded (B : Inputs L) (visits x y : Nat) : Prop :=
  if visits = 0 then x = 0 ∧ y = 0 else
    ∃ a b, Accum B visits a b ∧
      cvt2.gives [bits a 32 32,bits a 0 32] x ∧ cvt2.gives [bits b 32 32,bits b 0 32] y

def exitEvent : Entry L where
  pc := 565
  shape _ r := r = ⟨[[.exit]],[]⟩

def output (B : Inputs L) (visits : Nat) (left right : List L) : Entry L where
  pc := 564
  shape _ r := ∃ a b, Rounded B visits a b ∧
    r = ⟨[[.acc ⟨left,.write .weak (a%2^32)⟩,.acc ⟨right,.write .weak (b%2^32)⟩]],[]⟩

def closing (B : Inputs L) (visits : Nat) (left right : List L) :=
  [drain 555 0,output B visits left right,exitEvent]

def destination (c : Call) (t r h : Nat) :=
  c.base .out + 2*c.vector r h (4*(t%32)) 0

def converting (c : Call) (t r h x y : Nat) : Regs :=
  (318,x)::(323,y)::exit_regs c t r h

variable (code : OfText e combine.line 567 W)
include code

theorem finish : Walk e (n+2) 565 m b [exitEvent] := by
  refine act code rfl (i:=.exit) rfl (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨_,_,h⟩
  cases h
  refine ⟨rfl,fun _ => ⟨e.code.length,[],⟨rfl,hs.mt,nofun,trivial⟩,?_⟩⟩
  intro t ht
  have done : Exited e t := by simp [Exited,ht.pc]
  exact .inl ⟨⟨rfl,done⟩,Exited.stuck done⟩

private theorem write_pair {a : Nat}
    (addr : opd W b (.disp 498 64 0) = some a)
    (val : vals W b [.reg 314,.reg 315] = some [x,y])
    (mem : e.elems (.sp .global) 4 2 a = some [left,right]) (ok : Rounded B visits x y) :
    Walk e (n+3) 564 m b [output B visits left right,exitEvent] := by
  let i : Instr Reg := .st .weak (.sp .global) 4 (.disp 498 64 0) [.reg 314,.reg 315]
  have step (s : State) (hs : At (fun _ => True) s 564 m b) (u : Told) (d : Pick) :
      Instr.step e s u d i =
        some (⟨[[.acc ⟨left,.write .weak (x%2^32)⟩,.acc ⟨right,.write .weak (y%2^32)⟩]],[]⟩,s.adv) := by
    simp only [i,Instr.step,hs.kn.opd code addr,hs.kn.opds code val,
      List.length_cons,List.length_nil,Nat.zero_add,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act code rfl (i:=i) rfl (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r' z hs ⟨u,p,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨x,y,ok,rfl⟩,fun _ => ⟨_,_,hs.next,finish code⟩⟩

set_option maxHeartbeats 1000000 in
theorem drain_output (hh : h < 16)
    (fit : destination c t r h < 2^64)
    (mem : e.elems (.sp .global) 4 2 (destination c t r h) = some [left,right])
    (ok : Rounded B visits x y) :
    Walk e (n+12) 555 m ((315,y)::(314,x)::exit_regs c t r h) (closing B visits left right) := by
  let col := 4*(t%32)
  let a := r*2048+col
  let z := 128*h+a
  have addr : destination c t r h = c.base .out + z*2 := by
    unfold destination Call.vector z a col
    rw [Nat.zero_mul,Nat.zero_add]
    omega
  rw [addr] at fit mem
  refine wait_group (pc:=555) code rfl rfl ?_
  refine Go.alu (ns:=[h,0]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_lts,toInt_small (by omega),toInt_small (by decide),ind_zero (by omega)]
  refine Go.past (w:=0) code rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[h]) (w:=h) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_cvt]; omega
  refine Go.alu (ns:=[0,col]) (w:=col) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add,Nat.zero_add,Nat.mod_eq_of_lt (by unfold col; omega)]
  refine Go.alu (ns:=[r,2048,col]) (w:=a) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_mad,Nat.mod_eq_of_lt (by unfold z a at fit; omega)]
  refine Go.alu (ns:=[128,h,a]) (w:=z) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_mad,Nat.mod_eq_of_lt (by unfold z at fit; omega)]
  refine Go.alu (ns:=[z,1]) (w:=z*2) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P:=2) (by decide),Nat.mod_eq_of_lt (by omega)]
  refine Go.alu (ns:=[c.base .out,z*2]) (w:=c.base .out+z*2) code rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt fit)) ?_
  exact write_pair code (address (x:=c.base .out+z*2) rfl (Int.add_zero _) fit) rfl mem ok

theorem convert_output {tail : List (Entry L)} (pos : 0 < visits) (ok : Accum B visits x y)
    (next : ∀ a b, Rounded B visits a b →
      Walk e n 555 m ((315,b)::(314,a)::exit_regs c t r h) tail) :
    Walk e (n+4) 551 m (converting c t r h x y) tail := by
  refine Go.unpack (v:=x) code rfl rfl rfl ?_
  refine Go.any (ns:=[bits x 32 32,bits x 0 32]) code rfl rfl rfl rfl
    (AluOp.exists_result _ (by decide) _) ?_
  intro a ha
  refine Go.unpack (v:=y) code rfl rfl rfl ?_
  refine Go.any (ns:=[bits y 32 32,bits y 0 32]) code rfl rfl rfl rfl
    (AluOp.exists_result _ (by decide) _) ?_
  intro b hb
  have paired : Rounded B visits a b := by
    rw [Rounded,if_neg pos.ne']
    exact ⟨x,y,ok,ha,hb⟩
  refine Go.sel ?_ (next a b paired)
  repeat' first | exact trivial | refine ⟨rfl,?_⟩

end Lachesis.FA4SplitContext.Combine
