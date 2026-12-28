import Kernels.FA4SplitContext.CombineRule
import Kernels.FA4SplitContext.CombineTranspose

/-! # Shared destinations under arbitrary replies

The only live-through registers are the thread coordinates, shared
base, the addresses built from these and the tail's four-way cursor.
The cursor keeps cycling even if the number of loop iterations is wrong.
-/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow
open Control (edge supported targets)

def edits : List (Nat × Nat) :=
  [(21,27),(186,176),(187,177),(190,180),(191,181),(192,182),(193,183),
   (194,184),(195,185),(244,223),(245,224),(246,225),(247,226),(248,227),
   (249,228),(301,294),(302,295),(496,448),(517,467),(518,468),
   (547,486),(548,487),(549,448)]

def live (pc : Nat) : List Nat :=
  if pc < 22 then [0,25] else if pc < 187 then [25,27] else
  if pc < 188 then [25,27,176] else if pc < 191 then [25,27,176,177] else
  if pc < 192 then [25,176,177,180] else if pc < 193 then [25,176,177,181] else
  if pc < 194 then [25,176,177,181,182] else if pc < 195 then [25,176,177,183] else
  if pc < 196 then [25,176,177,184] else if pc < 245 then [25,176,177,184,185] else
  if pc < 246 then [25,176,184,185,223] else if pc < 247 then [25,176,184,185,223,224] else
  if pc < 248 then [25,176,184,185,224,225] else if pc < 249 then [25,176,184,185,226] else
  if pc < 250 then [25,176,184,185,227] else if pc < 300 then [25,176,184,185,228] else
  if pc < 302 then [25,176,184,185] else if pc < 303 then [25,184,185,294] else
  if pc < 305 then [184,185,295] else if pc < 497 then [184,185] else
  if pc < 518 then [184,448] else if pc = 518 then [184,448,467] else
  if pc = 519 then [184,448,468] else if pc < 548 then [184,448] else
  if pc = 548 then [184,448,486] else if pc = 549 then [184,448,486,487] else
  if pc = 550 then [184,448] else []

private def keep (pc : Nat) (op : Instr Reg) (d : Nat) : Bool :=
  (live pc).contains d && !op.dsts.contains d && (pc != 496 && pc != 549 || d == 184)

private noncomputable def check (pc : Nat) :=
  let op := (combine.line pc).2
  supported op && (targets pc 569 op).all fun j =>
    (21 ≤ j && j < 567 || j = 569) && (pc < 244 || 244 ≤ j) && (pc < 324 || 324 ≤ j) &&
    (live j).all fun d => (edits.lookup pc == some d || keep pc op d)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem checked : (List.range' 21 (566-21)).all check = true := by decide +kernel

def index (pc u : Nat) :=
  if pc = 496 then 3 else if pc = 549 then (u+1)%4 else u

def value (t u : Nat) : Nat → Nat
  | 0 | 27 => t
  | 25 => 1024
  | 176 => t/32
  | 177 => t%32
  | 180 => (AluOp.shl 32).apply [t,4]
  | 181 => (AluOp.and 32).apply [(AluOp.shl 32).apply [t,4],496]
  | 182 => (AluOp.shl 32).apply [t/32,9]
  | 183 => 16*t
  | 184 => 1024+16*t
  | 185 => 1024+16*t+1152
  | 223 => (AluOp.shl 32).apply [t%32,3]
  | 224 => (AluOp.or 32).apply [(AluOp.shl 32).apply [t%32,3],t/32]
  | 225 => (AluOp.shr 32 false).apply [(AluOp.shl 32).apply [t%32,3],5]
  | 226 => slot (producer t)
  | 227 => 4*slot (producer t)
  | 228 => 1024+4*slot (producer t)
  | 294 => 4*(t/32)
  | 295 => 1024+4*(t/32)
  | 448 => u
  | 467 => u*4096
  | 468 => 1024+16*t+u*4096
  | 486 => u+1
  | 487 => (AluOp.setp .eq 32 false).apply [u,3]
  | _ => 0

def Holds (t u pc : Nat) (s : State) :=
  ∀ d ∈ live pc, s.regs d = some (value t u d)

variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L}
  {pc d t u : Nat}

structure Text (e : Env Reg L) : Prop where
  code : OfText e combine.line 567 0
  size : e.code.length = 569

structure StateOk (t : Nat) (s : State) : Prop where
  pc : 21 ≤ s.pc ∧ s.pc < 567 ∨ s.pc = 569
  holds : ∃ u < 4, Holds t u s.pc s

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 9000 in
theorem preserve (T : Text e)
    (edit : ∀ {pc d u}, s.pc = pc → u < 4 → Holds t u pc s → (pc,d) ∈ edits →
      z.regs d = some (value t (index pc u) d))
    (prev : StateOk t s) (step : Next e s r z) :
    StateOk t z ∧ (244 ≤ s.pc → 244 ≤ z.pc) ∧ (324 ≤ s.pc → 324 ≤ z.pc) := by
  obtain ⟨lim,u,hu,h⟩ := prev
  rcases lim with ⟨lo,hi⟩|last
  · by_cases top : s.pc = 566
    · have line : e.code[s.pc]? = some (none,.exit) := by rw [top]; exact T.code.code rfl
      have valid := Control.real step (by
        refine ⟨⟨[[.exit]],[]⟩,{s with pc:=e.code.length},?_⟩
        unfold Valid; rw [line]; exact ⟨.all,.all,rfl⟩)
      obtain ⟨_,_,st⟩ := took line rfl valid
      cases st
      exact ⟨⟨.inr T.size,0,by decide,by change Holds _ _ e.code.length _; rw [T.size]; simp [Holds,live]⟩,
        fun _ => le_trans (by decide) T.size.ge,fun _ => le_trans (by decide) T.size.ge⟩
    have claim := List.all_eq_true.mp checked s.pc (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    unfold check at claim
    obtain ⟨ok,scope⟩ := Bool.and_eq_true_iff.mp claim
    obtain ⟨jump,same⟩ := edge ok (T.code.code (Nat.blt_eq.mpr hi)) step
    rw [T.size] at jump
    have info := List.all_eq_true.mp scope z.pc jump
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at info
    refine ⟨⟨info.1.1.1,index s.pc u,by unfold index; split_ifs <;> omega,?_⟩,by omega,by omega⟩
    intro d hd
    have item := List.all_eq_true.mp info.2 d hd
    rcases Bool.or_eq_true_iff.mp item with yes|no
    · apply edit rfl hu h
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp (beq_iff_eq.mp yes)
      rw [eq]; simp
    simp only [keep,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
      List.contains_iff_mem,Bool.not_eq_true] at no
    rw [same d (by intro mem; have a := no.1.2; rw [List.contains_iff_mem.mpr mem] at a; contradiction),h d no.1.1]
    rcases no.2 with ⟨a,b⟩|rfl
    · simp [index,a,b]
    rfl
  have end_ := last.trans T.size.symm
  rcases step with h|h
  · simp [Valid,end_] at h
  cases h with
  | error _ line | unset line => simp [end_] at line

end Lachesis.FA4SplitContext.Combine.Shared
