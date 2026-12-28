import Kernels.FA4Backward.Pre.Slice

/-! # The interleaved input vectors

An answer is retained even if it came with a fallback. The same answer
defines the actual load record and all four registers. The caller can
recover the words from the host once the writer census is established.
The two streams have eight entries each, at a stride of 16 registers. -/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow
open AllReduce (readVec)

structure Answer where
  told : Told
  pick : Pick

def Answer.word (x : Answer) (i : Nat) := (x.told.own i).loaded 4 (x.pick.num i)

variable {S : Launches} (D : Setup S) (t : S.Thread)

def inputs (x : Buffer) (j : Nat) := D.vector t (slice D t x j) 4 4

def vectorRead (x : Buffer) (j : Nat) (v : Answer) :=
  readVec (inputs D t x j) .weak v.told

structure Inputs where
  o : Nat → Answer
  g : Nat → Answer

def Inputs.rs (x : Inputs) (j : Nat) : List Record :=
  [vectorRead D t .o j (x.o j), vectorRead D t .g j (x.g j)]

def Inputs.log (x : Inputs) := ((List.range 8).flatMap (x.rs D t)).reverse

def vectorRegs (r : Nat) (v : Answer) : Regs :=
  [(r+3,v.word 3),(r+2,v.word 2),(r+1,v.word 1),(r,v.word 0)]

def Inputs.regs (x : Inputs) : Regs :=
  (List.range 8).reverse.flatMap fun j =>
    vectorRegs (79+16*j) (x.g j) ++ vectorRegs (72+16*j) (x.o j)

variable {D t} {A : Type} {p : Script A} {f : List A} {l : List Record}
  {n u v : Nat} {K : State → Prop} {action : Buffer → Nat → A}

def actions (action : Buffer → Nat → A) :=
  (List.range 8).flatMap fun j => [action .o j,action .g j]

structure Reads (D : Setup S) (t : S.Thread) (p : Script A) (action : Buffer → Nat → A) : Prop where
  meet : ∀ x j, p.meetings (action x j) = 0
  shape : ∀ x j, (x = .o ∨ x = .g) → j < 8 → ∀ w, p.shape (action x j) 0 (readVec (inputs D t x j) .weak w)

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

private theorem load4 {w : Buffer} {j pc : Nat} {b : Regs} {a : Src Reg} {ds : List Reg}
    (h : Active D t) (r : Reads D t p action) (hx : w = .o ∨ w = .g) (hj : j < 8)
    (hp : Nat.blt pc 573 = true) (hc : prepare.line pc = (none,.ld .weak (.sp .global) 4 ds a))
    (len : ds.length = 4) (ha : opd 0 b a = some (ofInt 64 (↑(slice D t w j) + 0)))
    (cont : ∀ z : Answer, p.Walk t K n (pc+1) 0 (Script.loaded b 4 ds z.told z.pick)
      f (vectorRead D t w j z::l)) :
    p.Walk t K (n+1) pc 0 b (action w j :: f) l := by
  have ok := h.slice_access hx hj
  rw [ofInt_add (b:=slice D t w j) (by simp) ok.lt] at ha
  refine Script.load (D.preText t h.launch) hp hc ha ?_ (r.meet _ _) (r.shape _ _ hx hj) ?_
  · rw [len]
    exact ok.elems (w:=4) (n:=4) t (.inl rfl)
  exact fun told pick _ => cont ⟨told,pick⟩

theorem read_inputs (h : Active D t) (r : Reads D t p action)
    (cont : ∀ x : Inputs, p.Walk t K n 153 0 (x.regs ++ afterLog D t u v)
      f (x.log D t ++ l)) :
    p.Walk t K (n+87) 66 0 (beforeSlices D t u v) (actions action ++ f) l := by
  have tx := D.preText t h.launch
  refine Go.alu tx rfl rfl rfl rfl rfl (reads_all h (j:=0) (by decide)) ?_
  refine Go.past tx rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.o) (j:=0) (.inl rfl) (by decide)) ?_
  refine load4 h r (w:=.o) (j:=0) (.inl rfl) (by decide) rfl rfl rfl rfl ?_
  intro o0
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.g) (j:=0) (.inr rfl) (by decide)) ?_
  refine load4 h r (w:=.g) (j:=0) (.inr rfl) (by decide) rfl rfl rfl rfl ?_
  intro g0
  refine Go.alu tx rfl rfl rfl rfl rfl (reads_all h (j:=1) (by decide)) ?_
  refine Go.past tx rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (row_part h (j:=1) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.o) (j:=1) (.inl rfl) (by decide)) ?_
  refine load4 h r (w:=.o) (j:=1) (.inl rfl) (by decide) rfl rfl rfl rfl ?_
  intro o1
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.g) (j:=1) (.inr rfl) (by decide)) ?_
  refine load4 h r (w:=.g) (j:=1) (.inr rfl) (by decide) rfl rfl rfl rfl ?_
  intro g1
  refine Go.alu tx rfl rfl rfl rfl rfl (reads_all h (j:=2) (by decide)) ?_
  refine Go.past tx rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (row_part h (j:=2) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.o) (j:=2) (.inl rfl) (by decide)) ?_
  refine load4 h r (w:=.o) (j:=2) (.inl rfl) (by decide) rfl rfl rfl rfl ?_
  intro o2
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.g) (j:=2) (.inr rfl) (by decide)) ?_
  refine load4 h r (w:=.g) (j:=2) (.inr rfl) (by decide) rfl rfl rfl rfl ?_
  intro g2
  refine Go.alu tx rfl rfl rfl rfl rfl (reads_all h (j:=3) (by decide)) ?_
  refine Go.past tx rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (row_part h (j:=3) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.o) (j:=3) (.inl rfl) (by decide)) ?_
  refine load4 h r (w:=.o) (j:=3) (.inl rfl) (by decide) rfl rfl rfl rfl ?_
  intro o3
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.g) (j:=3) (.inr rfl) (by decide)) ?_
  refine load4 h r (w:=.g) (j:=3) (.inr rfl) (by decide) rfl rfl rfl rfl ?_
  intro g3
  refine Go.alu tx rfl rfl rfl rfl rfl (reads_all h (j:=4) (by decide)) ?_
  refine Go.past tx rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (row_part h (j:=4) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.o) (j:=4) (.inl rfl) (by decide)) ?_
  refine load4 h r (w:=.o) (j:=4) (.inl rfl) (by decide) rfl rfl rfl rfl ?_
  intro o4
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.g) (j:=4) (.inr rfl) (by decide)) ?_
  refine load4 h r (w:=.g) (j:=4) (.inr rfl) (by decide) rfl rfl rfl rfl ?_
  intro g4
  refine Go.alu tx rfl rfl rfl rfl rfl (reads_all h (j:=5) (by decide)) ?_
  refine Go.past tx rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (row_part h (j:=5) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.o) (j:=5) (.inl rfl) (by decide)) ?_
  refine load4 h r (w:=.o) (j:=5) (.inl rfl) (by decide) rfl rfl rfl rfl ?_
  intro o5
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.g) (j:=5) (.inr rfl) (by decide)) ?_
  refine load4 h r (w:=.g) (j:=5) (.inr rfl) (by decide) rfl rfl rfl rfl ?_
  intro g5
  refine Go.alu tx rfl rfl rfl rfl rfl (reads_all h (j:=6) (by decide)) ?_
  refine Go.past tx rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (row_part h (j:=6) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.o) (j:=6) (.inl rfl) (by decide)) ?_
  refine load4 h r (w:=.o) (j:=6) (.inl rfl) (by decide) rfl rfl rfl rfl ?_
  intro o6
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.g) (j:=6) (.inr rfl) (by decide)) ?_
  refine load4 h r (w:=.g) (j:=6) (.inr rfl) (by decide) rfl rfl rfl rfl ?_
  intro g6
  refine Go.alu tx rfl rfl rfl rfl rfl (reads_all h (j:=7) (by decide)) ?_
  refine Go.past tx rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (row_part h (j:=7) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.o) (j:=7) (.inl rfl) (by decide)) ?_
  refine load4 h r (w:=.o) (j:=7) (.inl rfl) (by decide) rfl rfl rfl rfl ?_
  intro o7
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_slice h (x:=.g) (j:=7) (.inr rfl) (by decide)) ?_
  refine load4 h r (w:=.g) (j:=7) (.inr rfl) (by decide) rfl rfl rfl rfl ?_
  intro g7
  let x : Inputs := ⟨
    (fun j => match j with
      | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | 4 => o4 | 5 => o5 | 6 => o6 | _ => o7),
    (fun j => match j with
      | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | 4 => g4 | 5 => g5 | 6 => g6 | _ => g7)⟩
  refine Go.sel ?_ (cont x)
  repeat' first | exact True.intro | exact rfl | constructor

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.read_inputs
