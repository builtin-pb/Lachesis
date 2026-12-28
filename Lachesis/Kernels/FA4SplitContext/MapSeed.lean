import Kernels.FA4SplitContext.MapSlot

/-! # The elected W14 lane copies all 1024 bits

The second 64-byte portion is copied first. Each write transfers exactly
four 64-bit words, by the same 8-byte fields that were loaded. -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {a n m pc j : Nat} {P D : Nat → List L} {ls : List L}
  {rs : Regs} {tail : List (Entry L)}

def word (b j : Nat) := b.field (8*j) 8

def seed (pc : Nat) (D : Nat → List L) (b j : Nat) : Entry L where
  pc := pc
  shape _ out := out = ⟨[[.acc ⟨D j, .write .weak (word b j)⟩,
    .acc ⟨D (j+1), .write .weak (word b (j+1))⟩,
    .acc ⟨D (j+2), .write .weak (word b (j+2))⟩,
    .acc ⟨D (j+3), .write .weak (word b (j+3))⟩]],[]⟩

variable (text : OfText e forward.line 5309 0) (slot : Slot e a P D ls)
include text slot

theorem four (b : Nat) (hj : j < 4) {args : List (Src Reg)}
    (hp : Nat.blt pc 5309 = true)
    (hc : forward.line pc = (none,.st .weak (.sp .global) 8 (.disp 659 64 (32*j : Nat)) args))
    (hlen : args.length = 4) (base : rs.lookup 659 = some a)
    (data : vals 0 rs args =
      some [word b (4*j),word b (4*j+1),word b (4*j+2),word b (4*j+3)])
    (next : Walk e n (pc+1) m rs tail) :
    Walk e (n+1) pc m rs (seed pc D b (4*j) :: tail) := by
  have room := slot.room
  have addr : opd 0 rs (.disp 659 64 (32*j : Nat)) = some (a+32*j) := by
    rw [opd,base]
    change some (ofInt 64 (((a : Nat) : Int) + ((32*j : Nat) : Int))) = _
    rw [ofInt_add (b:=a+32*j) (by omega) (by omega)]
  let i : Instr Reg := .st .weak (.sp .global) 8 (.disp 659 64 (32*j : Nat)) args
  have step (s : State) (hs : At (fun _ => True) s pc m rs) (u : Told) (d : Pick) :
      Instr.step e s u d i = some (⟨[[.acc ⟨D (4*j),.write .weak (word b (4*j))⟩,
        .acc ⟨D (4*j+1),.write .weak (word b (4*j+1))⟩,
        .acc ⟨D (4*j+2),.write .weak (word b (4*j+2))⟩,
        .acc ⟨D (4*j+3),.write .weak (word b (4*j+3))⟩]],[]⟩,s.adv) := by
    simp only [i,Instr.step,hs.kn.opd text addr,hlen,slot.store j hj,hs.kn.opds text data,
      Option.bind_eq_bind,Option.bind_some]
    change some ((⟨[[.acc ⟨D (4*j),.write .weak (word b (4*j)%2^64)⟩,
        .acc ⟨D (4*j+1),.write .weak (word b (4*j+1)%2^64)⟩,
        .acc ⟨D (4*j+2),.write .weak (word b (4*j+2)%2^64)⟩,
        .acc ⟨D (4*j+3),.write .weak (word b (4*j+3)%2^64)⟩]],[]⟩ : StepOut L),s.adv) = _
    have fit (j : Nat) : word b j < 2^64 := Nat.mod_lt _ (by decide)
    simp only [Nat.mod_eq_of_lt (fit _)]
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s out z hs ⟨u,d,h⟩
  rw [step s hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

#print axioms four
end Lachesis.FA4SplitContext.Tile
