import Kernels.FA4SplitContext.W15Tail

/-! # The elected lane writes the words before its full release -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n v h b s : Nat} (ht : t.1.val = 1)

def args (n v h b s : Nat) : Regs :=
  (587,v)::(588,h)::(369,b)::(635,s)::cycle n

def message (v h b s : Nat) : Packet := ⟨v%2^32,h%2^32,b%2^32,s%2^32⟩

def offer (x : Nat) (d : Packet) : Entry Location :=
  {pc:=731,shape:=fun _ r => r = d.stores x}

def Verified (c : FA4SplitContext.Call) (v h b s : Nat) := Packet.Valid (message v h b s) c

theorem good (ok : b%2^32 ≠ c.batch → h%2^32 < 16 ∧ s%65536 < c.splits) :
    Verified c v h b s := by
  constructor
  · intro k hk
    interval_cases k <;> exact Nat.mod_lt _ (by decide)
  intro h'
  obtain ⟨a,d⟩ := ok h'
  exact ⟨a,(show s%2^32%65536 < c.splits by omega)⟩

include ht

theorem store (chosen : Elected H t) (ok : Verified c v h b s)
    (next : Proof H t n 2 m 732 (cycle n)) :
    Proof H t n 1 m 731 (args n v h b s) := by
  let e := S.prog.env t
  let x := t.2.1.val
  let packet := message v h b s
  let xs : List (Src Reg) := [.reg 587,.reg 588,.reg 369,.reg 635]
  let i : Instr Reg := .st .weak (.sp .shared) 4 (.disp 37 32 2384) xs
  let box : Tile.Mail e (Tile.shared x) := Tile.mail H ht
  have text : OfText e forward.line 5309 0 := Tile.text H ht
  have step (y : State) (hs : At (fun _ => True) y 731 y.meets (args n v h b s)) (u : Told) (d : Pick) :
      Instr.step e y u d i = some (packet.stores x,y.adv) := by
    have dst : opd 0 (args n v h b s) (.disp 37 32 2384) = some 3408 := rfl
    have data : vals 0 (args n v h b s) xs = some [v,h,b,s] := rfl
    simp only [i,Instr.step,hs.kn.opd text dst,show xs.length = 4 from rfl,box.words,
      hs.kn.opds text data,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine action ht (item:=offer x packet) (op:=i) rfl rfl
    (fun y hs => ⟨.all,.all,_,_,step y hs _ _⟩) ?_ (fun Q => .store Q chosen ok) ?_ next
  · rintro y r z hs ⟨u,d,h⟩
    rw [step _ hs] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨rfl,hs.next.pc,fun _ _ hx => hs.kn (Keeps.lookup ?_ hx)⟩
    repeat' first | exact True.intro | refine And.intro rfl ?_
  intro k r Q sh hr vis
  change r = packet.stores x at sh
  subst r
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  exact Q.next (phase Q.start hr) (by decide) (by omega)
    (fun _ => ⟨packet,hr,e,0,_,ev⟩) (by omega)

theorem publish (chosen : Elected H t) (ok : Verified c v h b s)
    (next : Proof H t n 3 m 734 (cycle n)) :
    Proof H t n 1 m 731 (args n v h b s) := by
  refine store ht chosen ok ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine signal ht (tx:=0) (n':=n) (h':=3) rfl rfl rfl (Tile.mail H ht).full
    rfl rfl (by decide) (fun q => .tell q chosen) ?_ (by simp [cycle,fixed]) ?_
  · rintro i r Q ⟨v,rfl⟩ hr _
    exact Q.next (phase Q.start hr) (by decide) (by omega) (by omega) (by omega)
  refine select ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.publish
