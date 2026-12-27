import Kernels.MoeDispatch.Combine.Vector
import Kernels.MoeDispatch.Sites

/-! # The two loads of a live input

First read the compacted address from shared memory. At the second
load the thread may receive any reply. When the event is present the
per-byte history identifies the four words of that reply. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow
open AllReduce (sharedBytes readVec Track Record Location reply)

def address (κ x : Nat) (C : Calls) (j r : Nat) (d : Rows) (k : Nat) :=
  oneRead (sharedBytes κ x sourcesName (8*k) 8) (.num (pointer C j r d k))

def vectorRead (κ : Nat) (C : Calls) (j r : Nat) (d : Rows) (k a : Nat) (f : Fetch) :=
  readVec (heapVec κ (d.peer k) (row C j r d k + 16*a) 4 4) .weak f.told

variable {C : Calls} {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {j r a k i s pc m y z x w : Nat}
    {b : Regs} {rs : List (Nat × Record)} {d : Rows} {op : Src Reg}

theorem fetch_ptr (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j)) (hs : Sources good t.1.val t.2.1.val C j r d)
    (hk : k < d.count) (p : T.Walk i s pc m b rs) (lt : Nat.blt pc Site.combineEnd = true)
    (line : combineText.line pc = (none,.ld .weak (.sp .shared) 8 [x] op))
    (addr : opd 0 b op = some (1024+8*k)) :
    T.Walk i (s+1) (pc+1) m ((x,pointer C j r d k)::b)
      (rs ++ [(s,address t.1.val t.2.1.val C j r d k)]) := by
  have bound := (read_address H t hr hj hd hk (by decide : 0 < 896)).1
  exact p.readKnown h lt line addr (H.source_vec t hc (hk.trans_le hd.size)) (hs k hk) bound

theorem fetch_vec (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j)) (hk : k < d.count) (ha : a < 896)
    (p : T.Walk i s pc m b rs) (lt : Nat.blt pc Site.combineEnd = true)
    (line : combineText.line pc = (none,.ld .weak .generic 4 [x,y,z,w] op))
    (addr : opd 0 b op = some (pointer C j r d k + 16*a)) :
    ∃ f : Fetch, T.Walk i (s+1) (pc+1) m
      ((w,reply f.told f.pick 3)::(z,reply f.told f.pick 2)::
       (y,reply f.told f.pick 1)::(x,reply f.told f.pick 0)::b)
      (rs ++ [(s,vectorRead t.1.val C j r d k a f)]) := by
  obtain ⟨u,c,q⟩ := p.read4 h lt line addr (read_address H t hr hj hd hk ha).2
  exact ⟨⟨u,c⟩,q⟩

end Lachesis.Dispatch.Combine
