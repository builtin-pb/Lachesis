import Kernels.DeepSeekRouter.Producer.Selection

/-! # Lane queue representation at the expert reductions

Keep the four queue entries in explicit registers. The list equality
connects the register transition to the ranking proof. -/

namespace Lachesis.Router.Producer

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  fits : ∀ z ∈ [a,b,c,d], z < 2^64

namespace Quad

def entries (x : Quad) := [x.a,x.b,x.c,x.d]

def sorted (a b c d : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (hc : c < 2^64) (hd : d < 2^64) : Quad :=
  let ys := Key.order4 a b c d
  ⟨ys.getD 0 0,ys.getD 1 0,ys.getD 2 0,ys.getD 3 0, by
    intro z hz
    have mem := (Key.order4_spec ha hb hc hd).1 z |>.mp hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> assumption⟩

def next (x : Quad) (m pad : Nat) (hp : pad < 2^64) : Quad :=
  let p := AluOp.apply (.setp .eq 64 false) [m,x.a]
  ⟨AluOp.apply .selp [x.b,x.a,p],AluOp.apply .selp [x.c,x.b,p],
    AluOp.apply .selp [x.d,x.c,p],AluOp.apply .selp [pad,x.d,p], by
    intro z hz
    have hm : z ∈ Key.shift m pad x.entries := by rw [entries,Key.shift_four]; exact hz
    unfold Key.shift at hm
    split at hm
    · exact x.fits z hm
    rcases List.mem_append.mp hm with h|h
    · exact x.fits z (List.mem_of_mem_tail h)
    · rwa [List.mem_singleton.mp h]⟩

theorem next_entries (x : Quad) (m pad : Nat) (hp : pad < 2^64) :
    (x.next m pad hp).entries = Key.shift m pad x.entries := (Key.shift_four ..).symm

theorem head_lt (x : Quad) : x.a < 2^64 := x.fits _ List.mem_cons_self

end Quad
end Lachesis.Router.Producer
