import Kernels.GatedDelta.MeetStep

/-! # Warp register exchange and election

A shuffle offers the low 32 bits of this lane's source. Its continuation
may rely on a particular value in the selected lane. An election needs
no reply check since the launch fixes the winning lane for the mask.
-/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded}

namespace Tree

def shuffle (t : Thread k) (pc arg : Nat) (j : Fin 32) (y : Nat) (q : Tree) : Tree :=
  .ask (meeting t pc arg false (fun _ => true) (fun _ _ => []) (fun u _ => (u.ins j).isSome)
    (fun u _ => (u.ins j).map Offer.arg = some y)) fun _ _ => q

def shfl (t : Thread k) (pc arg y : Nat) (q : Tree) : Tree :=
  shuffle t pc arg 0 y q

def elect (t : Thread k) (pc : Nat) (q : Tree) : Tree :=
  .ask (meeting t pc 0 false (fun _ => true) (fun _ _ => []) (fun _ _ => true)
    (fun _ _ => True)) fun _ _ => q

end Tree

namespace Walk
variable {t : Thread k} {pc m n : Nat} {b : Regs} {q : Tree}

/-- General shuffle, including the partially active first lanes of an up-shuffle. -/
theorem shuffle (h : Setup k d) {x p v y j sh bound : Nat} {good : Bool}
    {a : Src Nat} {md : ShflMode}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .shfl md x p a (.imm sh) (.imm bound) (.imm full)))
    (ha : opd 0 b a = some v) (src : shflSrc md (ln t) sh bound = (j,good))
    (cont : Walk (env k d t) n (pc+1) (m+1) ((p, if good then 1 else 0)::(x,y)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.shuffle t pc (v % 2^32) (Fin.ofNat 32 j) y q) := by
  refine meet h (after := fun s u _ => (u.ins (Fin.ofNat 32 j)).map fun o =>
    (s.set x o.arg).set p (if good then 1 else 0)) hp hc rfl ?_ ?_ ?_
  · intro s hs u pick
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,
      show s.val (env k d t) (.imm sh) = some sh from rfl,
      show s.val (env k d t) (.imm bound) = some bound from rfl,
      show (env k d t).lane.val = ln t from rfl,src,Option.bind_eq_bind,Option.bind_some]
    rfl
  · intros
    exact Option.isSome_map
  · intro s u v z hs step got
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp step
    rw [ho,Option.map_some,Option.some.injEq] at got
    subst y
    exact ⟨_,(hs.set x o.arg).set p _,cont⟩

theorem shfl (h : Setup k d) {x p v y : Nat} {a : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .shfl .idx x p a (.imm 0) (.imm 31) (.imm full)))
    (ha : opd 0 b a = some v)
    (cont : Walk (env k d t) n (pc+1) (m+1) ((p,1)::(x,y)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.shfl t pc (v % 2^32) y q) :=
  shuffle h (j := 0) (good := true) hp hc ha (by simp [shflSrc]) cont

theorem elect (h : Setup k d) {r p x : Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .elect r p (.imm full)))
    (hx : x = k.leader t.1 (wp t) full % 32)
    (cont : Walk (env k d t) n (pc+1) (m+1) ((p,if x = ln t then 1 else 0)::(r,x)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.elect t pc q) := by
  refine meet h (after := fun s _ _ => some ((s.set r x).set p (if x = ln t then 1 else 0)))
    hp hc rfl ?_ (fun _ _ _ => rfl) ?_
  · intro s hs u pick
    subst x
    change ((env k d t).elected full).bind _ = _
    rw [show (env k d t).elected full = _ from k.env_elected d t.1
      (by have := h.tid t; have := h.nthreads; omega)]
    simp only [Option.bind_some,Fin.ext_iff]
    rfl
  · intro s u v z hs step _
    obtain rfl := Option.some.inj step
    exact ⟨_,(hs.set r x).set p _,cont⟩

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.shfl
#print axioms Lachesis.GatedDelta.Walk.elect
