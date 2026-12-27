import Kernels.AllReduce.Poll.Code
import Kernels.AllReduce.Poll.Update
import Proofs.Kit.Flow.Arith

/-!
# A point in either polling sequence

The program counter bounds elapsed steps because every branch goes
forward. Registers for the addresses survive the whole sequence. A load
replaces precisely four data registers. Other destinations are all in
the temporary interval.
-/

namespace Lachesis.AllReduce.Poll
open Front Flow

structure Input where
  e : Env Reg Location
  good : Record → Prop
  T : Track e good
  line : Nat → Flow.Line
  N : Nat
  g : Layout
  code : Code line N g
  text : OfText e line N 0
  i : Nat
  m : Nat
  bank : Regs
  v : Nat → Nat
  start : T.Walk i i g.start m bank []
  addr : ∀ q < g.count, bank.lookup (g.ptr q) = some (v q)

structure Stage (A : Input) (pc loaded k : Nat) where
  j : Nat
  b : Regs
  rs : Log
  V : Values
  walk : A.T.Walk A.i j pc A.m b rs
  time : j + A.g.start ≤ A.i + pc
  saved : ∀ x, x < A.g.data ∨ A.g.top ≤ x → b.lookup x = A.bank.lookup x
  regs : ∀ q < loaded, ∀ w < 4, b.lookup (A.g.data+4*q+w) = some (V q w)
  result : Result A.e A.g.count A.v rs V loaded k

theorem disp {b : Regs} {a x : Nat} (has : b.lookup a = some x) :
    opd 0 b (.disp a 64 0) = some (x % 2^64) := by
  rw [opd,has]
  change some (ofInt 64 ((x : Int) + 0)) = _
  rw [Int.add_zero,ofInt]
  rw [show (x : Int) % 2 ^ 64 = ((x % 2 ^ 64 : Nat) : Int) by push_cast; rfl,Int.toNat_natCast]

namespace Stage

variable {A : Input} {pc pc' k k' loaded loaded' q w : Nat}

def start (A : Input) : Stage A A.g.start 0 0 :=
  ⟨A.i,A.bank,[],_,A.start,le_rfl,fun _ _ => rfl,
    fun _ h => (Nat.not_lt_zero _ h).elim,Result.start _ _ _⟩

theorem ptr (s : Stage A pc loaded k) (hq : q < A.g.count) :
    s.b.lookup (A.g.ptr q) = some (A.v q) :=
  (s.saved _ (.inl (A.code.ptr _ hq))).trans (A.addr _ hq)

/-- Instructions acting only on temporary registers. -/
def move (s : Stage A pc A.g.count k) {j' : Nat} {b' : Regs}
    (p : A.T.Walk A.i j' pc' A.m b' s.rs)
    (cost : j' + pc ≤ s.j + pc')
    (keep : ∀ x, x < A.g.tmp ∨ A.g.top ≤ x → b'.lookup x = s.b.lookup x) :
    Stage A pc' A.g.count k :=
  ⟨j',b',s.rs,s.V,p,by have := s.time; omega,
   fun x h => (keep _ (by unfold Layout.tmp; omega)).trans (s.saved x h),
   fun q hq w hw => (keep _ (.inl (by unfold Layout.tmp; omega))).trans (s.regs q hq w hw),
   s.result⟩

def checked (s : Stage A pc loaded k) (yes : ∀ q < loaded, ∀ w < 4,
    k ≤ 4*q+w → 4*q+w < k' → s.V q w % 2^32 ≠ 2^31) : Stage A pc loaded k' :=
  { s with result := s.result.checked yes }

theorem load (s : Stage A pc loaded k) (hq : q < A.g.count) (hp : pc < A.N)
    (hc : A.line pc = (none,Poll.load (A.g.data+4*q) (A.g.ptr q)))
    (present : ∀ a < loaded', a ≠ q → a < loaded)
    (prior : ∀ a < loaded', a ≠ q → ∀ w < 4, 4*a+w < k' → 4*a+w < k)
    (current : ∀ {mem}, Located A.e A.g.count A.v mem → ∀ w < 4, 4*q+w < k' → Tested mem s.rs q w s.j) :
    Nonempty (Stage A (pc+1) loaded' k') := by
  obtain ⟨U,r,p,h⟩ := read s.walk A.text (Nat.blt_eq.mpr hp) hc (disp (s.ptr hq))
  obtain ⟨lo,hi,-⟩ := A.code.group _ hq
  unfold Layout.tmp at lo
  refine ⟨s.j+1,_,_,_,p,by have := s.time; omega,?_,?_,s.result.load hq s.j h present prior current⟩
  · intro x hx
    exact (put4_else (by omega)).trans (s.saved x hx)
  · intro a ha w hw
    by_cases e : a = q
    · subst a
      rw [Function.update_self]
      exact put4_here hw
    · rw [Function.update_of_ne e,put4_else (by omega)]
      exact s.regs _ (present _ ha e) _ hw

theorem waitReload {d a : Nat} (s : Stage A pc A.g.count (4*q+w))
    (hq : q < A.g.count) (hw : w < 4) (hp : pc+1 < A.N)
    (lo : A.g.tmp ≤ d) (hi : d+2 ≤ A.g.top)
    (hc : A.line pc = (none,spin d a))
    (hr : A.line (pc+1) = (none,Poll.load (A.g.data+4*q) (A.g.ptr q)))
    (addr : opd 0 s.b (.disp a 64 0) = some ((A.v q + 4*w)%2^64)) :
    Nonempty (Stage A (pc+2) A.g.count (4*q+w+1)) := by
  obtain ⟨x,y,r,p,h⟩ := wait s.walk A.text (Nat.blt_eq.mpr (by omega)) hc addr
  obtain ⟨new,test⟩ := s.result.spin hq hw s.j h
  unfold Layout.tmp at lo
  let t : Stage A (pc+1) A.g.count (4*q+w) :=
    ⟨s.j+1,_,_,s.V,p,by have := s.time; omega,
      fun z hz => by rw [lookup_ne (by omega),lookup_ne (by omega)]; exact s.saved _ hz,
      fun a ha b hb => by rw [lookup_ne (by omega),lookup_ne (by omega)]; exact s.regs _ ha _ hb,new⟩
  apply t.load hq hp hr (by intros; omega) (by intros; omega)
  intro mem loc b hb bk
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ bk) with lt|eq
  · obtain ⟨i,u,c,read,-,passed⟩ := new.words loc _ hq
    have le := (p.path.record read).2.1.le
    simpa only [List.append_nil] using (passed _ hb lt).extend [] le
  · have eq : b = w := by omega
    subst b
    simpa only [List.append_nil] using (test loc).extend [] (Nat.le_succ _)

end Stage
end Lachesis.AllReduce.Poll
