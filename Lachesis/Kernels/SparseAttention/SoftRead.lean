import Kernels.SparseAttention.SoftStore
import Kernels.SparseAttention.Spec
import Proofs.Kit.AluTotal
import Proofs.Kit.Value.Packed

/-! # Pairing each local score with its peer's contribution -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Soft

def component (f : Nat → Nat) (i : Nat) := bits (f (i/2)) (32*(i%2)) 32

/-- The local words have already been masked. The peer's words
come in pairs in eight reads. -/
def Paired (x y score : Nat → Nat) : Prop := ∀ i < 16,
  (AluOp.flt .add Float.f32 2 .rn false false).gives
    [cat 32 (x (2*i+1)) (x (2*i)), y i] (score i)

theorem Paired.lane {x y score : Nat → Nat} (p : Paired x y score)
    {i : Nat} (hi : i < 32) (hx : x i < 2^32) :
    G .add [x i,component y i] (component score i) := by
  have he := Float.packed_lane (p (i/2) (by omega)) (i := i%2) (by omega)
  have e : bits (cat 32 (x (2*(i/2)+1)) (x (2*(i/2)))) (32*(i%2)) 32 = x i := by
    unfold cat bits
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · rw [h,show 2*(i/2)=i by omega]; omega
    · rw [h,show 2*(i/2)+1=i by omega]; omega
  simp only [List.map_cons,List.map_nil,e] at he
  exact he

def sums (score : Nat → Nat) : Regs :=
  (List.range 16).map fun i => (413+6*(i/2)+2*(i%2),score i)

end Soft
open Soft

def Tree.softRead (t : Thread k) (j : Nat) (next : Nat → Nat → Tree) : Tree :=
  let o := exchange (wp t) (ln t) j
  .ask (read ((List.range 2).map fun a => smBytesAt t.1 (o+a*8) 8) (fun _ _ => True))
    fun u p => next (values 8 u p 0) (values 8 u p 1)

def Tree.softAdd (t : Thread k) (a : Nat) (x : Nat → Nat) (next : (Nat → Nat) → Tree) : Tree :=
  softRead t 0 fun y0 y1 =>
  softRead t 1 fun y2 y3 =>
  softRead t 2 fun y4 y5 =>
  softRead t 3 fun y6 y7 =>
  softRead t 4 fun y8 y9 =>
  softRead t 5 fun y10 y11 =>
  softRead t 6 fun y12 y13 =>
  softRead t 7 fun y14 y15 =>
  let y := fun i => [y0,y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12,y13,y14,y15].getD i 0
  remember (Paired x y) fun score =>
    arrive t.1 (229600+8*(a%3)) (a/3) t.2.val 0 (next score)

theorem Walk.softRead (h : Setup k d) {j n pc m x y z : Nat} {b : Regs} {next : Nat → Nat → Tree}
    (hw : wp t < 4) (hj : j < 8) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .ld .weak (.sp .shared) 8 [x,y] (.disp 409 32 z)))
    (hz : z = 204800+512*j) (ha : b.lookup 409 = some (adr (4096*wp t + 16*ln t)))
    (cont : ∀ u v, Walk (env k d t) n (pc+1) m ((y,v)::(x,u)::b) (next u v)) :
    Walk (env k d t) (n+1) pc m b (Tree.softRead t j next) := by
  let o := exchange (wp t) (ln t) j
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have bound : o+16 ≤ smBytes := by unfold o exchange smBytes; omega
  have align : o%(8*2) = 0 := by unfold o exchange; omega
  refine Walk.load h (a := adr o) hp hc ?_ ?_ (fun u p _ => cont _ _)
  · rw [opd,ha]
    change some (ofInt 32 (((adr (4096*wp t + 16*ln t)) : Int) + (z : Int))) = _
    exact congrArg some (ofInt_add (by unfold adr o exchange; omega) (by unfold adr o exchange; omega))
  · have found := h.own t (.inl rfl) (by omega : o < smBytes) align (by decide)
    simp only [Env.elems,List.length_cons,List.length_nil,found,Option.isSome_some,guard,
      ↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
    refine mapM_all fun i hi => mapM_all fun l hl => ?_
    rw [List.mem_range] at hi hl
    rw [adr_add,adr_add]
    exact h.own t (.inl rfl) (by omega) (Nat.mod_one _) (Nat.mod_one _)

end Lachesis.SparseAttention
