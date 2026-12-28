import Kernels.FA4Backward.Main.LoadReadModes
import Kernels.FA4Backward.Main.Roles
import Kernels.FA4Backward.Embedding

/-! # Action intervals for loader handshakes

Number the initial, steady and final intervals in program order.
The first two warps have separate initial and final intervals even
in the one-tile case. Compute warps have just one interval per tile.
Ordinal arithmetic is on these actual lists, including the lane-
dependent lengths of the elected parts. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {p i j x y : Nat} {a : Act}

structure Book where
  pre : List Act
  turn : Nat → List Act
  count : Nat

namespace Book

def page (b : Book) (i : Nat) := (List.range' 0 i).flatMap b.turn

def baseAt (b : Book) (i : Nat) := b.pre.length + (b.page i).length

def Exact (b : Book) (xs : List Act) := ∃ ys, xs = b.pre ++ b.page b.count ++ ys

variable {b : Book} {xs : List Act}

theorem Exact.get (h : b.Exact xs) (hi : i < b.count) (hx : (b.turn i)[x]? = some a) :
    xs[b.baseAt i+x]? = some a := by
  obtain ⟨ys,rfl⟩ := h
  have eq : b.page b.count = b.page i ++ b.turn i ++
      (List.range' (i+1) (b.count-(i+1))).flatMap b.turn := by
    unfold page
    conv => lhs; rw [show b.count = i+(b.count-(i+1)+1) by omega]
    rw [← List.range'_append_1,Nat.zero_add,List.range'_succ,List.flatMap_append,
      List.flatMap_cons,List.append_assoc]
  unfold baseAt
  rw [eq]
  simp only [List.append_assoc]
  rw [← List.append_assoc b.pre,← List.length_append,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1,hx]

theorem apart (b : Book) (lt : i < j) (hx : x < (b.turn i).length) :
    b.baseAt i+x < b.baseAt j := by
  have eq : b.page j = b.page i ++ b.turn i ++
      (List.range' (i+1) (j-(i+1))).flatMap b.turn := by
    unfold page
    conv => lhs; rw [show j = i+(j-(i+1)+1) by omega]
    rw [← List.range'_append_1,Nat.zero_add,List.range'_succ,List.flatMap_append,
      List.flatMap_cons,List.append_assoc]
  unfold baseAt
  rw [eq,List.length_append,List.length_append]
  omega

def sandwich (first : List Act) (step : Nat → List Act) (n : Nat)
    (last : List Act) : Nat → List Act
  | 0 => first
  | i+1 => if i < n then step i else last

theorem span (first : List Act) (step : Nat → List Act) (n : Nat) (last : List Act) :
    (List.range' 0 (n+2)).flatMap (sandwich first step n last) =
      first ++ ((List.range' 0 n).flatMap step ++ last) := by
  have shift : List.range' 1 (n+1) = (List.range' 0 (n+1)).map Nat.succ := by
    apply List.ext_getElem
    · simp
    intro j hj hj'
    simp [List.getElem_range',Nat.add_comm]
  rw [List.range'_succ,List.flatMap_cons,sandwich,shift,List.flatMap_map]
  rw [List.range'_concat,List.flatMap_append,List.flatMap_singleton,zero_add,one_mul]
  have eq : (List.range' 0 n).flatMap (fun a => sandwich first step n last a.succ) =
      (List.range' 0 n).flatMap step := by
    apply List.flatMap_congr
    intro i hi
    have lt : i < n := by simpa using (List.mem_range'_1.mp hi).2
    simp only [Function.comp_apply,sandwich,lt,↓reduceIte]
  rw [eq]
  simp [sandwich]

end Book

def lead (D : Setup S) (t : S.Thread) := prologue D t ++ [firstAction t]

def loadBook (D : Setup S) (t : S.Thread) : Book :=
  let n := work D t-1
  ⟨lead D t,Book.sandwich (start D t) (step D t) n (drain D t n),n+2⟩

def mmaBook (D : Setup S) (t : S.Thread) : Book :=
  let n := work D t-1
  ⟨lead D t ++ Issuer.start t,
    Book.sandwich (Issuer.warm D t ++ [Issuer.waitAt t 320 0])
      (Issuer.turn D t) n (Issuer.a1446 D t n),n+2⟩

def oddBook (D : Setup S) (t : S.Thread) : Book :=
  let n := work D t-1
  ⟨lead D t ++ Issuer.start t,
    Book.sandwich (Issuer.Odd.start D t) (Issuer.Odd.step D t) n
      (Issuer.Odd.endTile D t n),n+2⟩

def statBook (D : Setup S) (t : S.Thread) : Book :=
  ⟨lead D t ++ Compute.before t,Compute.iteration D t,work D t⟩

theorem load_exact (D : Setup S) (h : warp t = 13) :
    (loadBook D t).Exact (Main.actions D t) := by
  refine ⟨[fixed exitRecord],?_⟩
  simp only [Main.actions,role,h,show ¬13<4 by decide,show ¬13<12 by decide,
    show ¬(13:Nat)=12 by decide,↓reduceIte,loadBook,Book.page,Book.span,lead,program,actions,
    List.append_assoc,List.cons_append,List.nil_append]

theorem mma_exact (D : Setup S) (h : warp t = 12) (even : block t%2 = 0) :
    (mmaBook D t).Exact (Main.actions D t) := by
  refine ⟨Issuer.close t ++ [fixed exitRecord],?_⟩
  rw [issuer_path D h]
  simp only [Issuer.program,Issuer.leg,Issuer.products,Issuer.more,Issuer.turns,even,
    ↓reduceIte,mmaBook,Book.page,Book.span,lead,
    List.append_assoc,List.cons_append,List.nil_append]

theorem odd_exact (D : Setup S) (h : warp t = 12) (odd : block t%2 ≠ 0) :
    (oddBook D t).Exact (Main.actions D t) := by
  refine ⟨Issuer.close t ++ [fixed exitRecord],?_⟩
  rw [issuer_path D h]
  simp only [Issuer.program,Issuer.leg,Issuer.Odd.program,Issuer.more,Issuer.Odd.rounds,odd,
    ↓reduceIte,oddBook,Book.page,Book.span,lead,
    List.append_assoc,List.cons_append,List.nil_append]

theorem stat_exact (D : Setup S) (h : 4 ≤ warp t ∧ warp t < 12) :
    (statBook D t).Exact (Main.actions D t) := by
  refine ⟨Final.program D t,?_⟩
  simp only [Main.actions,role,ite_eq_right (not_lt.mpr h.1),ite_eq_left h.2,Compute.program,
    Compute.iterations,statBook,Book.page,lead,List.append_assoc,List.cons_append,List.nil_append]

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Book.Exact.get
#print axioms Lachesis.Backward.Main.Load.mma_exact
