import Kernels.GatedDelta.StateResidue
import Kernels.GatedDelta.HostSlots

/-! # The state's warps at the two ends of a task

A row of the state goes from its slot to Tensor Memory in four quarters
of 32 columns, zeros in place of a fresh slot, and back. The quarters of
the text are alike up to their lines and registers. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m pc w a M M' : Nat} {F : Nat → Nat} {q : Tree} {ls : List (List Loc)} {addr : Src Nat}

theorem Walk.sub (hm : M &&& M' = M') (cont : Walk (env k d t) n pc m (bank M' F) q) : Walk (env k d t) n pc m (bank M F) q := by
  refine Walk.forget cont fun r v hv => ?_
  rw [bank_lookup] at hv ⊢
  split at hv
  · next hr => rw [ite_eq_left (show M.testBit r = true by rw [← hm, Nat.testBit_and, Bool.and_eq_true] at hr; exact hr.1)]; exact hv
  · cases hv

theorem Walk.gld (h : Setup k d) {ds : List Nat} (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.ld .weak (.sp .global) w ds addr))
    (hr : ∀ r ∈ srcRegs addr, M.testBit r = true) (ha : look F addr = a) (hb : (env k d t).elems (.sp .global) w ds.length a = some ls)
    (hM : bits1 ds M = M) {K : (Nat → Nat) → Tree}
    (cont : ∀ F', (∀ r ∉ ds, F' r = F r) → Walk (env k d t) n (pc+1) m (bank M F') (K F')) :
    Walk (env k d t) (n+1) pc m (bank M F) (Tree.op (env k d t) t pc F K (.gld w ls ds)) := by
  refine Walk.load h hp hc (by rw [bank_opd hr, ha]) hb fun u v _ => ?_
  rw [Ctl.put_eq]
  have e : (ds.zipIdx.map fun r => (r.1, values w u v r.2)).map Prod.fst = ds := by
    rw [List.map_map]; exact List.zipIdx_map_fst 0 ds
  exact Walk.over e (hM.symm ▸ cont _ fun r hr => over_off (e.symm ▸ hr))

theorem Walk.gst (h : Setup k d) {srcs : List Nat} (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.st .weak (.sp .global) w addr (srcs.map .reg)))
    (hr : ∀ r ∈ srcRegs addr, M.testBit r = true) (hs : ∀ r ∈ srcs, M.testBit r = true) (ha : look F addr = a)
    (hb : (env k d t).elems (.sp .global) w srcs.length a = some ls) {K : (Nat → Nat) → Tree}
    (cont : Walk (env k d t) n (pc+1) m (bank M F) (K F)) :
    Walk (env k d t) (n+1) pc m (bank M F) (Tree.op (env k d t) t pc F K (.gst w ls srcs)) := by
  refine Walk.store h hp hc (by rw [bank_opd hr, ha]) ?_ (by rw [List.length_map]; exact hb) cont
  rw [bank_vals]
  · rw [List.map_map]; rfl
  · intro r hr
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain rfl := List.mem_singleton.1 hr
    exact hs _ hx

namespace State
open Inverse (hold tell)
variable {p i j : Nat}

/-- Quarter `j` of a row in slot `slot`, head `h`: four pairs of numbers at a time. -/
def pairs (k : KLaunch) (slot h p j i : Nat) : List (List Loc) := (List.range 4).map fun y => gl k (stateAt k slot h p (2*(4*(4*j+i)+y))) 8

/-! ## The load -/

def zeros (j : Nat) : List Code := [.run (List.range' (2261+40*j) 17) []]
def reads (k : KLaunch) (slot h p j : Nat) : List Code :=
  (List.range 4).map fun i => .op (2279+40*j+i) (.gld 8 (pairs k slot h p j i) (List.range' (2419+50*j+4*i) 4))
def fill (j : Nat) : List Code := [.run (List.range' (2284+40*j) 16) [], .op (2300+40*j) (.tcSt .s32x32b 0 0 (32*j) (List.range' (2436+50*j) 32))]
/-- The last quarter, and the row's hand-over: its warps meet, and one of the 128 threads tells. -/
def filled (p i n : Nat) : List Code :=
  [.run (List.range' 2403 18) [], .op 2421 (.tcSt .s32x32b 0 0 96 (List.range' 2587 32)), .op 2422 (.tcWait true), .op 2423 (.bar .state), .run [2424] []] ++
    if p = 0 then [.run [2425] [], .op 2426 (tell .state false i n 0 0 2620)] else []

def load (k : KLaunch) (slot h : Nat) (fresh : Bool) (p i n : Nat) : List Code :=
  let part (j : Nat) := zeros j ++ if fresh then [] else reads k slot h p j
  part 0 ++ fill 0 ++ (part 1 ++ fill 1) ++ (part 2 ++ fill 2) ++ (part 3 ++ filled p i n)

/-- The registers that the end of the load finds as they were. -/
def carried : List Nat := (others.filter fun r => r != 2631 && r != 2632) ++ (keys (fixed 0)).filter (· != 2585) ++ [293,294,2380,2382,2381,2317,2316,2388,2389,2401,2417]
/-- The register that says whether the slot is fresh. -/
def guard (j : Nat) : Nat := if j = 0 then 2412 else 2435 + 50*(j-1)
def start (p : Nat) : Regs := (fixed p).filter fun x => x.1 != 2585
def loadMask (j : Nat) : Nat := bits1 [guard j] (bits1 carried 0)
def tookMask (j : Nat) : Nat := bits1 (List.range' (2419+50*j) 16) (loadMask j)

noncomputable def checkZeros (p j : Nat) := part (4+p/32) (p%32) (2261+40*j) (2278+40*j) [] [] (loadMask j) (tookMask j) (bits1 (guard j :: carried) 0) (zeros j)
noncomputable def checkFill (p j : Nat) := part (4+p/32) (p%32) (2284+40*j) (2301+40*j) (start p) [] (bits1 [guard (j+1)] (tookMask j)) (loadMask (j+1)) (bits1 (guard (j+1) :: carried) 0) (fill j)
noncomputable def checkFilled (p i n : Nat) := part (4+p/32) (p%32) 2403 2427 ((2325,p) :: start p) [(2585,1344)] (tookMask 3) (bits1 (2585 :: carried) 0) (bits1 carried 0) (filled p i n)

/-! ## The store -/

def takes (j : Nat) : Nat := if j = 0 then 3758 else 3761 + 22*j
/-- The registers of a quarter, as loaded and as pairs. -/
def loaded (j : Nat) : Nat := if j = 0 then 4690 else 4693 + 48*j
def paired (j : Nat) : Nat := if j = 0 then 4722 else 4725 + 48*j
def empty (j : Nat) : List Code := [.op (takes j) (.tcLd .s32x32b 0 0 (32*j) (List.range' (loaded j) 32)), .run (List.range' (takes j+1) 16) []]
def writes (k : KLaunch) (slot h p j : Nat) : List Code :=
  (List.range 4).map fun i => .op (3779+22*j+i) (.gst 8 (pairs k slot h p j i) [paired j+15-4*i, paired j+14-4*i, paired j+13-4*i, paired j+12-4*i])
/-- The row is read and stored: the thread returns the state. -/
def emptied (p i n : Nat) : List Code :=
  [.op 3849 (.tcWait false), .op 3850 (.fence .tcBefore), .run [3851] [], .op 3852 (tell .state true i n 0 p 4886), .run [3853,3854] [3853,3854]]

def save (k : KLaunch) (slot h p i n : Nat) : List Code :=
  empty 0 ++ writes k slot h p 0 ++ (empty 1 ++ writes k slot h p 1) ++ (empty 2 ++ writes k slot h p 2) ++ (empty 3 ++ writes k slot h p 3) ++ emptied p i n

def kept : List Nat := (others.filter fun r => r != 2631 && r != 2632) ++ keys (fixed 0) ++ [293,294,2380,2382,2381,2317,2316]
def saveMask (j : Nat) : Nat := bits1 (List.range' (paired j) 16) (bits1 (4739 :: 4740 :: kept) 0)
def flips (s : Nat) : Regs := [(2383,1-s%2), (2380,s%2)]

noncomputable def checkEmpty0 (p : Nat) := part (4+p/32) (p%32) 3758 3775 (fixed p) [] (bits1 (4684 :: 4689 :: kept) 0) (bits1 (List.range' 4722 16) (bits1 (4684 :: 4689 :: kept) 0)) (bits1 (4684 :: 4689 :: kept) 0) (empty 0)
noncomputable def checkEmpty (p j : Nat) := part (4+p/32) (p%32) (takes (j+1)) (takes (j+1)+17) (fixed p) [] (saveMask j) (saveMask (j+1)) (bits1 (4739 :: 4740 :: kept) 0) (empty (j+1))
noncomputable def checkEmptied (p i n : Nat) := part (4+p/32) (p%32) 3849 3855 (flips (n+i) ++ fixed p) (flips (n+i+1)) (saveMask 3) (bits1 kept 0) (bits1 (kept.filter fun r => r != 2383 && r != 2380) 0) (emptied p i n)

set_option maxRecDepth 100000

theorem okZeros : ((List.range 128).all fun p => (List.range 4).all fun j => checkZeros p j) = true := by decide +kernel
theorem okFill : ((List.range 128).all fun p => (List.range 3).all fun j => checkFill p j) = true := by decide +kernel
theorem okFilled : ((List.range 128).all fun p => checkFilled p 0 0) = true := by decide +kernel
theorem okEmpty0 : ((List.range 128).all fun p => checkEmpty0 p) = true := by decide +kernel
theorem okEmpty : ((List.range 128).all fun p => (List.range 3).all fun j => checkEmpty p j) = true := by decide +kernel
theorem okEmptied : ((List.range 128).all fun p => (List.range 2).all fun n => checkEmptied p 0 n) = true := by decide +kernel

theorem checkFilled_mod : checkFilled p i n = checkFilled p 0 0 := by
  unfold checkFilled
  rw [← part_plain, ← part_plain (as := filled p 0 0)]
  have a {b u q r} := tellOne_plain (i := i) (n := n) (n' := 0) (x := .state) (back := b) (u := u) (q := q) (r := r) rfl
  have e : (filled p i n).map Code.plain = (filled p 0 0).map Code.plain := by
    unfold filled; split <;> simp only [List.map_append, List.map_cons, List.map_nil, Code.plain, a]
  rw [e]

theorem checkEmptied_mod : checkEmptied p i n = checkEmptied p 0 ((n+i)%2) := by
  unfold checkEmptied
  rw [← part_plain, ← part_plain (as := emptied p 0 ((n+i)%2))]
  have a {b u q r} := tellOne_plain (i := i) (n := n) (n' := (n+i)%2) (x := .state) (back := b) (u := u) (q := q) (r := r) rfl
  have e : (emptied p i n).map Code.plain = (emptied p 0 ((n+i)%2)).map Code.plain := by
    simp only [emptied, List.map_cons, List.map_nil, Code.plain, a]
  have b : flips (n+i) = flips ((n+i)%2+0) := by simp only [flips, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  have c : flips (n+i+1) = flips ((n+i)%2+0+1) := by simp only [flips, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  rw [e, b, c]

end State
end Lachesis.GatedDelta
