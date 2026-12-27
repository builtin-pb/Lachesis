import Kernels.GatedDelta.StateEnds
import Kernels.GatedDelta.StateChunk

/-! # The walks at the two ends of a task -/

namespace Lachesis.GatedDelta.State
open Front Flow
open Inverse (hold tell cost_append)
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m p i j : Nat} {F : Nat → Nat} {q : Tree} {K : (Nat → Nat) → Tree}

theorem all_get {f : Nat → Bool} {N a : Nat} (h : (List.range N).all f = true) (ha : a < N) : f a = true := List.all_eq_true.1 h a (List.mem_range.2 ha)

theorem addressed (h : Setup k d) {slot hd x : Nat} (hs : slot < slots k) (lt : hd < 32) (hp : p < 128) (hx : x < 16)
    (e : F 0 = stateAt k slot hd p 0) : ofInt 64 ((F 0 : Int) + (32*x : Nat)) = stateAt k slot hd p (8*x) := by
  have b := Setup.state_bounds hs
  have c := h.below .pool
  have o := state_offset (k := k) (slot := slot) (h := hd) (e := p) (d := 8*x) lt hp (by omega)
  rw [e, ← Nat.cast_add, show stateAt k slot hd p 0 + 32*x = stateAt k slot hd p (8*x) by unfold stateAt; omega, ofInt_nat (by omega)]

theorem kept_of {R : List Nat} {F F' : Nat → Nat} (hk : ∀ r, (bits1 R 0).testBit r = true → F' r = F r) : ∀ r ∈ R, F' r = F r :=
  fun r hr => hk r (bits1_bit.2 (.inr hr))

set_option maxRecDepth 100000 in
theorem Walk.quarter (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hj : j < 4) {slot hd : Nat} {fresh : Bool} (lt : hd < 32)
    (hg : F (guard j) = if fresh then 1 else 0) (ha : fresh = false → F 2417 = stateAt k slot hd (seat t) 0 ∧ slot < slots k)
    (cont : ∀ F' m, (∀ r ∈ guard j :: carried, F' r = F r) → Walk (env k d t) n (2283+40*j) m (bank (tookMask j) F') (K F')) :
    Walk (env k d t) (n+22) (2261+40*j) m (bank (loadMask j) F)
      (Tree.acts (env k d t) t (zeros j ++ if fresh then [] else reads k slot hd (seat t) j) F K) := by
  have ht := h.ofText t
  obtain ⟨hp, ew, el, -⟩ := seat_warp hw
  have o := all_get (all_get okZeros hp) hj
  unfold checkZeros at o
  rw [← ew, ← el] at o
  rw [Tree.acts_append]
  refine Go.mono (n := n + 5 + cost (zeros j)) (Walk.part h o (fun _ h => nomatch h) fun F1 _ k1 => ?_) (by rw [show cost (zeros j) = 17 from rfl])
  have k1 := kept_of k1
  have g1 := (k1 _ (.head _)).trans hg
  have look : (bank (tookMask j) F1).lookup (guard j) = some (F1 (guard j)) := bank_reg (by interval_cases j <;> decide +kernel)
  cases fresh with
  | true =>
    have c := cont F1 (m + meets (zeros j)) k1
    refine Go.mono (n := n + 1) ?_ (by omega)
    interval_cases j <;> exact Go.taken ht rfl rfl look (by rw [g1]; decide) c
  | false =>
    obtain ⟨ha, hs⟩ := ha rfl
    have go : ∀ y ≤ 4, ∀ F2, (∀ r ∈ guard j :: carried, F2 r = F r) →
        Walk (env k d t) (n + y) (2283+40*j-y) (m + meets (zeros j)) (bank (tookMask j) F2)
          (Tree.acts (env k d t) t ((List.range' (4-y) y).map fun i => .op (2279+40*j+i) (.gld 8 (pairs k slot hd (seat t) j i) (List.range' (2419+50*j+4*i) 4))) F2 K) := by
      intro y
      induction y with
      | zero => intro _ F2 h2; exact cont F2 _ h2
      | succ y ih =>
        intro hy F2 h2
        have hy4 : y < 4 := hy
        have a2 : F2 2417 = stateAt k slot hd (seat t) 0 := (h2 _ (.tail _ (show 2417 ∈ carried by decide +kernel))).trans ha
        have el := h.state_elems t (slot := slot) (h := hd) (e := seat t) (i := 4*j+(3-y)) hs lt hp (by omega)
        have ad := addressed (F := fun _ => F2 2417) (x := 4*j+(3-y)) h hs lt hp (by omega) a2
        rw [List.range'_succ, show 4-(y+1) = 3-y by omega, show 3-y+1 = 4-y by omega, List.map_cons]
        have ih := ih (by omega)
        have := Walk.gld (w := 8) (F := F2) (m := m + meets (zeros j)) (n := n + y) (M := tookMask j) (pc := 2283+40*j-(y+1)) (a := stateAt k slot hd (seat t) (8*(4*j+(3-y)))) (ls := pairs k slot hd (seat t) j (3-y))
          (ds := List.range' (2419+50*j+4*(3-y)) 4) (addr := .disp 2417 64 (32*(4*j+(3-y)) : Nat))
          (K := fun F2 => Tree.acts (env k d t) t ((List.range' (4-y) y).map fun i => .op (2279+40*j+i) (.gld 8 (pairs k slot hd (seat t) j i) (List.range' (2419+50*j+4*i) 4))) F2 K)
          h (by interval_cases j <;> interval_cases y <;> rfl) (by interval_cases j <;> interval_cases y <;> rfl)
          (fun r hr => by obtain rfl := List.mem_singleton.1 hr; interval_cases j <;> decide +kernel) ad (by rw [List.length_range']; exact el)
          (by interval_cases j <;> interval_cases y <;> decide +kernel)
          fun F3 h3 => by
            rw [show 2283+40*j-(y+1)+1 = 2283+40*j-y by omega]
            refine ih F3 fun r hr => (h3 r fun hm => ?_).trans (h2 r hr)
            have : ((guard j :: carried).all fun r => !(List.range' (2419+50*j+4*(3-y)) 4).contains r) = true := by interval_cases j <;> interval_cases y <;> decide +kernel
            have := List.all_eq_true.1 this r hr
            simp [hm] at this
        rw [show 2283+40*j-(y+1) = 2279+40*j+(3-y) by omega] at this ⊢
        exact this
    have all := go 4 le_rfl F1 k1
    refine Go.mono (n := n + 4 + 1) ?_ (by omega)
    interval_cases j <;> exact Go.past ht rfl rfl look g1 all

theorem start_same {F F' : Nat → Nat} (hF : Holds F (start p)) (hs : ∀ r ∈ carried, F' r = F r) : Holds F' (start p) := fun x hx =>
  (hs _ (by
    have : x.1 ∈ keys (start p) := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [show keys (start p) = keys (start 0) from rfl] at this
    have all : ((keys (start 0)).all fun r => carried.contains r) = true := by decide +kernel
    simpa using List.all_eq_true.1 all _ this)).trans (hF x hx)

set_option maxRecDepth 100000 in
theorem Walk.quarterFull (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hj : j < 3) {slot hd : Nat} {fresh : Bool} (lt : hd < 32)
    (hs : AluOp.apply (.setp .lt 32 true) [slot,0] = if fresh then 1 else 0) (h1 : F 2401 = slot) (hF : Holds F (start (seat t)))
    (hg : F (guard j) = if fresh then 1 else 0) (ha : fresh = false → F 2417 = stateAt k slot hd (seat t) 0 ∧ slot < slots k)
    (cont : ∀ F' m, (∀ r ∈ carried, F' r = F r) → F' (guard (j+1)) = (if fresh then 1 else 0) → Walk (env k d t) n (2261+40*(j+1)) m (bank (loadMask (j+1)) F') (K F')) :
    Walk (env k d t) (n+40) (2261+40*j) m (bank (loadMask j) F)
      (Tree.acts (env k d t) t (zeros j ++ if fresh then [] else reads k slot hd (seat t) j) F fun F =>
        Tree.acts (env k d t) t (fill j) (over F [(guard (j+1), if fresh then 1 else 0)]) K) := by
  have ht := h.ofText t
  obtain ⟨hp, ew, el, -⟩ := seat_warp hw
  have o := all_get (all_get okFill hp) hj
  unfold checkFill at o
  rw [← ew, ← el] at o
  refine Go.mono (n := n + 18 + 22) (Walk.quarter h hw (by omega) lt hg ha fun F1 m k1 => ?_) (by omega)
  have c1 : ∀ r ∈ carried, F1 r = F r := fun r hr => k1 r (.tail _ hr)
  have look : Flow.vals 0 (bank (tookMask j) F1) [.reg 2401,.imm 0] = some [slot,0] := by
    have : (bank (tookMask j) F1).lookup 2401 = some (F1 2401) := bank_reg (by interval_cases j <;> decide +kernel)
    simp only [Flow.vals, opd, this, (c1 2401 (by decide +kernel)).trans h1]
  have next : Walk (env k d t) (n + cost (fill j)) (2284+40*j) m ((guard (j+1), if fresh then 1 else 0) :: bank (tookMask j) F1)
      (Tree.acts (env k d t) t (fill j) (over F1 [(guard (j+1), if fresh then 1 else 0)]) K) := by
    have same : ∀ r ∈ carried, over F1 [(guard (j+1), if fresh then 1 else 0)] r = F1 r := fun r hr => over_off fun hm => by
      obtain rfl : r = guard (j+1) := List.mem_singleton.1 hm
      revert hr; interval_cases j <;> decide +kernel
    refine bank_cons (Walk.part h o (start_same (start_same hF c1) same) fun F2 _ k2 => ?_)
    have k2 := kept_of k2
    have := cont F2 (m + meets (fill j)) (fun r hr => (k2 r (.tail _ hr)).trans ((same r hr).trans (c1 r hr))) ((k2 _ (.head _)).trans (by simp [over]))
    rwa [show 2261+40*(j+1) = 2301+40*j by omega] at this
  generalize bank (tookMask j) F1 = B at *
  rw [show cost (fill j) = 17 from rfl] at next
  refine Go.mono (n := n + 17 + 1) ?_ (by omega)
  interval_cases j <;> exact Go.alu ht rfl rfl look rfl rfl hs next

/-- The row from its slot, or zeros. -/
def _root_.Lachesis.GatedDelta.Tree.loadRow (d : KDecoded) (t : Thread k) (slot hd : Nat) (fresh : Bool) (i n : Nat) (F : Nat → Nat) (K : (Nat → Nat) → Tree) : Tree :=
  let e := env k d t
  let p := seat t
  let get (j : Nat) := zeros j ++ if fresh then [] else reads k slot hd p j
  let go (j : Nat) (F : Nat → Nat) (K : (Nat → Nat) → Tree) := Tree.acts e t (get j) F fun F => Tree.acts e t (fill j) (over F [(guard (j+1), if fresh then 1 else 0)]) K
  go 0 F fun F => go 1 F fun F => go 2 F fun F => Tree.acts e t (get 3) F fun F => Tree.acts e t (filled p i n) F K

set_option maxRecDepth 100000 in
theorem Walk.loadRow (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) {slot hd i a : Nat} {fresh : Bool} (lt : hd < 32)
    (hs : AluOp.apply (.setp .lt 32 true) [slot,0] = if fresh then 1 else 0) (h1 : F 2401 = slot) (hF : Holds F (start (seat t))) (h5 : F 2325 = seat t)
    (hg : F 2412 = if fresh then 1 else 0) (ha : fresh = false → F 2417 = stateAt k slot hd (seat t) 0 ∧ slot < slots k)
    (cont : ∀ F' m, (∀ r ∈ carried, F' r = F r) → F' 2585 = 1344 → Walk (env k d t) n 2427 m (bank (bits1 (2585 :: carried) 0) F') (K F')) :
    Walk (env k d t) (n+170) 2261 m (bank (loadMask 0) F) (Tree.loadRow d t slot hd fresh i a F K) := by
  obtain ⟨hp, ew, el, -⟩ := seat_warp hw
  have o : checkFilled (seat t) i a = true := by rw [checkFilled_mod]; exact all_get (f := fun p => checkFilled p 0 0) okFilled hp
  unfold checkFilled at o
  rw [← ew, ← el] at o
  have c1 : (2401:Nat) ∈ carried := by decide +kernel
  have c2 : (2417:Nat) ∈ carried := by decide +kernel
  have c3 : (2325:Nat) ∈ carried := by decide +kernel
  have small : cost (filled (seat t) i a) ≤ 24 := by
    unfold filled; split <;> simp [cost, Code.cost]
  unfold Tree.loadRow
  dsimp only
  refine Go.mono (n := n + cost (filled (seat t) i a) + 22 + 40 + 40 + 40) ?_ (by omega)
  refine Walk.quarterFull (j := 0) h hw (by decide) lt hs h1 hF hg ha fun F1 m1 k1 g1 => ?_
  have ha1 := fun f => by have := ha f; rw [← k1 _ c2] at this; exact this
  have hF1 := start_same hF k1
  refine Walk.quarterFull (j := 1) h hw (by decide) lt hs ((k1 _ c1).trans h1) hF1 g1 ha1 fun F2 m2 k2 g2 => ?_
  have ha2 := fun f => by have := ha1 f; rw [← k2 _ c2] at this; exact this
  have hF2 := start_same hF1 k2
  refine Walk.quarterFull (j := 2) h hw (by decide) lt hs ((k2 _ c1).trans ((k1 _ c1).trans h1)) hF2 g2 ha2 fun F3 m3 k3 g3 => ?_
  have ha3 := fun f => by have := ha2 f; rw [← k3 _ c2] at this; exact this
  have hF3 := start_same hF2 k3
  refine Walk.quarter (j := 3) h hw (by decide) lt g3 ha3 fun F4 m4 k4 => ?_
  have k4 : ∀ r ∈ carried, F4 r = F3 r := fun r hr => k4 r (.tail _ hr)
  have e5 : F4 2325 = seat t := (k4 _ c3).trans ((k3 _ c3).trans ((k2 _ c3).trans ((k1 _ c3).trans h5)))
  refine Walk.part h o (Holds.append (a := [_]).2 ⟨fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact e5, start_same hF3 k4⟩) fun F5 g5 k5 => ?_
  have k5 := kept_of k5
  exact cont F5 _ (fun r hr => (k5 r hr).trans ((k4 r hr).trans ((k3 r hr).trans ((k2 r hr).trans (k1 r hr))))) (g5 _ (.head _))

set_option maxRecDepth 100000 in
theorem Walk.quarterBack (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hj : j < 4) {slot hd : Nat} (lt : hd < 32) (hs : slot < slots k)
    (hg : F 4740 = 0) (ha : F 4739 = stateAt k slot hd (seat t) 0)
    (cont : Walk (env k d t) n (3783+22*j) m (bank (saveMask j) F) (K F)) :
    Walk (env k d t) (n+5) (3778+22*j) m (bank (saveMask j) F) (Tree.acts (env k d t) t (writes k slot hd (seat t) j) F K) := by
  have ht := h.ofText t
  obtain ⟨hp, -⟩ := seat_warp hw
  have go : ∀ y ≤ 4, Walk (env k d t) (n + y) (3783+22*j-y) m (bank (saveMask j) F)
      (Tree.acts (env k d t) t ((List.range' (4-y) y).map fun i => .op (3779+22*j+i) (.gst 8 (pairs k slot hd (seat t) j i)
        [paired j+15-4*i, paired j+14-4*i, paired j+13-4*i, paired j+12-4*i])) F K) := by
    intro y
    induction y with
    | zero => intro _; exact cont
    | succ y ih =>
      intro hy
      have hy4 : y < 4 := hy
      have el := h.state_elems t (slot := slot) (h := hd) (e := seat t) (i := 4*j+(3-y)) hs lt hp (by omega)
      have ad := addressed (F := fun _ => F 4739) (x := 4*j+(3-y)) h hs lt hp (by omega) ha
      rw [List.range'_succ, show 4-(y+1) = 3-y by omega, show 3-y+1 = 4-y by omega, List.map_cons]
      have ih := ih (by omega)
      have := Walk.gst (w := 8) (F := F) (m := m) (n := n + y) (M := saveMask j) (pc := 3783+22*j-(y+1)) (a := stateAt k slot hd (seat t) (8*(4*j+(3-y)))) (ls := pairs k slot hd (seat t) j (3-y))
        (srcs := [paired j+15-4*(3-y), paired j+14-4*(3-y), paired j+13-4*(3-y), paired j+12-4*(3-y)]) (addr := .disp 4739 64 (32*(4*j+(3-y)) : Nat))
        (K := fun F => Tree.acts (env k d t) t ((List.range' (4-y) y).map fun i => .op (3779+22*j+i) (.gst 8 (pairs k slot hd (seat t) j i)
          [paired j+15-4*i, paired j+14-4*i, paired j+13-4*i, paired j+12-4*i])) F K)
        h (by interval_cases j <;> interval_cases y <;> rfl) (by interval_cases j <;> interval_cases y <;> rfl)
        (fun r hr => by obtain rfl := List.mem_singleton.1 hr; interval_cases j <;> decide +kernel)
        (List.all_eq_true.1 (by interval_cases j <;> interval_cases y <;> decide +kernel)) ad el
        (by rw [show 3783+22*j-(y+1)+1 = 3783+22*j-y by omega]; exact ih)
      rw [show 3783+22*j-(y+1) = 3779+22*j+(3-y) by omega] at this ⊢
      exact this
  have all := go 4 le_rfl
  have look : (bank (saveMask j) F).lookup 4740 = some (F 4740) := bank_reg (by interval_cases j <;> decide +kernel)
  generalize bank (saveMask j) F = B at *
  interval_cases j <;> exact Go.past ht rfl rfl look hg all

theorem fixed_same {R : List Nat} {F F' : Nat → Nat} (hF : Holds F (fixed p)) (hs : ∀ r ∈ R, F' r = F r)
    (sub : ((keys (fixed 0)).all fun r => R.contains r) = true) : Holds F' (fixed p) := fun x hx =>
  (hs _ (by
    have : x.1 ∈ keys (fixed p) := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [show keys (fixed p) = keys (fixed 0) from rfl] at this
    simpa using List.all_eq_true.1 sub _ this)).trans (hF x hx)

/-- The three lines between the first quarter's load and its store. -/
theorem Walk.address (h : Setup k d) {B : Regs} {o r a x y : Nat} (l1 : B.lookup 4684 = some o) (l2 : B.lookup 4689 = some r) (l3 : B.lookup 77 = some a)
    (hx : AluOp.apply (.shl 64) [r,2] = x) (ha : AluOp.apply (.add 64) [a,x] = y) (no : AluOp.apply (.not 1) [o] = 0)
    (cont : Walk (env k d t) n 3778 m ((4740,0)::(4739,y)::(4738,x)::B) q) : Walk (env k d t) (n+3) 3775 m B q := by
  have ht := h.ofText t
  have v1 : Flow.vals 0 B [.reg 4689,.imm 2] = some [r,2] := by simp only [Flow.vals, opd, l2, Option.map_some]
  have v2 : Flow.vals 0 ((4738,x)::B) [.reg 77,.reg 4738] = some [a,x] := by
    simp only [Flow.vals, opd, List.lookup_cons, l3, show ((77:Nat) == 4738) = false from rfl, show ((4738:Nat) == 4738) = true from rfl, Option.map_some]
  have v3 : Flow.vals 0 ((4739,y)::(4738,x)::B) [.reg 4684] = some [o] := by
    simp only [Flow.vals, opd, List.lookup_cons, l1, show ((4684:Nat) == 4739) = false from rfl, show ((4684:Nat) == 4738) = false from rfl, Option.map_some]
  exact Go.alu ht rfl rfl v1 rfl rfl hx (Go.alu ht rfl rfl v2 rfl rfl ha (Go.alu ht rfl rfl v3 rfl rfl no cont))

/-- The row to its slot. -/
def _root_.Lachesis.GatedDelta.Tree.saveRow (d : KDecoded) (t : Thread k) (slot hd x : Nat) (i n : Nat) (F : Nat → Nat) (K : (Nat → Nat) → Tree) : Tree :=
  let e := env k d t
  let p := seat t
  Tree.acts e t (empty 0) F fun F => Tree.acts e t (writes k slot hd p 0) (over F [(4738,x),(4739,stateAt k slot hd p 0),(4740,0)]) fun F =>
  Tree.acts e t (empty 1) F fun F => Tree.acts e t (writes k slot hd p 1) F fun F =>
  Tree.acts e t (empty 2) F fun F => Tree.acts e t (writes k slot hd p 2) F fun F =>
  Tree.acts e t (empty 3) F fun F => Tree.acts e t (writes k slot hd p 3) F fun F => Tree.acts e t (emptied p i n) F K

set_option maxRecDepth 100000 in
theorem Walk.saveRow (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) {slot hd i a x : Nat} (lt : hd < 32) (hs : slot < slots k)
    (hF : Holds F (fixed (seat t))) (hf : Holds F (flips (a+i))) (hg : F 4684 = 1) (hx : AluOp.apply (.shl 64) [F 4689,2] = x)
    (ha : AluOp.apply (.add 64) [F 77,x] = stateAt k slot hd (seat t) 0)
    (cont : ∀ F' m, (∀ r ∈ kept.filter fun r => r != 2383 && r != 2380, F' r = F r) → Holds F' (flips (a+i+1)) → Walk (env k d t) n 3855 m (bank (bits1 kept 0) F') (K F')) :
    Walk (env k d t) (n+100) 3758 m (bank (bits1 (4684 :: 4689 :: kept) 0) F) (Tree.saveRow d t slot hd x i a F K) := by
  obtain ⟨hp, ew, el, -⟩ := seat_warp hw
  have o0 := all_get (f := fun p => checkEmpty0 p) okEmpty0 hp
  have o (j : Nat) (hj : j < 3) := all_get (all_get okEmpty hp) hj
  have oe : checkEmptied (seat t) i a = true := by rw [checkEmptied_mod]; exact all_get (all_get (f := fun p => (List.range 2).all fun n => checkEmptied p 0 n) okEmptied hp) (Nat.mod_lt _ (by decide))
  unfold checkEmpty0 at o0
  unfold checkEmpty at o
  unfold checkEmptied at oe
  rw [← ew, ← el] at o0 oe
  simp only [← ew, ← el] at o
  unfold Tree.saveRow
  dsimp only
  refine Go.mono (n := n + 6 + 5 + 17 + 5 + 17 + 5 + 17 + 5 + 3 + 17) ?_ (by omega)
  refine Walk.part h o0 hF fun F0 _ k0 => ?_
  have k0 := kept_of k0
  have look (r : Nat) (hr : r ∈ [4684,4689,77]) : (bank (bits1 (List.range' 4722 16) (bits1 (4684 :: 4689 :: kept) 0)) F0).lookup r = some (F r) := by
    have : ([4684,4689,77].all fun r => (bits1 (List.range' 4722 16) (bits1 (4684 :: 4689 :: kept) 0)).testBit r && (4684 :: 4689 :: kept).contains r) = true := by decide +kernel
    have := List.all_eq_true.1 this r hr
    rw [Bool.and_eq_true] at this
    rw [bank_reg this.1, k0 r (by simpa using this.2)]
  have l1 := look 4684 (by decide)
  have l2 := look 4689 (by decide)
  have l3 := look 77 (by decide)
  have same : ∀ r ∈ kept, over F0 [(4738,x),(4739,stateAt k slot hd (seat t) 0),(4740,0)] r = F r := fun r hr => (over_off fun hm => by
    have : (kept.all fun r => !([4738,4739,4740] : List Nat).contains r) = true := by decide +kernel
    have := List.all_eq_true.1 this r hr
    simp only [List.map_cons, List.map_nil] at hm
    rw [List.contains_iff_mem.2 hm] at this; cases this).trans (k0 r (.tail _ (.tail _ hr)))
  have go : Walk (env k d t) (n + 6 + 5 + 17 + 5 + 17 + 5 + 17 + 5) 3778 (m + meets (empty 0))
      ([(4740,0),(4739,stateAt k slot hd (seat t) 0),(4738,x)] ++ bank (bits1 (List.range' 4722 16) (bits1 (4684 :: 4689 :: kept) 0)) F0)
      (Tree.acts (env k d t) t (writes k slot hd (seat t) 0) (over F0 [(4738,x),(4739,stateAt k slot hd (seat t) 0),(4740,0)]) fun F =>
        Tree.acts (env k d t) t (empty 1) F fun F => Tree.acts (env k d t) t (writes k slot hd (seat t) 1) F fun F =>
        Tree.acts (env k d t) t (empty 2) F fun F => Tree.acts (env k d t) t (writes k slot hd (seat t) 2) F fun F =>
        Tree.acts (env k d t) t (empty 3) F fun F => Tree.acts (env k d t) t (writes k slot hd (seat t) 3) F fun F => Tree.acts (env k d t) t (emptied (seat t) i a) F K) := by
    refine Walk.over (l := [(4738,x),(4739,stateAt k slot hd (seat t) 0),(4740,0)]) rfl (Walk.sub (M' := saveMask 0) (show bits1 [4738,4739,4740] _ &&& _ = _ by decide +kernel) ?_)
    have a0 : over F0 [(4738,x),(4739,stateAt k slot hd (seat t) 0),(4740,0)] 4740 = 0 := rfl
    have b0 : over F0 [(4738,x),(4739,stateAt k slot hd (seat t) 0),(4740,0)] 4739 = stateAt k slot hd (seat t) 0 := rfl
    generalize over F0 [(4738,x),(4739,stateAt k slot hd (seat t) 0),(4740,0)] = G0 at *
    have f0 : Holds G0 (fixed (seat t)) := fixed_same hF same (by decide +kernel)
    refine Walk.quarterBack (j := 0) h hw (by decide) lt hs a0 b0 ?_
    refine Walk.part h (o 0 (by decide)) f0 fun G1 _ k1 => ?_
    have k1 := kept_of k1
    have f1 := fixed_same f0 k1 (by decide +kernel)
    have a1 := (k1 4740 (.tail _ (.head _))).trans a0
    have b1 := (k1 4739 (.head _)).trans b0
    refine Walk.quarterBack (j := 1) h hw (by decide) lt hs a1 b1 ?_
    refine Walk.part h (o 1 (by decide)) f1 fun G2 _ k2 => ?_
    have k2 := kept_of k2
    have f2 := fixed_same f1 k2 (by decide +kernel)
    have a2 := (k2 4740 (.tail _ (.head _))).trans a1
    have b2 := (k2 4739 (.head _)).trans b1
    refine Walk.quarterBack (j := 2) h hw (by decide) lt hs a2 b2 ?_
    refine Walk.part h (o 2 (by decide)) f2 fun G3 _ k3 => ?_
    have k3 := kept_of k3
    have f3 := fixed_same f2 k3 (by decide +kernel)
    have a3 := (k3 4740 (.tail _ (.head _))).trans a2
    have b3 := (k3 4739 (.head _)).trans b2
    refine Walk.quarterBack (j := 3) h hw (by decide) lt hs a3 b3 ?_
    have all : ∀ r ∈ kept, G3 r = F r := fun r hr => (k3 r (.tail _ (.tail _ hr))).trans ((k2 r (.tail _ (.tail _ hr))).trans ((k1 r (.tail _ (.tail _ hr))).trans (same r hr)))
    have ff : Holds G3 (flips (a+i)) := fun y hy => by
      rw [all y.1, hf y hy]
      simp only [flips, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (show 2383 ∈ kept by decide +kernel)
      · exact (show 2380 ∈ kept by decide +kernel)
    refine Walk.part h oe (Holds.append.2 ⟨ff, f3⟩) fun G4 g4 k4 => ?_
    have k4 := kept_of k4
    exact cont G4 _ (fun r hr => (k4 r hr).trans (all r (List.mem_filter.1 hr).1)) g4
  generalize bank (bits1 (List.range' 4722 16) (bits1 (4684 :: 4689 :: kept) 0)) F0 = B at *
  have no : AluOp.apply (.not 1) [F 4684] = 0 := by rw [hg]; rfl
  generalize Tree.acts (env k d t) t (writes k slot hd (seat t) 0) _ _ = T at *
  exact Walk.address h l1 l2 l3 hx ha no go
end Lachesis.GatedDelta.State
#print axioms Lachesis.GatedDelta.State.Walk.loadRow
#print axioms Lachesis.GatedDelta.State.Walk.saveRow
