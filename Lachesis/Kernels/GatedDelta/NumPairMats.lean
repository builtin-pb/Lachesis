import Kernels.GatedDelta.NumPairAcc

/-! # The matrices that a pair makes, by the registers that hold them, and how long each entry is kept -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat} {e : H.E}
namespace Inverse

/-! ## The accesses -/

/-- The four words of the quarter `y` of a thread's row, in the registers `r`. -/
def quad (pc u y : Nat) (r : Nat → Nat) : Acc := ⟨pc,none,fun _ => u,row,fun p => col p + 8*(y%2) + 32*(y/2),[r (4*y),r (4*y+1),r (4*y+2),r (4*y+3)]⟩
def madeAcc (u y : Nat) : Acc := quad ([1095,1100,1145,1150].getD y 0 + 136*u) u y (productReg u)
def solvedAcc (u y : Nat) : Acc := quad (1624+142*u+2*y) u y (solvedReg u)
def scaledAcc (u y : Nat) : Acc := quad (1744+142*u+2*y) u y (scaledReg u)
def weightAcc (u y : Nat) : Acc := quad ([1941,1942,1984,1985].getD y 0 + 96*u) u y (weightReg u)
/-- The accesses of the rounds, and those of them that store. -/
def rounds : List (Bool × Acc) := blocks ++ joinReads
def puts : List Nat := [1413,1446,1475,1517,1604,1610]

set_option maxRecDepth 100000

theorem quads_mem (p i n : Nat) : ∀ u < 2, ∀ y < 4, Code.op (madeAcc u y).pc ((madeAcc u y).op false (inv n) p) ∈ pair p i n ∧ Code.op (solvedAcc u y).pc ((solvedAcc u y).op true (inv n) p) ∈ pair p i n ∧
    Code.op (scaledAcc u y).pc ((scaledAcc u y).op false (inv n) p) ∈ pair p i n ∧ Code.op (weightAcc u y).pc ((weightAcc u y).op false wei p) ∈ pair p i n := by
  have a2 {x : Code} (h : x ∈ scaled p i n) : x ∈ pair p i n := by unfold pair part2; simp only [List.mem_append]; tauto
  have a3 {x : Code} (h : x ∈ kept p i n) : x ∈ pair p i n := by unfold pair; simp only [List.mem_append]; tauto
  have a4 {x : Code} (h : x ∈ weighed p i n) : x ∈ pair p i n := by unfold pair; simp only [List.mem_append]; tauto
  intro u hu y hy
  interval_cases u <;> interval_cases y <;> exact ⟨a2 (Code.at_mem rfl),a3 (Code.at_mem rfl),a3 (Code.at_mem rfl),a4 (Code.at_mem rfl)⟩

theorem rounds_mem (p i n : Nat) : ∀ x ∈ rounds, Code.op x.2.pc (x.2.op (!puts.contains x.2.pc) (inv n) p) ∈ pair p i n := by
  have a2 {x : Code} (h : x ∈ diagonal p n) : x ∈ pair p i n := by unfold pair part2; simp only [List.mem_append]; tauto
  have a3 {x : Code} (h : x ∈ joined p n) : x ∈ pair p i n := by unfold pair part2; simp only [List.mem_append]; tauto
  unfold rounds blocks joinReads
  simp only [List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨a2 (Code.at_mem rfl),a2 (Code.at_mem rfl),?_⟩
  repeat' first | refine ⟨a3 (Code.at_mem rfl),?_⟩ | exact a3 (Code.at_mem rfl)

/-! ## The entries -/

/-- The thread that holds an entry, and the column among its 32. -/
def seat (i j : Nat) : Nat := 32*(i/16) + i%16 + 16*(j/16%2)
def among (j : Nat) : Nat := j%16 + 16*(j/32)
/-- The matrix that the registers `r` hold, each thread its row. -/
def rowed_ (F : Nat → Nat → Nat) (r : Nat → Nat → Nat) (u : Nat) : Mat := fun i j => bits (F (seat i j) (r u (among j/2))) (16*(j%2)) 16

theorem rowed_at {r : Nat → Nat → Nat} {u p c : Nat} (hp : p < 128) (hc : c < 32) : rowed_ F r u (row p) (column p c) = bits (F p (r u (c/2))) (16*(c%2)) 16 := by
  have e1 : seat (row p) (column p c) = p := by unfold seat row column col; omega
  have e2 : among (column p c) = c := by unfold among column col; omega
  have e3 : column p c % 2 = c % 2 := by unfold column col; omega
  unfold rowed_; rw [e1,e2,e3]

/-- Where the inverse's entry on or below the diagonal blocks is. -/
def placeOf (u i j : Nat) : Nat × Nat :=
  if i/8 = j/8 then (64*u+i,1301+j%8/2) else if i/16 = j/16 then (32*(i/16)+4*(i%8)+j%8/2,1343+36*u)
  else if i/32 = j/32 then (64*u+32*(i/32)+4*(i%8)+j%8/2,1440+2*(j%16/8)+i%16/8) else (64*u+32*((i-32)/16)+4*(i%8)+j%8/2,(if j < 16 then 1607 else 1614)+2*(j%16/8)+i%16/8)
/-- What the inverses' stage holds in the end of the rounds. -/
def undone (F : Nat → Nat → Nat) (u : Nat) : Mat := fun i j => if i/8 < j/8 then rowed_ F productReg u i j else bits (F (placeOf u i j).1 (placeOf u i j).2) (16*(j%2)) 16

/-- The next time of an entry that the products' stores made. -/
def until_ (u i j : Nat) : Nat := if i/8 < j/8 then aLine u j else uLine u i j

/-! ## What is decided -/

def saves (z : Zone) (a : Acc) (hi : Nat → Nat) : Bool := (List.range 128).all fun p => Nat.ble (hi p) 10000 && (List.range a.regs.length).all fun x => (List.range 2).all fun h =>
  (times z (a.u p) (a.at_ p x h).1 (a.at_ p x h).2).all fun L => Nat.beq L a.pc || Nat.blt L a.pc || Nat.ble (hi p) L
def spotOk (z : Zone) (lo hi u : Nat) : Bool := spots .inverse z none ((0,32),0,z.size) lo hi u lo hi && quiet z ((0,32),0,z.size) lo hi
def window (pc : Nat) : Nat × Nat := ((posts.filter (Nat.blt · pc)).foldl max 0,(posts.filter (Nat.blt pc ·)).foldl min 10000)

theorem made_ok : ((List.range 2).all fun u => (List.range 4).all fun y => (madeAcc u y).fine && posts.contains (madeAcc u y).pc && spots .inverse .inverse none ((0,32),0,Zone.inverse.size) (madeAcc u y).pc (madeAcc u y).pc u (madeAcc u y).pc (madeAcc u y).pc &&
    saves .inverse (madeAcc u y) fun p => until_ u (row p) ((madeAcc u y).j p)) = true := by decide +kernel
theorem scaled_ok : ((List.range 2).all fun u => (List.range 4).all fun y => (scaledAcc u y).fine && posts.contains (scaledAcc u y).pc && spots .inverse .inverse none ((0,32),0,Zone.inverse.size) (scaledAcc u y).pc (scaledAcc u y).pc u (scaledAcc u y).pc (scaledAcc u y).pc &&
    saves .inverse (scaledAcc u y) fun _ => 10000) = true := by decide +kernel
theorem weight_ok : ((List.range 2).all fun u => (List.range 4).all fun y => (weightAcc u y).fine && posts.contains (weightAcc u y).pc && spots .inverse .weights none ((0,32),0,Zone.weights.size) (weightAcc u y).pc (weightAcc u y).pc u (weightAcc u y).pc (weightAcc u y).pc &&
    saves .weights (weightAcc u y) fun _ => 10000) = true := by decide +kernel

/-- Which access of the rounds stores an entry, and which of its registers has it. -/
def which (u i j : Nat) : Nat := if i/8 = j/8 then 1 else if i/16 = j/16 then 5+4*u else if i/32 = j/32 then 13 else if j < 16 then 24 else 25
def slot (i j : Nat) : Nat := if i/8 = j/8 then j%8/2 else if i/16 = j/16 then 0 else 2*(j%16/8)+i%16/8
def foundOk (u i j : Nat) : Bool := Nat.blt (i/8) (j/8) || match rounds[which u i j]? with
  | none => false
  | some (_,a) => puts.contains a.pc && Nat.beq a.pc (uLine u i j) && decide (a.at_ (placeOf u i j).1 (slot i j) (j%2) = (i,j)) && Nat.beq (a.u (placeOf u i j).1) u && Nat.beq (a.regs.getD (slot i j) 0) (placeOf u i j).2 && Nat.blt (placeOf u i j).1 128 && Nat.blt (slot i j) a.regs.length
theorem found_ok : ((List.range 2).all fun u => (List.range 64).all fun i => (List.range 64).all fun j => foundOk u i j) = true := by decide +kernel

/-- The accesses of the rounds that store: what they need, and that the entry's place is the register's. -/
def putOk (a : Acc) : Bool := a.fine && posts.contains a.pc && ((List.range 2).all fun u => !((List.range 128).any fun p => Nat.beq (a.u p) u) || spots .inverse .inverse none ((0,32),0,Zone.inverse.size) a.pc a.pc u a.pc a.pc) &&
  saves .inverse a (fun p => 1744+142*a.u p) && (List.range 128).all fun p => (List.range a.regs.length).all fun x => (List.range 2).all fun h =>
    let y := a.at_ p x h; Nat.ble (y.2/8) (y.1/8) && Nat.beq (y.2%2) h && decide (placeOf (a.u p) y.1 y.2 = (p,a.regs.getD x 0))
theorem put_ok : (rounds.all fun x => !puts.contains x.2.pc || !x.1 && putOk x.2) = true := by decide +kernel

/-- The accesses that load: what each finds has been stored, and is not yet stored again. -/
def getOk (made : Bool) (a : Acc) : Bool := let w := window a.pc
  a.fine && decide a.regs.Nodup && posts.contains w.1 && posts.contains w.2 && Nat.blt w.1 a.pc && Nat.blt a.pc w.2 && Nat.ble w.2 10000 &&
  ((List.range 2).all fun u => !((List.range 128).any fun p => Nat.beq (a.u p) u) || spotOk .inverse (w.1+1) (w.2-1) u) && (List.range 128).all fun p => (List.range a.regs.length).all fun x => (List.range 2).all fun h =>
    let y := a.at_ p x h; if made then Nat.ble (mLine (a.u p) y.2) w.1 && Nat.blt w.1 (until_ (a.u p) y.1 y.2) else Nat.ble (uLine (a.u p) y.1 y.2) w.1 && Nat.blt w.1 (1744+142*a.u p)
theorem get_ok : (rounds.all fun x => puts.contains x.2.pc || getOk x.1 x.2) = true := by decide +kernel
theorem solved_ok : ((List.range 2).all fun u => (List.range 4).all fun y => getOk false (solvedAcc u y)) = true := by decide +kernel

/-! ## What is kept -/

theorem each2 {f : Nat → Nat → Bool} {a b : Nat} (h : ((List.range a).all fun u => (List.range b).all fun y => f u y) = true) {u y : Nat} (hu : u < a) (hy : y < b) : f u y = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_range.mpr hu)) y (List.mem_range.mpr hy)

theorem saves_at {z : Zone} {a : Acc} {hi : Nat → Nat} (h : saves z a hi = true) : (∀ p < 128, hi p ≤ 10000) ∧ ∀ p < 128, ∀ x < a.regs.length, ∀ h < 2, ∀ L ∈ times z (a.u p) (a.at_ p x h).1 (a.at_ p x h).2, L = a.pc ∨ L < a.pc ∨ hi p ≤ L := by
  simp only [saves,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at h
  exact ⟨fun p hp => (h p hp).1,fun p hp x hx t ht L hL => by have := (h p hp).2 x hx t ht L hL; tauto⟩

/-- An entry's place in the accesses by quarters. -/
theorem quad_at {pc u i j : Nat} {r : Nat → Nat} (hi : i < 64) (hj : j < 64) : seat i j < 128 ∧ row (seat i j) = i ∧ quarter j < 4 ∧ (quad pc u (quarter j) r).at_ (seat i j) (j%8/2) (j%2) = (i,j) ∧ (quad pc u (quarter j) r).regs.getD (j%8/2) 0 = r (among j/2) := by
  have a1 : row (seat i j) = i := by unfold row seat; omega
  have a2 : (quad pc u (quarter j) r).at_ (seat i j) (j%8/2) (j%2) = (row (seat i j),col (seat i j) + 8*(quarter j%2) + 32*(quarter j/2) + 2*(j%8/2) + j%2) := rfl
  refine ⟨by unfold seat; omega,a1,by unfold quarter; omega,?_,?_⟩
  · rw [a2,a1]; congr 1; unfold col seat quarter; omega
  · have : among j/2 = 4*quarter j + j%8/2 := by unfold among quarter; omega
    rw [this]
    have : j%8/2 = 0 ∨ j%8/2 = 1 ∨ j%8/2 = 2 ∨ j%8/2 = 3 := by omega
    unfold quad
    rcases this with h | h | h | h <;> rw [h] <;> rfl

/-- What is stored by quarters is kept. -/
theorem Crew.quads (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {z : Zone} (hz : z = .inverse ∨ z = .weights) {base : Nat → Nat} (hb : ∀ u < 2, base u = z.start (n+u)) {pc : Nat → Nat → Nat} {r : Nat → Nat → Nat} {hi : Nat → Nat → Nat → Nat}
    (mem : ∀ p, ∀ u < 2, ∀ y < 4, Code.op (quad (pc u y) u y (r u)).pc ((quad (pc u y) u y (r u)).op false base p) ∈ pair p i n)
    (ok : ((List.range 2).all fun u => (List.range 4).all fun y => (quad (pc u y) u y (r u)).fine && posts.contains (quad (pc u y) u y (r u)).pc && spots .inverse z none ((0,32),0,z.size) (quad (pc u y) u y (r u)).pc (quad (pc u y) u y (r u)).pc u (quad (pc u y) u y (r u)).pc (quad (pc u y) u y (r u)).pc &&
      saves z (quad (pc u y) u y (r u)) (hi u y)) = true) :
    ∀ u < 2, ∀ i < 64, ∀ j < 64, ∀ {T}, 10000*(n+u)+pc u (quarter j) < T → T ≤ 10000*(n+u)+hi u (quarter j) (seat i j) → σ.Kept (elem z c (n+u) i j) T (rowed_ F r u i j) := by
  intro u hu i hi j hj T t0 t1
  obtain ⟨q1,q2,q3,q4,q5⟩ := quad_at (pc := pc u (quarter j)) (u := u) (r := r u) hi hj
  have ok := each2 ok hu q3
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨o1,o2⟩,o3⟩,o4⟩ := ok
  have s := saves_at o4
  have := C.save hσ hz o1 hb (fun p _ => mem p u hu _ q3) o2 (fun u' _ ⟨_,_,h⟩ => by have h : u = u' := h; subst h; exact o3) s.1 s.2 (seat i j) q1 (j%8/2) (by change _ < 4; omega) (j%2) (by omega) t0 t1
  rw [q4,q5] at this
  exact this

theorem start_inv (n : Nat) : ∀ u < 2, inv n u = Zone.inverse.start (n+u) := fun _ _ => rfl
theorem start_wei (even : n%2 = 0) : ∀ u < 2, wei u = Zone.weights.start (n+u) := by
  intro u hu; simp only [Zone.start,Zone.base,Zone.size,Zone.depth,Zone.place,wei]; omega

/-- The products, to the first store of the rounds. -/
theorem Crew.products (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) : ∀ u < 2, ∀ i < 64, ∀ j < 64, ∀ {T}, 10000*(n+u)+mLine u j < T → T ≤ 10000*(n+u)+until_ u i j → σ.Kept (elem .inverse c (n+u) i j) T (rowed_ F productReg u i j) := by
  intro u hu i' hi j hj T t0 t1
  refine C.quads hσ (.inl rfl) (start_inv n) (fun p u hu y hy => (quads_mem p i n u hu y hy).1) made_ok u hu i' hi j hj t0 (t1.trans (Nat.add_le_add_left (Nat.le_of_eq ?_) _))
  have q := quad_at (pc := 0) (u := u) (r := id) hi hj
  rw [q.2.1]
  change until_ u i' j = until_ u i' (col (seat i' j) + 8*(quarter j%2) + 32*(quarter j/2))
  have e : col (seat i' j) + 8*(quarter j%2) + 32*(quarter j/2) = j/8*8 := by unfold col seat quarter; omega
  rw [e]
  unfold until_ aLine uLine mLine
  rw [show quarter (j/8*8) = quarter j by unfold quarter; omega,show j/8*8/8 = j/8 by omega,show j/8*8/16 = j/16 by omega,show j/8*8/32 = j/32 by omega]
  simp only [show (j/8*8 < 16) = (j < 16) from propext (by omega)]

theorem Crew.results (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) : ∀ u < 2, ∀ i < 64, ∀ j < 64, ∀ {T}, 10000*(n+u)+aLine u j < T → T ≤ 10000*(n+u)+10000 → σ.Kept (elem .inverse c (n+u) i j) T (rowed_ F scaledReg u i j) := fun u hu i' hi j hj _ t0 t1 =>
  C.quads hσ (.inl rfl) (start_inv n) (fun p u hu y hy => (quads_mem p i n u hu y hy).2.2.1) scaled_ok u hu i' hi j hj t0 t1
theorem Crew.weights (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) : ∀ u < 2, ∀ i < 64, ∀ j < 64, ∀ {T}, 10000*(n+u)+wLine u j < T → T ≤ 10000*(n+u)+10000 → σ.Kept (elem .weights c (n+u) i j) T (rowed_ F weightReg u i j) := fun u hu i' hi j hj _ t0 t1 =>
  C.quads hσ (.inr rfl) (start_wei C.1) (fun p u hu y hy => (quads_mem p i n u hu y hy).2.2.2) weight_ok u hu i' hi j hj t0 t1

theorem once {a : Acc} {f : Nat → Bool} (h : ((List.range 2).all fun u => !((List.range 128).any fun p => Nat.beq (a.u p) u) || f u) = true) : ∀ u < 2, (∃ p < 128, a.u p = u) → f u = true := by
  intro u hu ⟨p,hp,e⟩
  have := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  rw [Bool.or_eq_true,Bool.not_eq_true'] at this
  refine this.resolve_left fun g => ?_
  rw [List.any_eq_true.mpr ⟨p,List.mem_range.mpr hp,by rw [e]; exact Nat.beq_refl _⟩] at g
  cases g

/-- What the rounds store, to the results. -/
theorem Crew.undone (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) : ∀ u < 2, ∀ i < 64, ∀ j < 64, ∀ {T}, 10000*(n+u)+uLine u i j < T → T ≤ 10000*(n+u)+(1744+142*u) → σ.Kept (elem .inverse c (n+u) i j) T (Inverse.undone F u i j) := by
  intro u hu i' hi j hj T t0 t1
  unfold Inverse.undone
  split
  · next g =>
    unfold uLine at t0
    rw [ite_eq_left g] at t0
    exact C.products hσ u hu i' hi j hj t0 (t1.trans (by unfold until_ aLine; rw [ite_eq_left g]; omega))
  · next g =>
    have f := List.all_eq_true.mp (each2 found_ok hu hi) j (List.mem_range.mpr hj)
    unfold foundOk at f
    rw [Bool.or_eq_true,Nat.blt_eq] at f
    have f := f.resolve_left g
    generalize e : rounds[which u i' j]? = o at f
    cases o with
    | none => cases f
    | some y =>
      obtain ⟨b,a⟩ := y
      have m := List.mem_of_getElem? e
      simp only [Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,decide_eq_true_eq] at f
      obtain ⟨⟨⟨⟨⟨⟨f1,f2⟩,f3⟩,f4⟩,f5⟩,f6⟩,f7⟩ := f
      have p := List.all_eq_true.mp put_ok _ m
      simp only [f1,Bool.not_true,Bool.false_or,Bool.and_eq_true,putOk] at p
      obtain ⟨-,⟨⟨⟨p1,p2⟩,p3⟩,p4⟩,-⟩ := p
      have s := saves_at p4
      have r := rounds_mem (i := i) (n := n)
      have := C.save hσ (.inl rfl) p1 (start_inv n) (fun p _ => by have := r p _ m; simpa only [f1,Bool.not_true] using this) (by simpa using p2) (once p3) s.1 s.2 _ f6 _ f7 (j%2) (by omega) (T := T) (by rw [f4,f2]; exact t0) (by rw [f4]; exact t1)
      rw [f3,f4,f5] at this
      exact this

/-- What an access of the rounds loads. -/
theorem Crew.get (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {made : Bool} {a : Acc} (ok : getOk made a = true) (mem : ∀ p < 128, Code.op a.pc (a.op true (inv n) p) ∈ pair p i n) :
    a.Held (if made then rowed_ F productReg else Inverse.undone F) F := by
  unfold getOk at ok
  dsimp only at ok
  generalize window a.pc = w at ok
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.contains_iff_mem,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨o1,o2⟩,o3⟩,o4⟩,o5⟩,o6⟩,o7⟩,o8⟩,o9⟩ := ok
  refine C.load hσ flow (.inl rfl) o1 o2 (start_inv n) mem o3 o4 o5 o6 (once o8) o7 fun p hp x hx h hh => ?_
  have o9 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp o9 p (List.mem_range.mpr hp)) x (List.mem_range.mpr hx)) h (List.mem_range.mpr hh)
  have lt := Acc.at_lt o1 hp hx hh
  have hu := (Acc.fine_at o1 hp).2.2.2.1
  cases made with
  | true =>
    simp only [ite_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at o9
    exact C.products hσ _ hu _ lt.1 _ lt.2 (by omega) (by omega)
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at o9
    exact C.undone hσ _ hu _ lt.1 _ lt.2 (by omega) (by omega)

/-- **The rounds' accesses** hold the products or what the rounds make of them. -/
theorem Crew.held (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) : ∀ x ∈ blocks ++ joinReads, x.2.Held (if x.1 then rowed_ F productReg else Inverse.undone F) F := by
  intro x hx
  have r := fun p => rounds_mem p i n x hx
  cases hp : puts.contains x.2.pc with
  | false =>
    have g := List.all_eq_true.mp get_ok x hx
    rw [hp,Bool.false_or] at g
    exact C.get hσ flow g fun p _ => by have := r p; rwa [hp] at this
  | true =>
    have g := List.all_eq_true.mp put_ok x hx
    simp only [hp,Bool.not_true,Bool.false_or,Bool.and_eq_true,putOk,Bool.not_eq_true'] at g
    obtain ⟨g0,-,g⟩ := g
    intro p hp' y hy h hh
    have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp g p (List.mem_range.mpr hp')) y (List.mem_range.mpr hy)) h (List.mem_range.mpr hh)
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq] at g
    rw [g0]
    simp only [Bool.false_eq_true,ite_false]
    unfold Inverse.undone
    rw [ite_eq_right (by omega),g.2,g.1.2]

theorem Crew.solved (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) : ∀ u < 2, ∀ y < 4, (solvedAcc u y).Held (Inverse.undone F) F := fun u hu y hy =>
  C.get hσ flow (made := false) (each2 solved_ok hu hy) fun p _ => (quads_mem p i n u hu y hy).2.1

end Inverse
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Inverse.Crew.held
