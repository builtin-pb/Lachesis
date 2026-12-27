import Kernels.AllReduce.Clear.Use
import Kernels.AllReduce.Clear.Value

/-!
# The words cleared by a lane

Index the records by iteration and by position among the four minima.
The induction retains the instruction number and the actual reply at
each position. Thus two occurrences at the same offset must be the
very same instruction.
-/

namespace Lachesis.AllReduce.Clear
open Front

variable {S : Launches} {ds : List KDecoded} {κ a stop idx i j : Nat} {r : Record}
  {L : Lane} {p : Bool} {rs : Actions}

private theorem one {size o b m : Nat} {v : Nat → Val}
    (small : size < 2^32) (fit : o+16 ≤ 3*size) (aligned : (b+o)%4 = 0) :
    (i,r) ∈ access κ m b size (o%2^64) j v ↔
      ∃ d < 4, i = j+8+2*d ∧ r = erase κ m (o+4*d) (v d) := by
  rw [Nat.mod_eq_of_lt (by omega),access,ite_eq_left fit,batch_mem]
  have align (d : Nat) : (b+(o+4*d))%4 = 0 := by omega
  simp only [atomic,align,↓reduceIte]

private theorem Sweep.batches (h : Sweep κ L a stop idx rs)
    (small : L.C.size < 2^32)
    (fit : ∀ z < stop, a+16*z+16 ≤ 3*L.C.size ∧ (L.C.buffer L.r L.r + (a+16*z))%4 = 0) :
    ∃ f : Nat → Nat × (Nat → Val), ∀ i r, (i,r) ∈ rs ↔
      ∃ k d, idx+k*(896*L.n) < stop ∧ d < 4 ∧ i = (f k).1+8+2*d ∧
        r = erase κ L.r (a+16*(idx+k*(896*L.n))+4*d) ((f k).2 d) := by
  induction h with
  | done ge =>
    refine ⟨fun _ => (0,fun _ => .num 0),?_⟩
    intro i r
    exact iff_of_false (by simp) (by rintro ⟨k,d,lt,-⟩; omega)
  | @step idx m rs lt v tail ih =>
    obtain ⟨f,old⟩ := ih
    let g : Nat → Nat × (Nat → Val)
      | 0 => (m,v)
      | k+1 => f k
    refine ⟨g,?_⟩
    intro i r
    have next (k : Nat) : idx+(k+1)*(896*L.n) = idx+896*L.n+k*(896*L.n) := by
      rw [Nat.succ_mul]; omega
    rw [List.mem_append,one small (fit _ lt).1 (fit _ lt).2,old]
    constructor
    · rintro (⟨d,hd,e,h⟩|⟨k,d,le,hd,e,h⟩)
      · refine ⟨0,d,?_,hd,e,?_⟩
        · simpa using lt
        · simpa [g] using h
      · exact ⟨k+1,d,by rw [next]; exact le,hd,e,by rw [next]; exact h⟩
    · rintro ⟨_|k,d,le,hd,e,h⟩
      · exact .inl ⟨d,hd,e,by simpa [g] using h⟩
      · rw [next] at le h
        exact .inr ⟨k,d,le,hd,e,h⟩

private theorem offset {b b' m : Nat} {v v' : Val} (eq : erase κ m b v = erase κ m b' v') :
    b = b' := by
  simp only [erase,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,
    and_true] at eq
  have first := congrArg (fun l : List Location => l[0]?) eq.1
  simpa [heapBytes] using first

namespace Lane.Swept

variable (h : L.Swept κ p rs) (hc : Contract L.C S ds) (given : L.Given j)
include h hc given

private theorem positions :
    ∃ f : Nat → Nat × (Nat → Val), ∀ i r, (i,r) ∈ rs ↔ ∃ k d,
      p.toNat < (L.C.prior j).parts ∧
      Calls.stride L.n L.x (128*L.y+L.u) k < ((L.C.prior j).due p.toNat+15)/16 ∧
      d < 4 ∧ i = (f k).1+8+2*d ∧
      r = erase κ L.r ((L.C.prior j).clearBase p.toNat +
        16*Calls.stride L.n L.x (128*L.y+L.u) k + 4*d) ((f k).2 d) := by
  unfold Swept at h
  rw [given.base hc] at h
  obtain ⟨f,mem⟩ := h.batches hc.room.2.2 (by
    intro z hz
    have active := given.active hc (Nat.zero_lt_of_lt hz)
    rw [given.count hc active] at hz
    have := (hc.clear_range given.valid active).1
    have := hc.aligned.1 L.r L.r
    exact ⟨hc.clear_in given.valid active hz,by omega⟩)
  refine ⟨f,?_⟩
  intro i r
  rw [mem]
  constructor
  · rintro ⟨k,d,lt,rest⟩
    have active := given.active hc (Nat.zero_lt_of_lt lt)
    rw [given.count hc active] at lt
    exact ⟨k,d,active,lt,rest⟩
  · rintro ⟨k,d,active,lt,rest⟩
    exact ⟨k,d,by rw [given.count hc active]; exact lt,rest⟩

theorem uses (mem : (i,r) ∈ rs) : ∃ k d v,
    p.toNat < (L.C.prior j).parts ∧
    Calls.stride L.n L.x (128*L.y+L.u) k < ((L.C.prior j).due p.toNat+15)/16 ∧ d < 4 ∧
    r = erase κ L.r ((L.C.prior j).clearBase p.toNat +
      16*Calls.stride L.n L.x (128*L.y+L.u) k + 4*d) v := by
  obtain ⟨_,at_⟩ := h.positions hc given
  obtain ⟨k,d,hp,lt,hd,_,eq⟩ := (at_ _ _).mp mem
  exact ⟨k,d,_,hp,lt,hd,eq⟩

theorem cover {k d : Nat} (active : p.toNat < (L.C.prior j).parts)
    (lt : Calls.stride L.n L.x (128*L.y+L.u) k < ((L.C.prior j).due p.toNat+15)/16)
    (hd : d < 4) :
    ∃ i v, (i,erase κ L.r ((L.C.prior j).clearBase p.toNat +
      16*Calls.stride L.n L.x (128*L.y+L.u) k + 4*d) v) ∈ rs := by
  obtain ⟨f,at_⟩ := h.positions hc given
  exact ⟨(f k).1+8+2*d,(f k).2 d,(at_ _ _).mpr ⟨k,d,active,lt,hd,rfl,rfl⟩⟩

theorem once {i' b : Nat} {v v' : Val}
    (mem : (i,erase κ L.r b v) ∈ rs) (mem' : (i',erase κ L.r b v') ∈ rs) : i = i' := by
  obtain ⟨f,at_⟩ := h.positions hc given
  obtain ⟨k,d,_,_,hd,rfl,eq⟩ := (at_ _ _).mp mem
  obtain ⟨k',d',_,_,hd',rfl,eq'⟩ := (at_ _ _).mp mem'
  have eq := (offset eq).symm.trans (offset eq')
  unfold Calls.stride at eq
  have := (hc.rows L.n (List.mem_of_getElem? given.row)).1
  obtain rfl : d = d' := by omega
  obtain rfl : k = k' := Nat.eq_of_mul_eq_mul_right (show 0 < 896*L.n by omega) (by omega)
  rfl

end Lane.Swept
end Lachesis.AllReduce.Clear
#print axioms Lachesis.AllReduce.Clear.Lane.Swept.once
