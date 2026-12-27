import Kernels.GatedDelta.NumPairCrew
import Kernels.GatedDelta.NumWeights
import Kernels.GatedDelta.NumOwn

/-! # The matrices of a pair in shared memory

Each line that stores an entry of the inverses or of the weights is a function of the entry. So an entry has at most three
times in a chunk, and what a line stores is kept to the next. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat} {e : H.E}

/-- Half of four bytes. -/
theorem Scene.Kept.half {o T v h : Nat} (K : σ.Kept (bytes c 4 o) T v) (hh : h < 2) : σ.Kept (bytes c 2 (o+2*h)) T (bits v (16*h) 16) := by
  refine ⟨by rw [bytes_span]; exact Nat.mod_lt _ (by decide),fun y l hl => ?_⟩
  have hb := bytes_bits (H := H) l (List.mem_of_getElem? hl)
  unfold bytes at hl
  simp only [List.getElem?_map,Option.map_eq_some_iff] at hl
  obtain ⟨z,hz,rfl⟩ := hl
  obtain ⟨hy,rfl⟩ : y < 2 ∧ y = z := by
    obtain ⟨u,e⟩ := List.getElem?_eq_some_iff.mp hz
    simp at u e; omega
  have := K.2 (2*h+y) (sm c (o+2*h+y)) (by unfold bytes; rw [List.getElem?_map,List.getElem?_range (by omega)]; simp [Nat.add_assoc])
  rw [hb] at this ⊢
  have cut : bits (bits v (16*h) 16) (8*y) 8 = bits v (8*(2*h+y)) 8 := by
    unfold bits
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    all_goals
      obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      all_goals omega
  rwa [cut]

theorem Scene.Kept.pair {o T a b : Nat} (K : σ.Kept (bytes c 2 o) T a) (K' : σ.Kept (bytes c 2 (o+2)) T b) : σ.Kept (bytes c 4 o) T (a + 2^16*b) := by
  have := K.append K' bytes_bits bytes_bits
  rwa [← bytes_add,bytes_span] at this

namespace Inverse

/-! ## The lines that write an entry -/

def quarter (j : Nat) : Nat := 2*(j/32) + j%16/8
def mLine (u j : Nat) : Nat := [1095,1100,1145,1150].getD (quarter j) 0 + 136*u
def uLine (u i j : Nat) : Nat := if i/8 < j/8 then mLine u j else if i/8 = j/8 then 1413 else if i/16 = j/16 then 1446+29*u else if i/32 = j/32 then 1517 else if j < 16 then 1604 else 1610
def aLine (u j : Nat) : Nat := 1744+142*u+2*quarter j
def wLine (u j : Nat) : Nat := [1941,1942,1984,1985].getD (quarter j) 0 + 96*u
def times (z : Zone) (u i j : Nat) : List Nat := if z = .weights then [wLine u j] else [mLine u j,uLine u i j,aLine u j]

/-- The uses that write, by their line, zone and stage. -/
def writers (h : Nat) : List (Nat × Zone × Nat) := (block h).flatMap fun c => (c.uses.filter Use.write).map fun u => (c.pos,u.zone,u.j)
def timesOk (p : Nat) (x : Nat × Zone × Nat) : Bool := (layout.spans p x.1).all fun r => Nat.beq (r.1%2) 0 && Nat.beq (r.2%2) 0 && (List.range (r.2/2)).all fun b =>
  let y := entry (r.1/2+b); (times x.2.1 x.2.2 y.1 y.2).any (Nat.beq x.1) && Nat.blt x.2.2 2

set_option maxRecDepth 100000
theorem times_ok0 : ((List.range' 0 64).all fun p => (writers 0).all (timesOk p)) = true := by decide +kernel
theorem times_ok1 : ((List.range' 64 64).all fun p => (writers 1).all (timesOk p)) = true := by decide +kernel

/-- **The times of a byte** of the inverses or the weights. -/
theorem entry_time (hσ : σ.lines = scriptOf) {z : Zone} (hz : z = .inverse ∨ z = .weights) {N o S : Nat} (ho : o < 8192) (h : σ.Timed e (z.loc c N 0 o) S) (w : H.X.Writes e) (h1 : 10000*N ≤ S) (h2 : S < 10000*N + 10000) :
    ∃ L ∈ times z (N%2) (entry (o/2)).1 (entry (o/2)).2, S = 10000*N + L := by
  have ok : ownB z .inverse 0 10000 = true ∧ z.size = 8192 := by rcases hz with rfl | rfl <;> decide +kernel
  obtain ⟨t,i,n,B,b,u,p,hb,hu,hr,rfl,hz',hn,hp,rfl,-,-,C,wr⟩ := h.owned (rl := .inverse) (ρ := 0) (ρ' := 10000) hσ ok.1 le_rfl (by rw [ok.2]; exact ho) w (by omega) (by omega)
  have lt : t.2.val < 128 := by
    unfold GatedDelta.role at hr
    split_ifs at hr <;> first | (unfold wp at *; omega) | cases hr
  have key : B = block (t.2/64) ∧ n%2 = 0 := by
    have ev := prior_even k t.1 i
    cases p with
    | inverse => exact ⟨rfl,by omega⟩
    | opening r | state r | closing r | first r | second r | loader r | early r | fetch r | send r => exact absurd (hr.symm.trans r) (by decide)
  obtain ⟨rfl,even⟩ := key
  have mem : (b.pos,u.zone,u.j) ∈ writers (t.2.val/64) := List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,wr⟩,rfl⟩⟩
  have ck : timesOk t.2.val (b.pos,u.zone,u.j) = true := by
    rcases Nat.lt_or_ge t.2.val 64 with g | g
    · rw [show t.2.val/64 = 0 by omega] at mem
      exact List.all_eq_true.mp (List.all_eq_true.mp times_ok0 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) _ mem
    · rw [show t.2.val/64 = 1 by omega] at mem
      exact List.all_eq_true.mp (List.all_eq_true.mp times_ok1 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) _ mem
  obtain ⟨r,hr1,y,hy,q⟩ := (laid (n := n) lt even b hb u hu hp).byte hp C
  have := (sm_inj q).2
  have ck := List.all_eq_true.mp ck r hr1
  simp only [Bool.and_eq_true,Nat.beq_eq] at ck
  unfold Use.start Zone.start at this
  subst hn
  rw [hz'] at this ck
  have o_ : o = r.1 + y := by omega
  have := List.all_eq_true.mp ck.2 (y/2) (List.mem_range.mpr (by omega))
  rw [show r.1/2 + y/2 = o/2 by omega] at this
  simp only [Bool.and_eq_true,Nat.blt_eq,List.any_eq_true,Nat.beq_eq] at this
  obtain ⟨⟨L,hL,e⟩,lt2⟩ := this
  exact ⟨L,by rwa [show (n+u.j)%2 = u.j by omega],by rw [e]⟩

end Inverse
end Lachesis.GatedDelta
