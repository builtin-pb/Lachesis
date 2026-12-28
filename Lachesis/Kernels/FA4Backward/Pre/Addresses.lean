import Kernels.FA4Backward.Coordinates
import Kernels.FA4Backward.Vector
import Proofs.Kit.Flow.Arith

/-! # The preprocess reads and scratch writes

A query tile has 128 packed rows. There are twice that many threads.
A log read can reach the following tile. Neither log stores nor dot
stores do. Every row used by one of the eight pairs of vector loads
is in the current tile. -/

namespace Lachesis.Backward.Pre
open Front Setup
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {S : Launches} (D : Setup S) (t : S.Thread)

def tile := block t % D.c.tiles
def pack := block t / D.c.tiles % D.c.packs
def batch := block t / (D.c.tiles * D.c.packs)
def left := 4*D.c.queries - 128*tile D t

def head (u : Nat) := 4*pack D t + u%4
def token (u : Nat) := 32*tile D t + u/4
def part (t : S.Thread) (j : Nat) := tid t/16 + 16*j
def column (t : S.Thread) := 8*(tid t%16)

/-- Byte address of the saved natural logarithm. -/
def lse := D.c.base .lse +
  4*((batch D t*D.c.channels .q + head D t (tid t))*D.c.queries + token D t (tid t))

def slice (x : Buffer) (j : Nat) :=
  D.c.matrix x (batch D t) (head D t (part t j)) (token D t (part t j)) (column t)

def stat (x : Buffer) (u : Nat) := statistic D.c x (batch D t) (head D t u) (token D t u)

def clear (j : Nat) :=
  let x := Buffer.accum .q
  D.c.base x + 4*(batch D t*D.c.plane x + pack D t*D.c.stride x +
    16384*tile D t + 4*tid t + 1024*j)

variable {D t} {j u : Nat} {x : Buffer}

structure Active (D : Setup S) (t : S.Thread) : Prop where
  launch : t.1.val = 0

namespace Active
variable (h : Active D t)
include h

theorem bounds : tid t < 256 ∧ tile D t < D.c.tiles ∧ pack D t < D.c.packs ∧
    batch D t < D.c.batch := by
  obtain ⟨a,b,c,d,_⟩ := D.pre_bounds t h.launch
  exact ⟨a,b,c,d⟩

theorem remaining : 128 ≤ left D t ∧ left D t < 2^31 := by
  have a := h.bounds.2.1
  have b := (Layout.widths D.inv.sizes).1
  unfold Call.tiles at a
  unfold left
  omega

theorem valid (hu : u < left D t) :
    head D t u < D.c.channels .q ∧ token D t u < D.c.queries := by
  have p := h.bounds.2.2.1
  unfold left at hu
  unfold Call.packs at p
  simp only [head,token,Call.channels]
  omega

theorem part_lt (hj : j < 8) : part t j < 128 := by
  have := h.bounds.1
  unfold part
  omega

theorem log_access (hi : tid t < left D t) : D.Access .lse (lse D t) 4 := by
  obtain ⟨hh,hr⟩ := h.valid hi
  obtain ⟨lo,up⟩ := Layout.lse h.bounds.2.2.2 hh hr
  have al := (D.inv.memory.allocated .lse).2.1
  exact ⟨lo,up,by unfold lse; omega,by decide⟩

theorem stat_access (hx : x = .dot ∨ x = .log₂) (hu : u < 128) :
    D.Access x (stat D t x u) 4 := by
  obtain ⟨hh,hr⟩ := h.valid (hu.trans_le h.remaining.1)
  obtain ⟨lo,up,_⟩ := Layout.statistic_range D.inv.sizes hx h.bounds.2.2.2 hh hr
  have al := (D.inv.memory.allocated x).2.1
  exact ⟨lo,up,by unfold stat statistic; omega,by decide⟩

theorem slice_access (hx : x = .o ∨ x = .g) (hj : j < 8) :
    D.Access x (slice D t x j) 16 := by
  obtain ⟨hh,hr⟩ := h.valid ((h.part_lt hj).trans_le h.remaining.1)
  have al := (D.inv.memory.allocated x).2.1
  let y (e : Nat) : Cell := ⟨.q,batch D t,head D t (part t j),token D t (part t j),e⟩
  have a (e : Nat) (he : e < 128) : (y e).Valid D.c := ⟨h.bounds.2.2.2,hh,hr,he⟩
  have lo := (Layout.matrix (a (column t) (by unfold column; omega)) (x := x)
    (.inr (.inl ⟨rfl,by rcases hx with rfl|rfl <;> simp⟩))).1
  have up := (Layout.matrix (a (column t+7) (by unfold column; omega)) (x := x)
    (.inr (.inl ⟨rfl,by rcases hx with rfl|rfl <;> simp⟩))).2.1
  refine ⟨lo,?_,?_,by decide⟩
  · have step : D.c.matrix x (y (column t+7)).b (y (column t+7)).h (y (column t+7)).i
        (column t+7) + 2 = slice D t x j + 16 := by
      unfold slice Call.matrix
      simp only [y,Nat.mul_add,Nat.add_assoc]
    rw [← step]
    exact up
  · unfold slice Call.matrix column
    apply Nat.mod_eq_zero_of_dvd
    apply Nat.dvd_add al
    simp only [Nat.mul_add,Nat.mul_left_comm 2]
    omega

theorem clear_access (hj : j < 16) :
    D.Access (.accum .q) (clear D t j) 16 := by
  obtain ⟨ht,hm,hp,hb⟩ := h.bounds
  have w : 16384*tile D t + 4*tid t + 1024*j + 3 < D.c.stride (.accum .q) := by
    unfold Call.tiles at hm
    simp only [Call.stride,Call.padded]; omega
  have full := Lachesis.Real.mix_lt (y' := 0)
    (Lachesis.Real.mix_lt (y' := 0) w (.inl hp)) (.inl hb)
  simp only [Nat.add_zero] at full
  have size : D.c.bytes (.accum .q) = 4*(D.c.batch*(D.c.packs*D.c.stride (.accum .q))) := by
    simp only [Call.bytes,Call.plane,Call.groups]; ring
  have plane : D.c.plane (.accum .q) = D.c.packs*D.c.stride (.accum .q) := rfl
  have al := (D.inv.memory.allocated (.accum .q)).2.1
  refine ⟨Nat.le_add_right _ _,?_,?_,by decide⟩
  · rw [size]; simp only [clear,plane]; omega
  · simp only [clear,plane,Call.stride,Call.padded]
    simp only [Nat.mul_left_comm _ 128]
    omega

end Active
end Lachesis.Backward.Pre
