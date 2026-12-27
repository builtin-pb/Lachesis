import Kernels.SparseAttention.Layout
import Proofs.Kit.Copy

/-!
# Tensor maps of the launch

The host fixes all four maps in the second parameter. Their locations are
generic parameter addresses. Hardware reads of the tensor itself use the
allocations of the corresponding argument.
-/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {d : KDecoded}

private theorem bytes_lt (a : Alloc) (p n : Nat) :
    ((List.range n).map fun j =>
      ((a.init (p - a.base + j)).map Fin.val).getD 0 * 256 ^ j).sum < 256 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h : ((a.init (p - a.base + n)).map Fin.val).getD 0 < 256 := by
      cases a.init (p - a.base + n) with
      | none => decide
      | some b => exact b.isLt
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Nat.pow_succ', Nat.add_comm]
    exact (Nat.add_lt_add_left ih _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ h)

/-- The full range of an index is possible, including the sign bit alone. -/
theorem word_lt (k : KLaunch) (a : Nat) : k.word a < 2^32 := by
  unfold KLaunch.word
  generalize k.allocs.find? _ = found
  cases found with
  | none => exact Nat.two_pow_pos _
  | some A =>
    rw [Option.map_some,Option.getD_some,show (2 : Nat)^32 = 256^4 by decide +kernel]
    exact bytes_lt A a 4

/-- Signed coordinates used by Tmap.bytes. Every nonnegative in-pool
index gives exactly the host slot. All other indices receive zero fill. -/
theorem signed {v : Nat} (hv : v < 2^32) (hp : pool k < 2^31) :
    (0 ≤ toInt 32 v ∧ toInt 32 v < (pool k : Int) ↔ v < pool k) ∧
    (v < pool k → (toInt 32 v).toNat = v) := by
  unfold toInt
  rw [Nat.mod_eq_of_lt hv]
  split <;> omega

def hostAt (k : KLaunch) (a : Nat) : Loc := (k.allocLoc 1 a).getD (sm 0 0)

theorem buffer (H : Setup k d) {a p n : Nat} (b : k.Buffer p n) (ha : p ≤ a ∧ a < p+n) :
    k.allocLoc 1 a = some (hostAt k a) := by
  obtain ⟨A,hA,hp,hn⟩ := b
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hA
  have loc := Front.allocLoc_eq k hi (n := a) (by omega) (by omega) (Nat.mod_one _) Nat.one_pos
    fun j B hB hne => H.admits.apart j i B A hB hi hne
  rw [hostAt,loc]; rfl

theorem global (H : Setup k d) (t : Thread k) {a : Nat} (which : Arr)
    (ha : which.addr k ≤ a ∧ a < which.addr k + which.size k) :
    (env k d t).locate (.sp .global) 1 a = some (hostAt k a) := by
  rw [H.global]
  exact buffer H (H.host.buffers which) ha

theorem rank (H : Setup k d) (t : Thread k) {o : Nat} (ho : o < smBytes) :
    (env k d t).rank (adr o) = some 0 := by
  have hm : (env k d t).mapa (adr o) 0 = some (adr o) :=
    H.mapa t (by unfold adr; unfold smBytes at ho; omega)
  unfold Env.rank
  rw [show List.range 32 = 0 :: (List.range 32).tail from rfl, List.find?_cons, hm]
  simp

/-- Descriptor indices in the fixed host list. -/
def entry (k : KLaunch) (i : Fin 4) :=
  (descriptors k (Arr.q.addr k) (Arr.kv.addr k) (Arr.out.addr k))[i.val]'(by
    simpa only [descriptors, List.length_cons, List.length_nil] using i.isLt)

theorem lookup (H : Setup k d) (t : Thread k) (i : Fin 4) :
    (env k d t).tmap (place (entry k i).1) = some (entry k i).2 := by
  change k.maps.lookup _ = _
  rw [H.host.maps]
  obtain ⟨i,hi⟩ := i
  rcases i with _|_|_|_|_
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem valid (H : Setup k d) (t : Thread k) (i : Fin 4) :
    (entry k i).2.Ok ∧
    ((env k d t).locate (.sp .global) (entry k i).2.align (entry k i).2.base).isSome := by
  have h : (place (entry k i).1, (entry k i).2) ∈ k.maps := by
    rw [H.host.maps]
    exact List.mem_map.mpr ⟨entry k i,List.getElem_mem _,rfl⟩
  obtain ⟨ok,-,bound⟩ := H.admits.maps _ h
  rw [H.global]
  exact ⟨ok,bound⟩

/-- The swizzle of an absolute address in Tmap.bytes, as an offset. -/
theorem sw_addr {w : Nat} (hw : w = 128 ∨ w = 64) (x : Nat) :
    (adr x ^^^ adr x / 128 % (w/16) * 16) = adr (Layout.sw w x) := by
  rw [← Layout.sw_adr hw, Nat.mul_comm _ 16,
    show adr x / 128 % (w/16) = (adr x / 128 + 8 - 0) % (w/16) by rcases hw with rfl|rfl <;> omega]

end Lachesis.SparseAttention.Box
