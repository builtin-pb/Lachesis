import Kernels.AllReduce.AssembleShape
import Kernels.AllReduce.TensorNumbers
import Kernels.AllReduce.Ring.Drift
import Kernels.AllReduce.PushArithmetic

/-! # The numbers in the multicast

Work word by word, using the final value of each polling vector. The
owner's input register values identify all eight addends. The packed
sum identifies a single result, shared across all the ranks even when
the addition itself leaves a choice. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {B : H.Slots}
variable {j n row lane q r b v w : ℕ} {a : H.E}

theorem loaded_word (hv : Loaded 4 (H.X.rv a) v) (ha : H.X.rv a = .num w) (hw : w < 2^32) :
    v = w := by
  rw [ha] at hv
  exact Eq.trans hv (Nat.mod_eq_of_lt hw)

theorem Slots.LastRead.eq (last : B.LastRead j r b v) (hr : r < 8)
    (hb : b < 3*C.size) (al : b%4=0) (send : B.send j r b a) (ha : H.X.wv a = .num w) :
    v = w := by
  obtain ⟨e,rd,hv,seen⟩ := last
  have good := B.good hr hb al
  have same : H.X.rv e = H.X.wv a := by
    rcases seen with full|⟨x,r₀,full,po⟩
    · obtain ⟨p,hp,_,eq⟩ := good.payload H.ok (B.drift hr) rd full
      rwa [B.send_once hp send] at eq
    · obtain ⟨p,hp,_,_,_,eq⟩ := good.reload H.ok (B.drift hr) r₀ rd full po
      rwa [B.send_once hp send] at eq
  obtain ⟨_,_,u,hu,hw,_⟩ := B.send_op send
  obtain rfl := Val.num.inj (ha.symm.trans hw)
  exact loaded_word hv (same.trans ha) hu

variable {R : ℕ → ℕ} {T : H.Tensors}

include T in
theorem Broadcast.shard (bs : Broadcast B j row lane R) (hn : C.rows[j]? = some n)
    (ht : row < n) (hi : lane < 896) (hq : q < 8) (k : ℕ) (hk : k < 8)
    (uni : Unicast B j row lane q (k/2)) :
    ∃ x, Number (Finds S C H.X j q .shard) (7168*row+(8*lane+k)) x ∧
      bits (R (150+4*q+k/2)) (16*(k%2)) 16 = sent x := by
  obtain ⟨a,e,v,w,read,load,send,hw,lo,high⟩ := uni
  obtain ⟨z,hz,small,_⟩ := T.read read
  obtain rfl := loaded_word load hz small
  have h := T.read_number read hz (q:=7168*row+8*lane+2*(k/2)) (by omega) (k%2) (by omega)
  rw [show 7168*row+8*lane+2*(k/2)+k%2 = 7168*row+(8*lane+k) by omega] at h
  have rank := H.contract.shard_bounds hn ht hq
  have bounds := H.contract.slot_in (j:=j) (p:=0) (row:=row/8*8+q) (by decide) (by omega) hi
  have val := (bs.words q hq (k/2) (by omega)).eq (by omega)
    (by unfold Calls.shardSlot; omega) (by unfold Calls.shardSlot; omega) send hw
  refine ⟨_,h,?_⟩
  rw [val]
  rcases show k%2=0 ∨ k%2=1 by omega with e|e
  · rw [e]; exact lo
  · rw [e]; exact high

include T in
theorem summed (hn : C.rows[j]? = some n) (ht : row < n)
    (unicast : ∀ i < 896, ∀ q < 8, ∀ d < 4, Unicast B j row i q d)
    {V : ℕ → ℕ → ℕ} (broadcast : ∀ i < 896, Broadcast B j row i (V i)) :
    ∃ x : ℕ → ℕ → ℕ,
      (∀ q < 8, ∀ h < 7168, Number (Finds S C H.X j q .shard) (7168*row+h) (x q h)) ∧
      ∀ h < 7168, Summed ((List.range 8).map (x · h)) (bits (V (h/8) 595) (16*(h%8)) 16) := by
  have input (q : ℕ) (hq : q < 8) (h : ℕ) (hh : h < 7168) :
      ∃ x, Number (Finds S C H.X j q .shard) (7168*row+h) x ∧
        bits (V (h/8) (150+4*q+h%8/2)) (16*(h%8%2)) 16 = sent x := by
    have hi : h/8 < 896 := by omega
    simpa only [Nat.div_add_mod] using (broadcast (h/8) hi).shard (T:=T) hn ht hi hq (h%8)
      (by omega) (unicast _ hi q hq _ (by omega))
  choose! x nums same using input
  refine ⟨x,nums,?_⟩
  intro h hh
  have bs := broadcast (h/8) (by omega)
  rw [←half_in_word]
  exact push_arithmetic bs.data bs.narrow bs.pack _ (by omega) (fun q hq => same q hq h hh)

end Lachesis.AllReduce.History
