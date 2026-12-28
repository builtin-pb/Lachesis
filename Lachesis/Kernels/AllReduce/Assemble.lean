import Kernels.AllReduce.AssemblePush
import Kernels.AllReduce.SharedValues
import Kernels.AllReduce.NormArithmetic
import Kernels.AllReduce.Bound

/-! # The row and its error bounds

Read the three streams consumed in each norm out of shared memory. The
first came from one multicast. The other two were copied from this rank's
own tensors. The register calculation connects them to the two stores. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {B : H.Slots} {D : H.DynamicRows}
variable {j n row lane r : ℕ} {t : S.Thread} {R V : ℕ → ℕ}

theorem Receive.multicast (recv : Receive B D j row r lane t R) (hr : r < 8)
    (ht : row < 2048) (hi : lane < 896) (bs : Broadcast B j row lane V)
    (k : ℕ) (hk : k < 8) :
    bits (R (96+k/2)) (16*(k%2)) 16 = bits (V 595) (16*k) 16 := by
  have hd : k/2 < 4 := by omega
  obtain ⟨a,send,ha⟩ := bs.send r hr _ hd
  obtain ⟨v,w,last,s,hw⟩ := recv.sum _ hd
  obtain ⟨e,l,hv⟩ := recv.load 0 (by decide) _ hd
  have h := loaded_word hv (D.sum_value l s hw) (Nat.mod_lt _ (by decide))
  have bounds := H.contract.slot_in (p:=1) (j:=j) (by decide) ht hi
  have hv := last.eq hr (by unfold Calls.sumSlot; omega) (by unfold Calls.sumSlot; omega) send ha
  have lt : v < 2^32 := by rw [hv]; exact Nat.mod_lt _ (by decide)
  change R (96+k/2) = v%2^32%2^32 at h
  rw [h,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt,hv,half_in_word]

theorem Receive.copied (recv : Receive B D j row r lane t R) (hr : r < 8)
    (g : ℕ) (hg : g=1 ∨ g=2) (k : ℕ) (hk : k < 8) :
    Number (Finds S C H.X j r (if g=1 then .residual else .gamma))
      ((if g=1 then 7168*row else 0)+(8*lane+k))
      (bits (R ((if g=0 then 96 else if g=1 then 100 else 325)+k/2)) (16*(k%2)) 16) := by
  obtain ⟨e,l,load⟩ := recv.load g (by omega) (k/2) (by omega)
  obtain ⟨i,f,a,_,_,_,s,_⟩ := D.waited l (by omega)
  obtain ⟨u,hu,_⟩ := D.tensors.read (D.copies s).2.2.2.1
  have hv := D.copy_value l s hu
  have got := D.copied_number k hk l (by omega) hv
  have id := recv.launch
  unfold norm at id
  rw [show t.1.val/16=j by omega,show t.1.val%8=r by omega,recv.thread,recv.block] at got
  rw [loaded_word load hv (Nat.mod_lt _ (by decide))]
  exact got

variable (H : History S C) {B : H.Slots} {D : H.DynamicRows}

theorem assemble (hn : C.rows[j]? = some n) (ht : row < n)
    (unicast : ∀ i < 896, ∀ q < 8, ∀ d < 4, Unicast B j row i q d)
    (broadcast : ∀ i < 896, ∃ R, Broadcast B j row i R)
    (normalize : ∀ r < 8, ∃ U, Normalize B D j row r U) :
    Row S C H.X j row ∧ ∀ r < 8, Close S C H.X j r row := by
  suffices rowResult : Row S C H.X j row from
    ⟨rowResult,fun _ hr => close_of_row rowResult hr (D.tensors.unique j)⟩
  choose! V bs using broadcast
  obtain ⟨x,nums,sums⟩ := summed (T:=D.tensors) hn ht unicast bs
  let sum (h : ℕ) := bits (V (h/8) 595) (16*(h%8)) 16
  refine ⟨sum,?_⟩
  intro r hr
  obtain ⟨U,h⟩ := normalize r hr
  let word (a h : ℕ) := bits (U (h/8) (a+h%8/2)) (16*(h%8%2)) 16
  let G : Inputs := ⟨x,word 100,word 325⟩
  have reads : Reads S C H.X j r row G := by
    refine ⟨nums,?_,?_⟩
    · intro k hk
      obtain ⟨t,recv⟩ := h.receive (k/8) (by omega)
      simpa [G,word,Nat.div_add_mod] using recv.copied hr 1 (.inl rfl) (k%8) (by omega)
    · intro k hk
      obtain ⟨t,recv⟩ := h.receive (k/8) (by omega)
      simpa [G,word,Nat.div_add_mod] using
        recv.copied hr 2 (.inr rfl) (k%8) (by omega)
  have sent (i : ℕ) (hi : i < 896) (k : ℕ) (hk : k < 8) :
      bits (U i (96+k/2)) (16*(k%2)) 16 = sum (8*i+k) := by
    obtain ⟨t,hrecv⟩ := h.receive i hi
    have bound := (H.contract.rows _ (List.mem_of_getElem? hn)).2
    unfold sum
    rw [show (8*i+k)/8=i by omega,show (8*i+k)%8=k by omega]
    exact hrecv.multicast hr (by omega) hi (bs i hi) k hk
  have dec (a i k : ℕ) (hk : k < 8) :
      bits (U i (a+k/2)) (16*(k%2)) 16 = word a (8*i+k) := by
    unfold word
    rw [show (8*i+k)/8=i by omega,show (8*i+k)%8=k by omega]
  obtain ⟨y,w,p,plus,norm⟩ := norm_arithmetic (G:=G) h.data h.first h.second h.shared sent
    (fun i _ k hk => dec 100 i k hk) (fun i _ k hk => dec 325 i k hk)
  exact ⟨G,y,w,reads,
    D.tensors.leaves h.prenormed (fun i hi k hk => (p i hi k hk).1),
    D.tensors.leaves h.output (fun i hi k hk => (p i hi k hk).2),
    fun k hk => ⟨sums k hk,plus k hk⟩,norm⟩

#print axioms assemble

end Lachesis.AllReduce.History
