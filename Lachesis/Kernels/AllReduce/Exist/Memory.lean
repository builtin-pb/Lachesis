import Kernels.AllReduce.Exist.Host
import Kernels.AllReduce.Region

/-! # Within a launch the ordinary allocations name distinct memories

The eight communication buffers precede the control words. The five tensor memories have higher numbers and are distinct within the call. Later calls are free to reuse a tensor. -/

namespace Lachesis.AllReduce.Contract
open Front

variable {C : Calls} {S : Launches}

theorem memory (hc : Contract C S [text.program,normText.program])
    (ha : S.Admits [text.program,normText.program]) (k : Fin S.launches.length) :
    let g := S.launches[k]
    ∀ i j, i < g.ℓ.allocs.length → j < g.ℓ.allocs.length → g.memory i = g.memory j → i = j := by
  intro g i j hi hj eq
  have call := hc.call k
  have admits : g.ℓ.Admits g.d := (ha.2.1 _ (List.getElem_mem k.isLt)).2.1
  have length : g.ℓ.allocs.length = 14 := call.length
  have rank := Nat.mod_lt k.val (by decide : 0 < 8)
  have tensors := hc.tensors _ (List.getElem?_eq_some_iff.mp (hc.row_at k)).1 _ rank
  have small (a : Nat) (h : a < 9) :
      g.memory a = (if a=8 then 8+k.val%8 else a) := by
    split
    next e => subst a; exact (call.words_at admits).memory
    exact (call.buffers_at admits (by omega : a < 8)).memory
  have large (a : Nat) (lo : 9 ≤ a) (hi : a < g.ℓ.allocs.length) :
      ∃ x : Arr, a = 9+x.nth ∧ g.memory a = C.tensor (k.val/16) (k.val%8) x ∧ 16 ≤ g.memory a := by
    obtain ⟨x,tx⟩ : ∃ x : Arr, a = 9+x.nth := by
      rw [length] at hi
      interval_cases a
      exacts [⟨.shard,rfl⟩,⟨.residual,rfl⟩,⟨.gamma,rfl⟩,⟨.output,rfl⟩,⟨.prenormed,rfl⟩]
    have mem : g.memory a = C.tensor (k.val/16) (k.val%8) x := by
      rw [tx]; exact (call.tensor_at admits x).memory
    exact ⟨x,tx,mem,by rw [mem]; exact (tensors.1 x).1⟩
  rcases lt_or_ge i 9 with u|u <;> rcases lt_or_ge j 9 with v|v
  · rw [small i u,small j v] at eq; split_ifs at eq <;> omega
  · rw [small i u] at eq; obtain ⟨_,_,_,_⟩ := large j v hj; split at eq <;> omega
  · rw [small j v] at eq; obtain ⟨_,_,_,_⟩ := large i u hi; split at eq <;> omega
  · obtain ⟨x,rfl,hx,_⟩ := large i u hi
    obtain ⟨y,rfl,hy,_⟩ := large j v hj
    rw [tensors.2 x y (hx.symm.trans (eq.trans hy))]

end Lachesis.AllReduce.Contract
