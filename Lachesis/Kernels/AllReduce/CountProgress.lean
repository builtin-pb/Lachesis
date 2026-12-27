import Kernels.AllReduce.Count
import Kernels.AllReduce.OrderHang
import Kernels.AllReduce.Ring.Thread

/-! # The final poll cannot be left waiting

The poll is downstream of the increments. Once every thread zero has reached its increment, the last count is exactly the size of the grid. The eventual reset lies after this pending event in program order. -/

namespace Lachesis.AllReduce.Stall
open Front Exec
variable {S : Launches} {C : Calls} (σ : Stall S C)
    {r j n : Nat} {t : S.Thread} {b : σ.E} {q : S.Thread × Nat} {k : Nat} {v : Val}

theorem count (B : σ.H.Counter r) (row : C.rows[j]? = some n)
    (round : σ.Round (2*j+1))
    (advance : ∀ u : S.Thread, u.1.val = norm j r → u.2.2.val = 0 →
      (σ.Finished u ∨ ∃ w, σ.Waiting u w) → ∃ a, B.inc j u.2.1.val a)
    (idx : t.1.val = norm j r)
    (wait : σ.X.WaitsAt σ.D b)
    (hb : σ.X.ev b = .own t q k (.acc ⟨heapBytes t.1.val 8 32 4,
      .read (.strong .relaxed .sys) (.wait (.cmp .lt 32 false n true)) v⟩))
    (later : ∀ z : {e // σ.D e}, B.reset j z → σ.X.po b z.val) : False := by
  have hr := B.rank
  have all (x) (lt : x < n) : ∃ a, B.inc j x a := by
    obtain ⟨u,⟨hu,hx,ht⟩,_⟩ := σ.hc.norm_thread row hr lt (show 0 < 896 by decide)
    exact hx ▸ advance u hu ht (round.peers u (by unfold norm at hu; omega))
  have pending : ¬∃ z, B.reset j z := by
    rintro ⟨z,hz⟩
    exact wait.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ z.property (later z hz))
  unfold norm at idx
  have mem := (σ.H.words_region (κ := t.1) (r := r) (by omega)).memory
  have fp : σ.X.fp b = globalBytes (8+r) 32 4 := by
    rw [fp_own hb]
    exact heapBytes.mapped mem
  obtain ⟨_,w,hw,bad⟩ := round.blocked t (by omega) b ⟨wait, by simp [thOf,hb]⟩
  simp only [In,fp] at hw
  have ans := B.ready row all pending hw
  have hi : n < 2^32 := by have := (σ.hc.rows _ (List.mem_of_getElem? row)).2; omega
  simp [acc?,hb,ans,Op.withVal,Op.answers,History.count_test hi hi] at bad

end Lachesis.AllReduce.Stall
#print axioms Lachesis.AllReduce.Stall.count
