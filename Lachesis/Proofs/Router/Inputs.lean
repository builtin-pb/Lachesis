import Proofs.Router.Scores
import Proofs.Router.Ownership
import Proofs.Kit.Input

/-!
# The caller's logits and correction biases

The footprints are in allocation order. Each byte of a read comes from
initial memory, since no ordinary store can touch an input tensor.
The two inputs may share bytes.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {x : Tensor} {off n v : Nat}

/-- A load from a caller's array returns exactly the number in its low
`n` bytes, even when the launch specifies that number with higher bits. -/
theorem HostRead.returns (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hy : y.rs = runs y.t) (h : HostRead y x off n v)
    {a : Nat} (hh : ℓ.Holds (ptr ℓ x + off) n a) : v = a % 256^n := by
  obtain ⟨hx,hn,i,w,fp,hf,hb,hi,hl⟩ := h
  rw [hy] at hi
  obtain ⟨r,hread⟩ := he.own_of (k := 0) (j := 0) (x := .acc ⟨fp,.read .weak .ret w⟩) hi rfl
  have hinit (j : Nat) (l : Loc) (hj : fp[j]? = some l) :
      ℓ.init d l = .num (a / 256^j % 256) := by
    have hjn : j < n := hb.length ▸ (List.getElem?_eq_some_iff.mp hj).1
    have hm := global_order y.decoded y.hc y.t hf hb
    apply KLaunch.Holds.init y.hc.admits hh hjn
    rw [← (mapM_getElem? hm).2,List.getElem?_range hjn] at hj
    exact hj
  have only (z : E) (l : Loc) (hz : G.rf z l r) : G.IsInit z := by
    by_contra hi
    obtain ⟨hw,-,hzl,hrl⟩ := ha.wf.rf_wf _ _ _ hz
    have hmem : l ∈ fp := by simpa [Exec.In,Exec.fp,Ev.fp,hread] using hrl
    obtain ⟨a,b,rfl⟩ := hb.heap hmem
    have hp := payload_at (checked_barrier y.hd) hr he ht
      (l := .heap a b) (p := none) rfl hi (.inr hw) hzl
    obtain ⟨t,_,fp',_,hwrite,hr'⟩ := hp.store hw
    have hmem' : Loc.heap a b ∈ fp' := by simpa [Exec.In,Exec.fp,Ev.fp,hwrite] using hzl
    obtain ⟨_,_,_,hs⟩ := (ht t).choose_spec.store (he.upTo.own_lt hwrite) hr'
    cases hs with
    | output ho hb' =>
      have heq := (hb'.same y.hc hb ho.not_input hmem' hmem).1
      exact Bool.false_ne_true (ho.not_input.symm.trans (heq ▸ hx))
    | shared => obtain ⟨_,_,heq⟩ := sharedWord_byte hmem'; cases heq
    | «local» => obtain ⟨_,heq⟩ := localWord_byte hmem'; cases heq
  obtain ⟨u,rfl,hu⟩ := load_of_inits he.upTo ha hread hinit only
  rw [hb.length] at hu
  rw [Loaded,show 2^(8*n) = 256^n by rw [pow_mul]; rfl,hu] at hl
  exact hl

/-- The actual loaded value is a width-bounded representation of
the bytes the caller supplied. -/
theorem HostRead.value (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hy : y.rs = runs y.t) (h : HostRead y x off n v) :
    v < 2^(8*n) ∧ ℓ.Holds (ptr ℓ x + off) n v := by
  obtain ⟨_,_,_,-,hb,-⟩ := h.2.2
  have hw := y.hc.written x h.1 hb.present
  obtain ⟨a,hh⟩ := KLaunch.Written.holds hw (q := ptr ℓ x + off) (k := n)
    (by omega) (by have := hb.bound; omega)
  rw [h.returns hr he ha ht hy hh]
  refine ⟨?_,?_⟩
  · rw [pow_mul]
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨A,hA,hlo,hhi,hs⟩ := hh
  refine ⟨A,hA,hlo,hhi,fun j hj => ?_⟩
  rw [hs j hj,show 256^n = 256^j * 256^(n-j) by rw [← pow_add,Nat.add_sub_of_le hj.le],
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (by
      exact Nat.pow_dvd_pow 256 (show 1 ≤ n-j by omega))]

theorem Correction.value (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hy : y.rs = runs y.t) {i bias : Nat} (h : Correction ℓ (HostRead y .bias) i bias) :
    Correction ℓ (fun o k b => b < 2^(8*k) ∧ ℓ.Holds (ptr ℓ .bias + o) k b) i bias := by
  cases h with
  | absent hn hd hb => exact .absent hn hd hb
  | bf16 hn ht' h hw hb => exact .bf16 hn ht' (h.value hr he ha ht hy) hw hb
  | f32 hn ht' h hb => exact .f32 hn ht' (h.value hr he ha ht hy) hb

#print axioms HostRead.returns
#print axioms HostRead.value
#print axioms Correction.value

end Lachesis.Router
