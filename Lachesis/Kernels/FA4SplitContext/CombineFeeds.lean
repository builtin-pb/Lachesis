import Kernels.FA4SplitContext.CombineInitial
import Kernels.FA4SplitContext.CombinePublished
import Kernels.FA4SplitContext.PrepareShared

/-! # The exact bytes of the initial four groups

Resolve the kernel operands using the combine launch. Global operands
are named in its address space, shared operands in this block. No
predicate on the contents of any slot appears in this part of the walk.
-/

namespace Lachesis.FA4SplitContext
open Front Flow

namespace Combine

def localBytes {S : Launches} (t : S.Thread) (off n : Nat) :=
  (List.range n).map fun i =>
    (some t.1.val,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) (off+i))

def log_source (c : Call) (k : KLaunch) (b t start : Nat) :=
  let u := start+t%8
  source c k .logs (4*c.logIndex (c.q b+u%c.nq b) (u/c.nq b) (t/8)) 4

def vector_source (c : Call) (k : KLaunch) (r h t s : Nat) :=
  source c k .part (4*c.vector r h (4*(t%32)) s) 16

def stage {S : Launches} (t : S.Thread) (s : Nat) := localBytes t (ring s t.2.2.val) 16

def beginning {S : Launches} (c : Call) (k : KLaunch) (b d start : Nat) (t : S.Thread) :=
  let z := t.2.2.val
  let u := start+z/32
  let v := vector_source c k (c.q b+u%c.nq b) (u/c.nq b) z
  logs (z/8) d (log_source c k b z start) (localBytes t (4*slot z) 4) ::
    commit 185 :: first_groups d v (stage t)

theorem vector_span {c : Call} {r h s t : Nat}
    (hr : r < c.queries) (hh : h < 16) (hs : s < c.splits) :
    4*c.vector r h (4*(t%32)) s+16 ≤ c.bytes .part := by
  have bound := Call.vector_bound hr hh (show 4*(t%32)+3 < 128 by omega) hs
  rw [show 4*c.vector r h (4*(t%32)) s+16 = 4*c.vector r h (4*(t%32)+3) s+4 by
    unfold Call.vector; omega]
  exact bound

end Combine

namespace History
open Combine Prepare
variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {b d h r start : Nat} (ht : t.1.val = 2)
include H ht

theorem third : S.launches[t.1] = a :=
  Option.some.inj (calc
    some S.launches[t.1] = S.launches[t.1.val]? := (List.getElem?_eq_getElem t.1.isLt).symm
    _ = some a := by rw [ht,H.launches]; rfl)

theorem combine_thread : t.2.2.val < 256 ∧ S.launches[t.1].ℓ.dyn = 17536 := by
  have size : S.launches[t.1].ℓ.nthreads = 256 := by
    rw [H.third ht,KLaunch.nthreads,H.contract.combine.2.1]; rfl
  exact ⟨size ▸ t.2.2.isLt,by rw [H.third ht,H.contract.combine.2.2.1]⟩

theorem combine_word (x : Buffer) (align : Call.alignment x = 4)
    {j : Nat} (bound : 4*j+4 ≤ c.bytes x) :
    (S.prog.env t).bytes (.sp .global) 4 4 (c.base x+4*j) = some (source c p.ℓ x (4*j) 4) := by
  have hal : 4 ∣ c.base x := align ▸ (H.contract.arrays x).1
  have eq := (H.array_bytes x t (sp:=.sp .global) (.inr rfl) (n:=4) (off:=4*j)
    (by decide) (Nat.mod_eq_zero_of_dvd (dvd_add hal (dvd_mul_right _ _))) bound).1
  rwa [ht] at eq

theorem combine_vectors (hr : r < c.queries) (hh : h < 16)
    (hd : 1 ≤ d) (cap : d ≤ c.splits) :
    Vectors (S.prog.env t) c t.2.2.val 1024 d r h
      (vector_source c p.ℓ r h t.2.2.val) (stage t) := by
  obtain ⟨lane,dyn⟩ := H.combine_thread ht
  refine ⟨hd,cap.trans H.contract.splits_bounds.2,?_,?_,?_,?_⟩
  · intro s
    have := ring_bounds lane s
    omega
  · intro s hs
    exact vector_fit H.contract H.first_admits hr hh (hs.trans_le cap) (by omega)
  · intro s hs
    rw [row_base,vector_address]
    have hal : 16 ∣ c.base .part := (H.contract.arrays .part).1
    have eq := (H.array_bytes .part t (sp:=.sp .global) (.inr rfl)
      (n:=16) (off:=4*c.vector r h (4*(t.2.2.val%32)) s) (by decide)
      (Nat.mod_eq_zero_of_dvd (dvd_add hal (by unfold Call.vector; omega)))
      (vector_span hr hh (hs.trans_le cap))).1
    rwa [ht] at eq
  · intro s
    exact H.shared_bytes t (by decide) (ring_bounds lane s).2.2 (by decide)
      (by rw [dyn]; exact (ring_bounds lane s).2.1)

set_option maxHeartbeats 1100000 in
theorem prefill {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (hb : b < c.batch) (hd : 1 ≤ d) (cap : d ≤ c.splits)
    (span : start+7 < 16*c.nq b)
    (next : let u := start+t.2.2.val/32
      let h := u/c.nq b
      let r := c.q b+u%c.nq b
      h < 16 → r < c.queries →
      Walk (S.prog.env t) n 243 m (working c t.2.2.val 1024 r h) tail) :
    Walk (S.prog.env t) (n+73) 169 m (before_logs c b t.2.2.val 1024 d start)
      (beginning c p.ℓ b d start t ++ tail) := by
  obtain ⟨lane,dyn⟩ := H.combine_thread ht
  have slotBound := slot_lt lane
  simp only [beginning,List.cons_append]
  refine log_stage (n:=n+57) H.contract H.first_admits (H.combine_text ht) hb lane cap
    span (by decide) ?_ ?_ ?_
  · intro live
    let u := start+t.2.2.val%8
    have pos := (H.contract.nq_bounds hb).1
    have hh : u/c.nq b < 16 := (Nat.div_lt_iff_lt_mul pos).mpr (by unfold u; omega)
    have hr := H.contract.query_lt hb (Nat.mod_lt u pos)
    exact H.combine_word ht .logs rfl (Call.logIndex_bound hr hh (live.trans_le cap))
  · exact H.shared_bytes t (by decide) (by omega) (by decide) (by rw [dyn]; omega)
  refine vector_stage (n:=n+22) H.contract H.first_admits (H.combine_text ht) hb lane span
    (by decide) ?_
  intro u h r hh hr
  exact fill_groups (H.combine_text ht) (H.combine_vectors ht hr hh hd cap) (next hh hr)

end History
end Lachesis.FA4SplitContext
