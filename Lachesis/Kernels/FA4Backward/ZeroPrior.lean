import Kernels.FA4Backward.GlobalOrder
import Kernels.FA4Backward.Covers

/-! # Clearing even on prefixes

A CTA clears a contiguous 64 KiB. Invert the byte number directly,
including padding. A main or conversion access needs only its own
start event to show that the clearing instruction has run. -/

namespace Lachesis.Backward
open Front Setup Exec

set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {l : Loc} {o : Nat}
  {e w : H.E}

namespace Pre

theorem picks_clear (D : Setup S) (size : o < D.c.bytes (.accum .q)) :
    ∃ t : S.Thread, Active D t ∧
      clear D t (o%65536/4096) + o%16/8*8 + o%8 = D.c.base (.accum .q) + o := by
  let k : Fin S.launches.length := ⟨0, by rw [D.ls]; simp⟩
  have pick : S.launches[k] = D.A :=
    Option.some.inj ((List.getElem?_eq_getElem k.isLt).symm.trans
      (show S.launches[0]? = some D.A by rw [D.ls]; rfl))
  have stride : D.c.stride (.accum .q) = 16384 * D.c.tiles := by
    have full := D.inv.sizes.full
    simp only [Call.stride,Call.padded,Call.tiles]
    omega
  have bytes : D.c.bytes (.accum .q) = S.launches[k].ℓ.nctas * 65536 := by
    simp only [Call.bytes,Call.plane,Call.groups,stride,pick,KLaunch.nctas,
      D.inv.pre.shape.1,PTX.vol]
    ring
  rw [bytes] at size
  have lane : o%4096/16 < S.launches[k].ℓ.nthreads := by
    simp only [pick,KLaunch.nthreads,D.inv.pre.shape.2.1,PTX.vol,Nat.mul_one]
    omega
  let t : S.Thread := ⟨k,⟨o/65536,by omega⟩,⟨_,lane⟩⟩
  refine ⟨t,⟨rfl⟩,?_⟩
  rw [clear_offset,show block t = o/65536 from rfl,show tid t = o%4096/16 from rfl]
  have a : o%65536%4096 = o%4096 := by omega
  have b : o%4096%16 = o%16 := by omega
  have c : o%16%8 = o%8 := by omega
  omega

theorem cleared_prior (D : Setup S) (ok : H.Sound)
    (start : Started H e) (later : (H.X.ctaOf e).1 ≠ 0)
    (size : o < D.c.bytes (.accum .q))
    (loc : D.A.ℓ.allocLoc 1 (D.c.base (.accum .q)+o) = some l) :
    ∃ z, H.Clear l z ∧ H.X.Cause z e ∧ z ≠ e := by
  obtain ⟨t,ht,offset⟩ := picks_clear D size
  have began := start
  obtain ⟨s,eq,_,_,has⟩ := start
  have lt : 0 < s.1.val := Nat.pos_of_ne_zero (eq ▸ later)
  obtain ⟨_,first,_⟩ := has (by
    rw [History.prerequisites D.inv D.ls]
    exact List.ne_nil_of_mem (List.mem_range.mpr lt))
  obtain ⟨_,_,_,exit⟩ := H.exited D (H.waits D.inv D.ls first ht.launch lt)
  obtain ⟨_,done⟩ := departed ok ht exit
  have hj : o%65536/4096 < 16 := by omega
  have hk : o%16/8 < 2 := by omega
  obtain ⟨i,hr⟩ := done.zero hj
  obtain ⟨z,he⟩ := H.covered_exit D exit i (zero_element hr hk)
  have clear := ht.zero_clear he ((ht.zero_bytes hj hk he).mpr
    ⟨o%8,by omega,by rw [offset]; exact loc⟩)
  have ct := H.clear_cta clear ⟨_,_,_,_,he⟩
  refine ⟨z,clear,began.after D clear.2.1 (by omega),?_⟩
  exact fun h => later (h ▸ ct)

end Pre

theorem Started.accum {d : Grad} (start : Started H e) (D : Setup S) (ok : H.Sound)
    (later : (H.X.ctaOf e).1 ≠ 0) (size : o < D.c.bytes (.accum d))
    (loc : D.A.ℓ.allocLoc 1 (D.c.base (.accum d)+o) = some l)
    (rf : H.X.rf w (none,l) e) (init : H.X.IsInit w) : H.X.wv w ≠ .leftover := by
  by_cases h : d = .q
  · subst d
    obtain ⟨z,clear,prior,ne⟩ := Pre.cleared_prior D ok start later size loc
    exact (H.ok.no_read_init rf init clear.1 clear.2.2.1 clear.2.1 ne prior).elim
  obtain ⟨z,v,ev⟩ := init
  have hit := (H.ok.wf.rf_wf _ _ _ rf).2.2.1
  simp only [In,fp,ev,List.mem_singleton] at hit
  subst z
  rw [wv,ev,H.graph.initial_value ev,D.inv.zero_byte D.ls D.adm h size loc]
  simp

end Lachesis.Backward
#print axioms Lachesis.Backward.Started.accum
