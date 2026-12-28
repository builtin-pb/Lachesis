import Kernels.FA4SplitContext.CScanSites
import Kernels.FA4SplitContext.CScanValue
import Kernels.FA4SplitContext.PrepareInput

/-! # The two arrays supplying request selection

The initial prefix words stay valid throughout the stream. A count
load observes publication by the scheduler. Even on a stopped run,
the latter obligation arises only if the reader has actually started.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Exec Prepare

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 2)
include H ht

theorem word_byte {b : Nat} {x : Buffer} {y : H.E} {q k v l}
    (bound : 4*b+4 ≤ c.bytes x)
    (ev : H.X.ev y = .own t q k
      (.acc ⟨Combine.source c p.ℓ x (4*b) 4,.read .weak .ret v⟩))
    (hit : H.X.In y l) :
    ∃ i < c.bytes x, AtByte f.ℓ (c.base x+i) l := by
  have fp : H.X.fp y = (arrayBytes c p.ℓ x (4*b) 4).map (none,·) := by
    rw [fp_own ev]
    exact H.heap_names (i:=2) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes x bound))
  rw [In,fp] at hit
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hit
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
  have small := List.mem_range.mp hj
  refine ⟨4*b+j,by omega,_,?_,rfl⟩
  simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc x (4*b+j) (by omega)

theorem inputs
    (clean : ∀ i < c.bytes .cuQ, ∀ l, AtByte f.ℓ (c.base .cuQ+i) l →
      ∀ w, H.X.Writes w → H.X.In w l → H.X.IsInit w)
    (store : ∀ i < c.bytes .counts, ∀ l, AtByte f.ℓ (c.base .counts+i) l →
      ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → H.X.IsThread w)
    (published : ∀ e, H.X.ev e = .own t (t,0) 0 (.asyncWait .start) →
      ∀ b < c.batch, Once f.ℓ H.X (0,0) (c.base .counts+4*b) 4 (c.count b)) :
    Inputs H t 11 := by
  constructor
  · rintro _ b hb pc i m r _ ⟨v,rfl⟩ vis
    obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
    have bound : 4*b+4 ≤ c.bytes .cuQ := by change 4*b+4 ≤ 4*(c.batch+1); omega
    have at_ : H.X.ev e = .own t (t,i) 0
        (.acc ⟨Combine.source c p.ℓ .cuQ (4*b) 4,.read .weak .ret v⟩) := ev
    have raw : H.X.ev e = .own t (t,i) 0
        (.acc ⟨(arrayBytes c p.ℓ .cuQ (4*b) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
      rw [ht]; exact at_
    have value := H.prefix_load (x:=.cuQ) (by simp) hb raw (by
      intro w l rf
      obtain ⟨wr,_,hw,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
      obtain ⟨j,hj,loc⟩ := word_byte H ht bound at_ hl
      exact clean j hj l loc w wr hw)
    rw [value]
    rfl
  · rintro _ b hb i m r _ ⟨v,rfl⟩ vis
    obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
    have bound : 4*b+4 ≤ c.bytes .counts := by change 4*b+4 ≤ 4*c.batch; omega
    obtain ⟨s,hs,_⟩ := H.started (by omega : 0 < t.1.val) ev (by simp)
    have value := H.count_value hb ev ht (published s hs b hb) (by
      intro l hit
      obtain ⟨j,hj,loc⟩ := word_byte H ht bound ev hit
      exact store j hj l loc)
    rw [value]
    rfl

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.inputs
