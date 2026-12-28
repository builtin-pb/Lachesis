import Kernels.FA4Backward.Main.ReductionSource
import Proofs.Kit.LemLast

/-! # Recover the words of a bulk read by causal order

The order required for one word concerns only stores overlapping
the four-byte spill. Other stores in the same strip need not be
ordered against this store. The proof applies to shared storage reused
for a later strip. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {H : History S} {t : S.Thread}
  {c p k j n val : Nat} {v : Val} {o r w : H.E} {q : S.Thread × Nat}

theorem read_from
    (read : H.X.ev r = .unit o ⟨sharedBytes c p (4*k),.read .weak (.feed .src) v⟩)
    (hj : j < k)
    (spill : H.X.ev w = .own t q n (.acc
      ⟨sharedBytes c (p+4*j) 4,.write .weak val⟩))
    (before : H.X.Cause w r)
    (other : ∀ f, H.X.Writes f → ¬H.X.IsInit f → H.X.Overlap f w → f ≠ w →
      H.X.Cause f w ∨ H.X.Cause r f) :
    ∀ l ∈ sharedBytes c (p+4*j) 4, H.X.rf w l r := by
  have fw : H.X.fp w = sharedBytes c (p+4*j) 4 := by
    rw [fp_own spill]; exact shared_map S _ _ _
  have fr : H.X.fp r = sharedBytes c p (4*k) := by
    rw [fp_unit read]; exact shared_map S _ _ _
  have rd : H.X.Reads r := by rw [Exec.Reads,acc?,read]; rfl
  have wr : H.X.Writes w := by rw [Exec.Writes,acc?,spill]; rfl
  have ne : w ≠ r := by rintro rfl; rw [spill] at read; cases read
  intro l hl
  have hw : H.X.In w l := by rwa [In,fw]
  have hr : H.X.In r l := by
    obtain ⟨b,hb,eq⟩ := mem_sharedBytes.mp hl
    rw [In,fr]
    exact mem_sharedBytes.mpr ⟨4*j+b,by omega,by rwa [← Nat.add_assoc]⟩
  obtain ⟨s,rf⟩ := H.ok.wf.rf_total _ _ rd hr
  have eq := LemLast.reads_last H.ok rf rd.not_init wr hw (not_init_own spill) ne before
    (fun f hf hfl ninit diff _ => other f hf ninit ⟨l,hfl,hw⟩ diff)
  rwa [← eq]

theorem parts (D : Setup S)
    (read : H.X.ev r = .unit o ⟨sharedBytes c p (4*k),.read .weak (.feed .src) v⟩)
    (values : Nat → Nat)
    (stores : ∀ j < k, ∃ w t q n, H.X.ev w = .own t q n (.acc
        ⟨sharedBytes c (p+4*j) 4,.write .weak (values j)⟩) ∧
      values j < 2^32 ∧ H.X.Cause w r ∧
      ∀ f, H.X.Writes f → ¬H.X.IsInit f → H.X.Overlap f w → f ≠ w →
        H.X.Cause f w ∨ H.X.Cause r f) :
    ∀ j < k, v.part 32 j = some (values j) := by
  have ordinary : v.obj = false := by
    apply numeric read
    intro j hj
    obtain ⟨w,t,q,n,spill,_,prior,last⟩ := stores j hj
    exact ⟨w,values j,by rw [Exec.wv,acc?,spill]; rfl,read_from read hj spill prior last⟩
  intro j hj
  obtain ⟨w,t,q,n,spill,fit,prior,last⟩ := stores j hj
  exact source D read ordinary hj spill fit (read_from read hj spill prior last)

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.parts
