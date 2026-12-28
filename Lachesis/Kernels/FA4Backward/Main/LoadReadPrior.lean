import Kernels.FA4Backward.Main.LoadReadFeed
import Proofs.Kit.LemLast

/-! # A copy's value by ordering the relevant accesses

The argument is per byte. It asks about other writes only at the
location actually consumed. This handles disjoint fill and copy parts
and an overwrite of the same box in a later iteration.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {u : S.Thread}
    {i j n : Nat} {f : Tile.Plane} {r o w x : H.E} {y : Told} {l : Place}

theorem last_issue
    (rf : H.X.rf w l r) (read : ¬H.X.Writes r)
    (own : H.X.issueOf x = some o) (wr : H.X.Writes x) (loc : H.X.In x l)
    (prior : H.X.Cause x r)
    (other : ∀ z, H.X.Writes z → H.X.In z l → ¬H.X.IsInit z → H.X.issueOf z ≠ some o →
      H.X.Cause z x ∨ H.X.Cause r z) :
    H.X.issueOf w = some o := by
  obtain ⟨ww,_,hw,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have ne : x ≠ r := by rintro rfl; exact read wr
  have nx : ¬H.X.IsInit x := by
    rintro ⟨_,_,ev⟩
    rw [issueOf,ev] at own
    cases own
  by_contra diff
  by_cases init : H.X.IsInit w
  · exact H.ok.no_read_init rf init wr loc nx ne prior
  rcases other w ww hw init diff with earlier|later
  · have wx : w ≠ x := by rintro rfl; exact diff own
    exact H.ok.co_cycle (H.ok.co_of_cause_rf rf wr loc wx.symm ne prior)
      (H.ok.co_of_cause ww wr ⟨l,hw,loc⟩ wx earlier)
  exact H.ok.not_cause_rf rf later

/-- For one record, either the normal store or the extra zero fill
writes each byte of the swizzled box. The ordering premise sees
the actual complete-tx and only the particular write at that byte. -/
theorem FromTile.of_order (all : S.prog.Executes H.runs H.X)
    (atSite : (H.runs u)[n]? = some
      (Tile.record D u (f.load D u i j) (f.start j) f.barrier y))
    (read : ¬H.X.Writes r)
    (order : ∀ o sg x, H.X.ev o = .own u (u,n) 0 (.issue .bulkMb) →
      H.X.ev sg = .unit o (.signal (sharedBytes (block u) f.barrier 8)
        (.mb 0 (-(f.load D u i j).credit)) (y.unit 0 2)) →
      H.X.issueOf x = some o → H.X.Writes x → H.X.obj x = false →
      ∀ l, H.X.In x l → H.X.In r l →
        H.X.Cause x r ∧
        ∀ z, H.X.Writes z → H.X.In z l → ¬H.X.IsInit z → H.X.issueOf z ≠ some o →
          H.X.Cause z x ∨ H.X.Cause r z) :
    FromTile D H u f i j r := by
  let a := f.load D u i j
  let p := f.start j
  unfold Tile.record at atSite
  obtain ⟨o,rd,cp,sg,z,issue,_,ev,done,zero,_,_⟩ := tile_events all atSite
  refine ⟨n,y,o,atSite,issue,?_⟩
  intro w l rf mem
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone l := by
    obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp mem
    exact Launches.lone (by simp [FA4Causal.sm_eq])
  have part : ∃ x, H.X.issueOf x = some o ∧ H.X.Writes x ∧ H.X.obj x = false ∧
      H.X.In x l := by
    rcases (Tile.footprint (c:=D.c) (t:=u) (p:=p) (a:=a)).mpr mem with hit|hit
    · refine ⟨cp,by rw [issueOf,ev],by rw [Writes,acc?,ev]; rfl,
        obj_unit ev,?_⟩
      rw [In,fp_unit ev]
      exact lone.mem.mpr hit
    have ez := zero (List.ne_nil_of_mem hit)
    refine ⟨z,by rw [issueOf,ez],by rw [Writes,acc?,ez]; rfl,
      obj_unit ez,?_⟩
    rw [In,fp_unit ez]
    exact lone.mem.mpr hit
  obtain ⟨x,own,wr,obj,loc⟩ := part
  obtain ⟨prior,others⟩ := order _ _ _ issue done own wr obj l loc
    (H.ok.wf.rf_wf _ _ _ rf).2.2.2
  exact last_issue rf read own wr loc prior others

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.FromTile.of_order
