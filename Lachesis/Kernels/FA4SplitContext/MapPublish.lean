import Kernels.FA4SplitContext.CopyPlan

/-! # The release and acquire of the edited map, as in GatedDelta.TruthProxy

Here there is only one active visit to a slot. A copy need never
return the slot to a later editor. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Warp
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a}

/-- Two of a thread's events, neither of `tcgen05`. -/
theorem ordinary {a b : H.E} {i j p q : Nat} {x y} (ha : H.X.ev a = .own t (t, i) p x) (hb : H.X.ev b = .own t (t, j) q y) (h : i < j) (ta : H.X.tcgen05 a = false) (tb : H.X.tcgen05 b = false) :
    H.X.BasePath a b := (Exec.CausalPo.ordinary (H.po ha hb (.inl h)) ta tb).base

/-- What was done to a map before the release is before the read of the map by a copy issued after the acquire. -/
theorem edit_before {x q g s f : H.E} {i j n D : Nat} {o : AsyncOp} {v : Val} {ls : List Dispatch.Location} (gx : H.X.proxy x = .generic) (hq : H.X.ev q = .own t (t, i) 0 (.fence (.tmapRelease none))) (hg : H.X.ev g = .own t (t, j) 0 (.fence (.tmapAcquire D)))
    (hs : H.X.ev s = .own t (t, n) 0 (.issue o)) (tco : o.tcgen05 = false) (hf : H.X.ev f = .unit s ⟨ls, .read .weak (.feed (.map D)) v⟩) (same : H.X.address x = H.X.address f) (hij : i < j) (hjn : j < n) (path : H.X.BasePath x q) : x ≠ f ∧ H.X.Cause x f := by
  have tq : H.X.tcgen05 q = false := by simp [Exec.tcgen05, hq]
  have tg : H.X.tcgen05 g = false := by simp [Exec.tcgen05, hg]
  have ts : H.X.tcgen05 s = false := by simp [Exec.tcgen05, hs, tco]
  have pf : H.X.proxy f = .tensormap := by simp [Exec.proxy, hf, Op.operand?]
  have ne : x ≠ f := by rintro rfl; rw [gx] at pf; cases pf
  have edge : H.X.BasePath s f := Exec.IssueEdge.base ⟨by simp [Exec.obj, Exec.acc?, hf, Op.obj], by simp [Exec.issueOf, hf]⟩
  refine ⟨ne, .inl ⟨ne, .inr ⟨x, ⟨x, .refl, .refl⟩, .inl gx, .inr ⟨q, g, ⟨?_, ?_⟩, .inl ⟨same, path.along x⟩, (ordinary hq hg hij tq tg).along x, Exec.BasePath.along ((ordinary hg hs hjn tg ts).trans edge) x⟩⟩⟩⟩
  · simp only [Exec.originCta, hf, Exec.ctaOf_own hg, Exec.ctaOf_own hs]; simp
  · rw [hq, hg]
    refine ⟨by simp [Exec.deviceOf, Exec.launchAt, Exec.cluOf, Exec.ctaOf_own hg, Exec.ctaOf_own hq], by simp, by simp [Exec.operand?, Exec.acc?, hf, Op.operand?]⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.edit_before
