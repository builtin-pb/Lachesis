import Kernels.GatedDelta.TruthOutMap

/-! # A map in memory between the generic proxy and the copies that read it -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t u : Thread k}

/-- Two of a thread's events, neither of `tcgen05`. -/
theorem ord {a b : H.E} {i j p q : Nat} {x y} (ha : H.X.ev a = .own t (t, i) p x) (hb : H.X.ev b = .own t (t, j) q y) (h : i < j) (ta : H.X.tcgen05 a = false) (tb : H.X.tcgen05 b = false) :
    H.X.BasePath a b := (Exec.CausalPo.ordinary (H.po ha hb (.inl h)) ta tb).base

/-- What was done to a map before the release is before the read of the map by a copy issued after the acquire. -/
theorem edit_before {x q g s f : H.E} {i j n D : Nat} {o : AsyncOp} {v : Val} {ls : List Loc} (gx : H.X.proxy x = .generic) (hq : H.X.ev q = .own t (t, i) 0 (.fence (.tmapRelease none))) (hg : H.X.ev g = .own t (t, j) 0 (.fence (.tmapAcquire D)))
    (hs : H.X.ev s = .own t (t, n) 0 (.issue o)) (tco : o.tcgen05 = false) (hf : H.X.ev f = .unit s ⟨ls, .read .weak (.feed (.map D)) v⟩) (hij : i < j) (hjn : j < n) (path : H.X.BasePath x q) : x ≠ f ∧ H.X.Cause x f := by
  have tq : H.X.tcgen05 q = false := by simp [Exec.tcgen05, hq]
  have tg : H.X.tcgen05 g = false := by simp [Exec.tcgen05, hg]
  have ts : H.X.tcgen05 s = false := by simp [Exec.tcgen05, hs, tco]
  have pf : H.X.proxy f = .tensormap := by simp [Exec.proxy, hf, Op.operand?]
  have ne : x ≠ f := by rintro rfl; rw [gx] at pf; cases pf
  have edge : H.X.BasePath s f := Exec.IssueEdge.base ⟨by simp [Exec.obj, Exec.acc?, hf, Op.obj], by simp [Exec.issueOf, hf]⟩
  refine ⟨ne, .inl ⟨ne, .inr ⟨x, ⟨x, .refl, .refl⟩, .inl gx, .inr ⟨q, g, ⟨?_, ?_⟩, .inl ⟨by simp, path.along x⟩, (ord hq hg hij tq tg).along x, Exec.BasePath.along ((ord hg hs hjn tg ts).trans edge) x⟩⟩⟩⟩
  · simp only [Exec.originCta, hf, H.graph.own_cta hg, H.graph.own_cta hs]; simp
  · rw [hq, hg]
    refine ⟨by simp [Exec.deviceOf, Exec.launchAt, Exec.cluOf, H.graph.own_cta hg, H.graph.own_cta hq], by simp, by simp [Exec.operand?, Exec.acc?, hf, Op.operand?]⟩

/-- A copy's read of its map is before what comes after a wait for it. -/
theorem before_edit {x s c w f : H.E} {i j m D : Nat} {v : Val} {ls : List Loc} (gx : H.X.proxy x = .generic) (hs : H.X.ev s = .own t (t, i) 0 (.issue .bulkGroup)) (hf : H.X.ev f = .unit s ⟨ls, .read .weak (.feed (.map D)) v⟩)
    (hc : H.X.ev c = .own t (t, j) 0 (.commitGroup true)) (hw : H.X.ev w = .own t (t, m) 0 (.asyncWait (.group true 0))) (hij : i < j) (hjm : j < m) (path : H.X.BasePath w x) : H.X.Cause f x := by
  have pf : H.X.proxy f = .tensormap := by simp [Exec.proxy, hf, Op.operand?]
  have ne : f ≠ x := by rintro rfl; rw [gx] at pf; cases pf
  have is : H.X.issueOf f = some s := by simp [Exec.issueOf, hf]
  have op : H.X.asyncOp s = some .bulkGroup := by simp [Exec.asyncOp, hs]
  have done : H.X.CompletedBy f w := by
    refine ⟨by simp [Exec.obj, Exec.acc?, hf, Op.obj], .inr ⟨s, .bulkGroup, ⟨is, op⟩, ?_⟩⟩
    unfold Exec.TrackedByArm
    rw [hw]
    exact ⟨by simp, c, H.po hs hc (.inl hij), by simp [Exec.IsCommitGroup, hc], H.po hc hw (.inl hjm)⟩
  exact .inl ⟨ne, .inr ⟨w, done.reach, .inr (.inr (.inr ⟨⟨s, is, by simp [op, AsyncOp.bulk]⟩, done, .inl pf⟩)), .inl ⟨gx, .inl ⟨by simp, path.along f⟩⟩⟩⟩

end History
end Lachesis.GatedDelta
