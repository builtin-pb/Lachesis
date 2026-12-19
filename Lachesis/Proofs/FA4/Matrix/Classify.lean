import Proofs.FA4.Matrix.Cell

/-!
# Inverting a Tensor Memory footprint
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {e i : E} {c row col : Nat}

private theorem no_shared_cell {t v : Nat} {tr : Bool} :
    Loc.cell c row col ∉ tileBytes t v tr := by
  simp [tileBytes,FA4.shared]

private theorem acc_cell (hp : Protocol.At f G t p 0 i)
    (hm : multiplyAt ℓ t (f.wins t) p) (hi : G.Issued e i (mmaIssue (product (keys ℓ) p)))
    (hl : Loc.cell c row col ∈ dest t.1 (product (keys ℓ) p))
    (ho : G.operand? e = none ∨ G.operand? e = some .acc ∧ (product (keys ℓ) p).accumulate = true) :
    Cell f G t i e c row col := by
  obtain ⟨u,z,a,hu,hz,hg,hj,rfl⟩ := hm.site
  rw [product_at hg hj] at hi hl ho
  let x := a.op (keys ℓ) u z
  have hd : x.d = baseCol a.isPV a.half := by
    unfold x Part.op baseCol
    split <;> rfl
  obtain ⟨hc,hr,hlo,hhi⟩ := cell_rectangle.mp hl
  subst c
  rw [hd] at hlo hhi
  obtain ⟨hc,hy,hh⟩ := (dest_interval hg).mp ⟨hlo,hhi⟩
  let b : Block ℓ t.1 := ⟨u,z,a.half,hu,hz,hg⟩
  refine ⟨hr,hc,b,hh,.inl ⟨a.j,?_⟩⟩
  rw [hy]
  refine ⟨⟨rfl,hm.2.1,hm.2.2.1⟩, hj, hp, ⟨x.feeds,?_⟩,?_⟩
  · have he : mmaIssue x = .mma (baseCol a.isPV a.half) (128,128) x.feeds := by
      rw [mmaIssue,hd]
      unfold x Part.op
      split <;> rfl
    rw [← he]
    exact hi
  · refine ho.imp_right fun ⟨hop,acc⟩ => ⟨hop,?_⟩
    unfold Part.op at acc
    split at acc
    · simp [pv] at acc
      change a.j ≠ 0 ∨ a.isPV = true ∧ z ≠ 0
      exact acc.elim (fun h => .inr ⟨by assumption,h⟩) .inl
    · exact .inl (by simpa [qk] using acc)

private theorem feed_cell (hp : Protocol.At f G t p 0 i)
    (hm : multiplyAt ℓ t (f.wins t) p) (hi : G.Issued e i (mmaIssue (product (keys ℓ) p)))
    (hl : Loc.cell c row col ∈ left t.1 (product (keys ℓ) p))
    (ho : G.operand? e = some (if (product (keys ℓ) p).aTmem then .tmem else .src)) :
    Cell f G t i e c row col := by
  obtain ⟨u,z,⟨y,g,j⟩,hu,hz,hg,hj,rfl⟩ := hm.site
  rw [product_at hg hj] at hi hl ho
  cases y with
  | false =>
    exact absurd hl no_shared_cell
  | true =>
    change Loc.cell c row col ∈ rectangle t.1 (64+128*g+8*j) 128 8 at hl
    obtain ⟨hc,hr,hlo,hhi⟩ := cell_rectangle.mp hl
    subst c
    change g < 2 at hg
    change j < 8 at hj
    have hy : output col = false := by simp [output]; omega
    refine ⟨hr,by omega,⟨u,z,g,hu,hz,hg⟩,?_, .inr (.inl ⟨hy,j,⟨rfl,hm.2.1,hm.2.2.1⟩,hj,hp,hi,ho,hlo,hhi⟩)⟩
    change g = half col
    unfold half
    omega

private theorem lane_cell (hp : Protocol.At f G t p 0 i)
    (hm : transferAt ℓ t p) (hi : G.Issued e i (laneIssue p.pc))
    {k : Nat} (hk : k < laneN p.pc)
    (hl : Loc.cell c row col = .cell t.1 (t.2.val%128) (laneCol t.2 p.pc+k))
    (ho : G.operand? e = if laneStore p.pc then none else some .tmem) :
    Cell f G t i e c row col := by
  obtain ⟨u,z,a,hu,hv,hpa,ha⟩ := hm.site
  obtain ⟨rfl,rfl,rfl⟩ := Loc.cell.inj hl
  have he : (Lane.ofPC 0 p.pc).op = a.op := by rw [← Lane.ofPC_op t.2,ha]
  have hw : laneStore p.pc = a.op.write := by
    unfold laneStore Lane.store
    rw [he]
    cases a.op <;> rfl
  rw [laneN,Lane.n,he] at hk
  rw [laneIssue,hw] at hi
  rw [hw] at ho
  obtain ⟨hc,hy,hh⟩ := (dest_interval hv.2.1).mp (Lane.interval hv hk)
  rw [laneCol,ha]
  refine ⟨Nat.mod_lt _ (by decide), hc,⟨u,z,a.half,hu,hv.1,hv.2.1⟩,hh,
    .inr (.inr ⟨a.j,a.op,hy.symm,rfl,rfl,hv,by rw [hpa] at hm; exact hm,?_,hi,ho,
      show a.col ≤ a.col+k ∧ a.col+k < a.col + a.n from ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩⟩)⟩
  rw [hpa] at hp
  exact hp

theorem Touch.cell (h : Touch f G t p i e) (hl : G.In e (.cell c row col)) : Cell f G t i e c row col := by
  obtain ⟨a,he,hb⟩ := h.2
  simp only [Exec.In,Exec.fp,he] at hl
  rcases hb with ⟨hm,hi,⟨fp,o,v,hfp,rfl⟩ | ⟨w,rfl⟩⟩ | ⟨hm,hi,j,hj,hb⟩
  · rcases reads_mem hfp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨ha,rfl,rfl⟩
    · exact feed_cell h.1 hm ⟨h.edge.2,hi⟩ hl (by simp [Exec.operand?,Exec.acc?,he,Op.operand?])
    · exact absurd hl no_shared_cell
    · exact acc_cell h.1 hm ⟨h.edge.2,hi⟩ hl (.inr ⟨by simp [Exec.operand?,Exec.acc?,he,Op.operand?],ha⟩)
  · exact acc_cell h.1 hm ⟨h.edge.2,hi⟩ hl (.inl (by simp [Exec.operand?,Exec.acc?,he,Op.operand?]))
  · split at hb <;> rename_i hs <;> obtain ⟨_,rfl⟩ := hb <;>
      exact lane_cell h.1 hm ⟨h.edge.2,hi⟩ hj (List.mem_singleton.mp hl)
        (by simp [Exec.operand?,Exec.acc?,he,Op.operand?,hs])

theorem Touch.cta (h : Touch f G t p i e) (hl : G.In e (.cell c row col)) : t.1.val = c := by
  obtain ⟨-,-,b,-,⟨_,hh⟩ | ⟨-,_,hh⟩ | ⟨_,_,-,hh⟩⟩ := h.cell hl
  · exact hh.engine.cta
  · exact hh.engine.cta
  · exact hh.cta

theorem Touch.active (h : Touch f G t p i e) : multiplyAt ℓ t (f.wins t) p ∨ transferAt ℓ t p := by
  obtain ⟨_,_,hm⟩ := h.2
  exact hm.imp And.left And.left

end Lachesis.FA4.Matrix
