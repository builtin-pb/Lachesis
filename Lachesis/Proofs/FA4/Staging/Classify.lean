import Proofs.FA4.Staging.Window
import Proofs.Kit.Staging.Copy

/-! # Classifying payload accesses of staging records -/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {e j : E} {l : Loc} {u : Nat} {b : Batch ℓ}

variable {src dst fill : List Loc} {v : Val}

/-- All non-Tensor-Memory bytes read by a product belong to the Q or K/V hand-off at that product. -/
theorem of_matrix (h : Matrix.Touch f G t p j e) (hl : G.In e l)
    (hs : ∀ c r k, l ≠ .cell c r k) : Touch d f G e := by
  obtain ⟨hw,hw',i,z,a,fp,v,base,hi,hz,hg,hj,hp,hop,he,hb,hr⟩ := h.shared hl hs
  have hh : ∃ b : Batch ℓ, b.i = i ∧ b.used a z ∧ base = b.base := by
    rcases hb with ⟨hv,hb⟩ | hb
    · exact ⟨⟨i,0,.q a.half,hg,rfl⟩,rfl,.inl ⟨rfl,hv⟩,hb⟩
    · exact ⟨⟨i,z,.kv a.isPV,hz⟩,rfl,.inr ⟨rfl,rfl⟩,hb⟩
  obtain ⟨b,rfl,hu,rfl⟩ := hh
  subst p
  rw [Matrix.product_at hg hj] at hop
  exact .consume (b := b) (j := j) ⟨hi,hw,hw',hz,hg,hj,hu,⟨h.1,⟨h.edge.2,hop⟩,h.data⟩,
    by simpa only [InRange,Exec.In,Exec.fp,he] using hr,
    by simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes]⟩

theorem Source.idx_mem (s : Source) : s.idx ∈ [5,6,7] := by
  rcases s with _|(_|_) <;> simp [idx]

theorem input_read {idx : Nat} (hi : idx ∈ [5,6,7])
    (he : G.ev e = .unit j ⟨src,.read .weak (.feed .src) v⟩)
    (hs : ∀ l ∈ src, ∃ m ∈ mapAt ℓ d idx, ∃ n, Reaches m n ∧ ℓ.allocLoc 1 n = some l) :
    Input d G e := by
  refine ⟨⟨_,_,_,he⟩,?_⟩
  simpa only [Exec.In,Exec.fp,he] using
    (show ∀ l ∈ src, ∃ i ∈ [5,6,7], ∃ m ∈ mapAt ℓ d i, ∃ n, Reaches m n ∧ ℓ.allocLoc 1 n = some l
      from fun l hl => ⟨idx,hi,hs l hl⟩)

theorem fill_copy {rd : E} (hi : b.i < passes ℓ t.1) (hw : t.2.val/32 = 14) (hw' : f.wins t)
    (hu : u < 2) (hp : At f G t (b.load u) 0 j) (hop : G.asyncOp j = some .bulkMb)
    (he : G.ev e = .unit j ⟨dst,.copy rd⟩) (hr : Input d G rd)
    (hperm : (dst ++ fill).Perm ((List.range 16384).map fun k => shared t.1 (b.base+16384*u+k))) :
    Fill d f G t b u j e := by
  refine ⟨hi,hw,hw',hu,⟨hp,⟨by simp [Exec.issueOf,he],hop⟩,.copy he⟩,?_,
    by simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes], by simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads],
    .inr ⟨rd,hr,by simp [Exec.wv,Exec.acc?,he]⟩⟩
  intro l hl
  simp only [Exec.In,Exec.fp,he] at hl
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_append_left _ hl))
  rw [List.mem_range] at hn
  exact ⟨b.base+16384*u+n,by omega,by omega,rfl⟩

theorem fill_zero (hi : b.i < passes ℓ t.1) (hw : t.2.val/32 = 14) (hw' : f.wins t)
    (hu : u < 2) (hp : At f G t (b.load u) 0 j) (hop : G.asyncOp j = some .bulkMb)
    (he : G.ev e = .unit j ⟨fill,.write .weak 0⟩)
    (hperm : (dst ++ fill).Perm ((List.range 16384).map fun k => shared t.1 (b.base+16384*u+k))) :
    Fill d f G t b u j e := by
  refine ⟨hi,hw,hw',hu,⟨hp,⟨by simp [Exec.issueOf,he],hop⟩,.unit_write he⟩,?_,
    by simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes], by simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads],
    .inl ⟨0,by simp [Exec.wv,Exec.acc?,he]⟩⟩
  intro l hl
  simp only [Exec.In,Exec.fp,he] at hl
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_append_right _ hl))
  rw [List.mem_range] at hn
  exact ⟨b.base+16384*u+n,by omega,by omega,rfl⟩

end Lachesis.FA4.Staging
