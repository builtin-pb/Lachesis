import Kernels.SparseAttention.MemoryUnit

/-! # Which operand of a unit touches a location -/

namespace Lachesis.SparseAttention.Memory.Piece
open Front

variable {l : Loc} {x : Option AsyncOperand} {b : Bool} {r : Rec}
    {as bs ds pad fs : List Loc} {k : KLaunch} {t : Thread k} {c s i j u z o n : Nat}
    {tick : Option MbOp} {v w : Val}

theorem tile (h : Piece (tileRec as ds (mb c o) pad n v w) l x b) :
    (l ∈ as ∧ x = some .src ∧ b = false) ∨
    (l ∈ ds ∧ x = none ∧ b = true) ∨ l ∈ mb c o ∨
    (l ∈ pad ∧ x = none ∧ b = true) := by
  unfold tileRec at h
  split at h <;> simp [Piece,Access.signal,Op.operand?,Op.writes] at h <;> aesop

theorem output (h : Piece (storeRec as ds v) l x b) :
    (l ∈ as ∧ x = some .src ∧ b = false) ∨
    (l ∈ ds ∧ x = none ∧ b = true) := by
  simp [Piece,storeRec,Op.operand?,Op.writes] at h
  aesop

theorem rotary (e : Effect tick r (Tree.rotaryCopy k c i j s .done)) (h : Piece r l x b) :
    (s < pool k ∧ (∃ y < 16, l = Box.hostAt k (Rotary.source k s i + y)) ∧
      x = some .src ∧ b = false) ∨
    (l ∈ smBytesAt c (Rotary.offset i j) 16 ∧ x = none ∧ b = true) := by
  obtain ⟨_,_,_,_,rfl⟩ := e
  split at h <;> simp [Piece,Op.operand?,Op.writes] at h <;> aesop

theorem copy (e : Effect tick r (Tree.cp c s i .done)) (h : Piece r l x b) :
    (l ∈ Layout.keys c s i ∧ x = some .src ∧ b = false) ∨
    (l ∈ rectangle c (Layout.qCol i) 128 8 ∧ x = none ∧ b = true) := by
  obtain ⟨_,_,_,_,rfl⟩ := e
  simp [Piece,Op.operand?,Op.writes] at h
  aesop

theorem product {m : Mma} {f p a}
    (h : Piece (Layout.record m f as bs ds p a) l x b) :
    (l ∈ as ∧ x = some (if m.aTmem then .tmem else .src) ∧ b = false) ∨
    (l ∈ bs ∧ x = some .src ∧ b = false) ∨
    (l ∈ ds ∧ x = some .acc ∧ b = false ∧ m.accumulate = true) ∨
    (l ∈ ds ∧ x = none ∧ b = true) := by
  obtain ⟨st,hs,y,hy,hit,ox,bw⟩ := h
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hy with read|write
  · obtain ⟨⟨⟨fp,op⟩,j⟩,hj,rfl⟩ := List.mem_map.mp read
    have hfp : (fp,op) ∈ inputFP m.aTmem m.accumulate as bs ds := List.fst_mem_of_mem_zipIdx hj
    rcases List.mem_cons.mp hfp with ha|hfp
    · cases ha; exact .inl ⟨hit,ox.symm,bw.symm⟩
    rcases List.mem_cons.mp hfp with hb|hfp
    · cases hb; exact .inr (.inl ⟨hit,ox.symm,bw.symm⟩)
    split at hfp
    · cases List.mem_singleton.mp hfp
      exact .inr (.inr (.inl ⟨hit,ox.symm,bw.symm,by assumption⟩))
    · contradiction
  · obtain rfl := List.mem_singleton.mp write
    exact .inr (.inr (.inr ⟨hit,ox.symm,bw.symm⟩))

theorem tcRead (e : Read t as r) (h : Piece r l x b) :
    l ∈ as ∧ x = some .tmem ∧ b = false := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := e
  obtain ⟨st,hs,y,hy,hit,ox,bw⟩ := h
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨loc,j⟩,hj,rfl⟩ := List.mem_map.mp hy
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨List.fst_mem_of_mem_zipIdx hj,ox.symm,bw.symm⟩

theorem tcStore {vs : List Nat} (e : Effect tick r (Tree.tcStore t i j as vs .done))
    (h : Piece r l x b) : l ∈ as ∧ x = none ∧ b = true := by
  obtain ⟨_,_,_,_,rfl⟩ := e
  obtain ⟨st,hs,y,hy,hit,ox,bw⟩ := h
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨loc,j⟩,hj,rfl⟩ := List.mem_map.mp hy
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨(List.of_mem_zip hj).1,ox.symm,bw.symm⟩

end Lachesis.SparseAttention.Memory.Piece
#print axioms Lachesis.SparseAttention.Memory.Piece.product
