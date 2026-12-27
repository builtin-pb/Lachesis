import Kernels.SparseAttention.GeometryDot

/-! # From packed reads and writes to the two chains of the claim -/

namespace Lachesis.SparseAttention.Layout

variable {h b j e s initial : Nat}

/-- One readback per packed instruction suffices. The induction variable counts
completed instructions, so the old accumulator for instruction zero is initial. -/
private theorem chain {a d z : Nat → Nat} {n : Nat}
    (steps : ∀ i < n+1, ∃ A B : Nat → Nat,
      (∀ y < 16, A y = a (16*i+y)) ∧ (∀ y < 16, B y = d (16*i+y)) ∧
      z i < 2^32 ∧ ∀ v, Numerics.dot wsKey Numerics.blackwell [] []
        ⟨(List.range wsKey.k).map A, Numerics.operand_length⟩
        ⟨(List.range wsKey.k).map B, Numerics.operand_length⟩
        (if i = 0 then initial else z (i-1)) = some v → z i = v) :
    Chain (n+1) a d initial (z n) := by
  refine ⟨fun i => if i = 0 then initial else z (i-1),rfl,by simp,fun i hi => ?_⟩
  obtain ⟨A,B,ha,hb,hw,hd⟩ := steps i (by omega)
  have eq {X Y : Nat → Nat} (h : ∀ y < 16, X y = Y y) :
      (⟨(List.range core.k).map X, Numerics.operand_length⟩ : {xs : List Nat // xs.length = core.k}) =
      ⟨(List.range core.k).map Y, Numerics.operand_length⟩ :=
    Subtype.ext (List.map_congr_left fun y hy => h y (List.mem_range.mp hy))
  rw [wsKey_eq,eq (Y := fun y => a (16*i+y)) ha,eq (Y := fun y => d (16*i+y)) hb] at hd
  simpa only [core,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using And.intro hw hd

/-- At score column j, the two 64-lane blocks use distinct query and key
features. The preceding result at this same logical element is the next C. -/
theorem qk_chain {q k z : Nat → Nat} (hh : h < 64) (hj : j < 64) (hb : b < 2)
    (reads : ∀ i < 18, ∃ (vs : List Val) (v : Pick) (A B C : Nat),
      vs[0]? = some (.num A) ∧ vs[1]? = some (.num B) ∧
      (i ≠ 0 → vs[2]? = some (.num C) ∧ bits C (32*(128*h+(j+64*b))) 32 = z (i-1)) ∧
      (∀ y < 16, bits A (16*(16*(h+64*b)+y)) 16 = q (feature b (16*i+y))) ∧
      (∀ y < 16, bits B (16*(16*(j+64*b)+y)) 16 = k (feature b (16*i+y))) ∧
      bits (written (qk s i) (Numerics.dot wsKey Numerics.blackwell) vs v) (32*(128*h+(j+64*b))) 32 = z i) :
    Chain 18 (q ∘ feature b) (k ∘ feature b) 0 (z 17) := by
  apply chain (n := 17)
  intro i hi
  obtain ⟨vs,v,A,B,C,ha,hb',hc,hq,hk,hz⟩ := reads i hi
  have hj' : j+64*b < 128 := by omega
  have ho := word (x := qk s i) (C := C) rfl rfl rfl qk_arith ha hb'
    (fun h => (hc (by simpa [qk] using h)).1) hh hj' v
  have ce : (if (qk s i).accumulate then bits C (32*((qk s i).n*h+(j+64*b))) 32 else 0) =
      (if i = 0 then 0 else z (i-1)) := by
    by_cases hi : i = 0
    · simp [hi,qk]
    · simp [qk,hi,(hc hi).2]
  have row := (qk_place (s := s) (i := i) (b := b) (h := h) hj).2
  have nm : (qk s i).n = 128 := rfl
  dsimp only at ho
  rw [ce,row,nm,hz] at ho
  exact ⟨_,_,hq,hk,ho⟩

/-- Each output feature takes four groups of positions. Only the first
product in the first tile skips its accumulator read. -/
theorem pv_chain {a d z : Nat → Nat} {start : Bool}
    (hh : h < 64) (_he : e < 512) (first : start = false → initial = 0)
    (reads : ∀ i < 4, ∃ (vs : List Val) (v : Pick) (A B C : Nat),
      vs[0]? = some (.num A) ∧ vs[1]? = some (.num B) ∧
      ((start || i != 0) = true → vs[2]? = some (.num C) ∧
        bits C (32*(256*h+e%256)) 32 = if i = 0 then initial else z (i-1)) ∧
      (∀ y < 16, bits A (16*(16*h+y)) 16 = a (16*i+y)) ∧
      (∀ y < 16, bits B (16*(16*(e%256)+y)) 16 = d (16*i+y)) ∧
      bits (written (pv s (e/256) i (start || i != 0)) (Numerics.dot wsKey Numerics.blackwell) vs v) (32*(256*h+e%256)) 32 = z i) :
    Chain 4 a d initial (z 3) := by
  apply chain (n := 3)
  intro i hi
  obtain ⟨vs,v,A,B,C,ha,hb,hc,hp,hv,hz⟩ := reads i hi
  let x := pv s (e/256) i (start || i != 0)
  have hj : e%256 < 256 := by omega
  have ho := word (x := x) (C := C) rfl rfl rfl pv_arith ha hb (fun h => (hc h).1) hh hj v
  have ce : (if x.accumulate then bits C (32*(x.n*h+e%256)) 32 else 0) =
      (if i = 0 then initial else z (i-1)) := by
    by_cases h : x.accumulate = true
    · rw [ite_eq_left h]; exact (hc h).2
    · rw [ite_eq_right h]
      simp [x,pv] at h
      rw [ite_eq_left h.2,first h.1]
  have row : x.aRow h (e%256) 1 = h := rfl
  have nm : x.n = 256 := rfl
  dsimp only at ho
  rw [ce,row,nm,hz] at ho
  exact ⟨_,_,hp,hv,ho⟩

end Lachesis.SparseAttention.Layout

#print axioms Lachesis.SparseAttention.Layout.qk_chain
#print axioms Lachesis.SparseAttention.Layout.pv_chain
