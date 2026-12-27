import Kernels.SparseAttention.GeometryFeed

/-! # Reassembling a numeric operand from ordered writes

The actual read is one packed value. Its bytes or cells may be
supplied by different writes. -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {rd u : E} {op : AsyncOperand} {v : Val} {fp : List Loc} {l : Loc} {c a n j word : Nat}

theorem packed (wf : X.WF) (read : X.ev rd = .unit u ⟨fp,.read .weak (.feed op) v⟩)
    (covered : ∀ l ∈ fp, ∃ wr N, X.rf wr l rd ∧ X.wv wr = .num N) :
    ∃ V, v = .num V ∧ ∀ wr l i j N, X.rf wr l rd → X.wv wr = .num N →
      fp[i]? = some l → (X.fp wr)[j]? = some l →
      (Val.num V).part (X.space l).bits i = (Val.num N).part (X.space l).bits j := by
  have hr : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hv : X.rv rd = v := by rw [Exec.rv,Exec.acc?,read]; rfl
  have hf : X.fp rd = fp := by rw [Exec.fp,read]
  have h := wf.rv_wf rd hr
  rw [hf,hv] at h
  rcases h with ⟨obj,x,l,hx,he⟩ | ⟨⟨V,rfl,_⟩,sl⟩
  · have hit := (wf.rf_wf _ _ _ hx).2.2.2
    rw [Exec.In,hf] at hit
    obtain ⟨wr,N,edge,val⟩ := covered l hit
    rw [he,wf.rf_unique _ _ _ _ hx edge,val] at obj
    cases obj
  · refine ⟨V,rfl,fun wr l i j N edge val hi hj => ?_⟩
    exact (sl wr l edge).2 i j _ hi hj (by rw [val]; rfl)

theorem Supplied.edge (sup : Supplied X rd l fp j word) (ha : X.Admitted)
    {ls : List Loc} (read : X.ev rd = .unit u ⟨ls,.read .weak (.feed op) v⟩)
    (hit : l ∈ ls) (pos : fp[j]? = some l) :
    ∃ wr N, X.rf wr l rd ∧ X.wv wr = .num N ∧
      (X.fp wr)[j]? = some l ∧ bits N (32*j) 32 = word := by
  obtain ⟨wr,_,N,write,eq,causal,last⟩ := sup
  have reads : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have writes : X.Writes wr := by rw [Exec.Writes,Exec.acc?,write]; rfl
  have hn : ¬X.IsInit rd := by rintro ⟨_,_,h⟩; rw [read] at h; cases h
  have hi : ¬X.IsInit wr := by rintro ⟨_,_,h⟩; rw [write] at h; cases h
  have ne : wr ≠ rd := by rintro rfl; rw [write] at read; cases read
  have hp : (X.fp wr)[j]? = some l := by rw [Exec.fp,write]; exact pos
  have val : X.wv wr = .num N := by rw [Exec.wv,Exec.acc?,write]
  have inR : X.In rd l := by rw [Exec.In,Exec.fp,read]; exact hit
  obtain ⟨x,edge⟩ := ha.wf.rf_total _ _ reads inR
  have wx := unit_source ha read edge hn writes (List.mem_of_getElem? hp) hi ne causal last
  rw [wx] at edge
  exact ⟨wr,N,edge,val,hp,eq⟩

/-- Every accumulator cell has either the preceding product's value or
the rescaled one written by the lane that owns it. -/
theorem accumulator {old : Nat → Nat → Nat}
    (ha : X.Admitted) (space : X.space = d.V.spaceOf)
    (read : X.ev rd = .unit u ⟨dst c a n,.read .weak (.feed .acc) v⟩)
    (supply : ∀ h < 64, ∀ z < n,
      let l := Loc.cell c (h+64*(z/(n/2))) (a+z%(n/2))
      Supplied X rd l (dst c a n) (n*h+z) (old h z) ∨ Supplied X rd l [l] 0 (old h z)) :
    ∃ V, v = .num V ∧ ∀ h < 64, ∀ z < n, bits V (32*(n*h+z)) 32 = old h z := by
  have source (h : Nat) (hh : h < 64) (z : Nat) (hz : z < n) :
      let l := Loc.cell c (h+64*(z/(n/2))) (a+z%(n/2))
      ∃ j wr N, X.rf wr l rd ∧ X.wv wr = .num N ∧
        (X.fp wr)[j]? = some l ∧ bits N (32*j) 32 = old h z := by
    have pos := dst_at (c := c) (a := a) hh hz
    rcases supply h hh z hz with s|s
    · exact ⟨_,s.edge ha read (List.mem_of_getElem? pos) pos⟩
    · exact ⟨_,s.edge ha read (List.mem_of_getElem? pos) rfl⟩
  obtain ⟨V,hV,sl⟩ := packed ha.wf read (by
    intro l hl
    simp only [dst,List.mem_flatMap,List.mem_map,List.mem_range] at hl
    obtain ⟨h,hh,z,hz,rfl⟩ := hl
    obtain ⟨_,wr,N,edge,val,_⟩ := source h hh z hz
    exact ⟨wr,N,edge,val⟩)
  refine ⟨V,hV,fun h hh z hz => ?_⟩
  obtain ⟨j,wr,N,edge,val,pos,eq⟩ := source h hh z hz
  have s := sl _ _ _ _ _ edge val (dst_at hh hz) pos
  rw [space] at s
  exact (Option.some.inj s).trans eq

end Lachesis.SparseAttention.Layout
