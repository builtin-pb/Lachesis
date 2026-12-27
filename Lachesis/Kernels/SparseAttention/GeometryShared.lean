import Kernels.SparseAttention.GeometryProbability

/-! # Packed BF16 operands in the shared stages

The same reconstruction works for Q and K (two 64-row blocks) and
for V (256 output features). The provenance of each source byte is
separate from the unpacking. -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {rd wr u : E} {v : Val} {c m i j x y s b : Nat} {l : Loc} {fp : List Loc}

/-- The specified byte of the BF16 word comes from this read's writer
at the corresponding location. -/
def ByteOf (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E) (l : Loc) (x y : Nat) : Prop :=
  ∃ wr j N, X.rf wr l rd ∧ X.wv wr = .num N ∧ (X.fp wr)[j]? = some l ∧
    (Val.num N).part 8 j = (Val.num x).part 8 y

theorem ByteOf.of_order {N : Nat}
    (ha : X.Admitted) (read : X.ev rd = .unit u ⟨fp,.read .weak (.feed .src) v⟩)
    (inR : l ∈ fp) (writes : X.Writes wr) (ni : ¬X.IsInit wr)
    (value : X.wv wr = .num N) (pos : (X.fp wr)[j]? = some l)
    (part : (Val.num N).part 8 j = (Val.num x).part 8 y)
    (causal : X.Cause wr rd)
    (last : ∀ w, X.Writes w → X.In w l → ¬X.IsInit w → w ≠ wr →
      X.Cause w wr ∨ X.Cause rd w) :
    ByteOf X rd l x y := by
  have hr : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hn : ¬X.IsInit rd := by rintro ⟨_,_,eq⟩; rw [read] at eq; cases eq
  have ne : wr ≠ rd := by rintro rfl; rw [Exec.Writes,Exec.acc?,read] at writes; cases writes
  obtain ⟨p,edge⟩ := ha.wf.rf_total rd l hr (by rw [Exec.In,Exec.fp,read]; exact inR)
  have eq := LemLast.reads_last ha edge hn writes (List.mem_of_getElem? pos) ni ne causal
    (fun w h i n e _ => last w h i n e)
  rw [eq] at edge
  exact ⟨wr,j,N,edge,value,pos,part⟩

theorem shared16 {f : Nat → Nat → Nat → Nat} {W : Nat → Nat → Nat}
    (wf : X.WF) (space : X.space = d.V.spaceOf)
    (read : X.ev rd = .unit u ⟨rows16 c m f,.read .weak (.feed .src) v⟩)
    (src : ∀ r < m, ∀ z < 16, W r z < 2^16 ∧
      ∀ y < 2, ByteOf X rd (sm c (f r z y)) (W r z) y) :
    ∃ V, v = .num V ∧ ∀ r < m, ∀ z < 16, bits V (16*(16*r+z)) 16 = W r z := by
  obtain ⟨V,hV,sl⟩ := packed wf read (by
    intro a hit
    simp only [rows16,List.mem_flatMap,List.mem_map,List.mem_range] at hit
    obtain ⟨r,hr,z,hz,y,hy,rfl⟩ := hit
    obtain ⟨wr,_,N,edge,val,_⟩ := (src r hr z hz).2 y hy
    exact ⟨wr,N,edge,val⟩)
  refine ⟨V,hV,fun r hr z hz => word16_at (src r hr z hz).1 fun y hy => ?_⟩
  obtain ⟨wr,j,N,edge,val,pos,eq⟩ := (src r hr z hz).2 y hy
  have s := sl _ _ _ _ _ edge val (rows16_at (f := f) hr hz hy) pos
  rw [space] at s
  exact s.trans eq

end Lachesis.SparseAttention.Layout
