import Kernels.SparseAttention.Geometry
import Proofs.Kit.LemLast

/-! # A Tensor Memory load fed by a packed product
Each load accesses a single cell. Its significance in the producer
follows the instruction's logical destination footprint.
-/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {rd wr u i : E} {v : Val}
  {c l col idx N : Nat}

theorem cell_load (wf : X.WF) (space : X.space = d.V.spaceOf)
    (read : X.ev rd = .unit u ⟨[.cell c l col],.read .weak (.feed .tmem) v⟩)
    (value : X.wv wr = .num N) (pos : (X.fp wr)[idx]? = some (.cell c l col))
    (edge : X.rf wr (.cell c l col) rd) (choice : Nat) :
    v.loaded 4 choice = bits N (32*idx) 32 := by
  have fp : X.fp rd = [.cell c l col] := by rw [Exec.fp,read]
  have hv : X.rv rd = v := by rw [Exec.rv,Exec.acc?,read]; rfl
  have h := wf.rv_wf rd (wf.rf_wf _ _ _ edge).2.1
  rw [fp,hv] at h
  rcases h with ⟨obj,x,a,hx,he⟩ | ⟨⟨n,hn,_⟩,sl⟩
  · have ha := (wf.rf_wf _ _ _ hx).2.2.2
    rw [Exec.In,fp,List.mem_singleton] at ha
    subst a
    rw [he,wf.rf_unique _ _ _ _ hx edge,value] at obj
    cases obj
  · have h := (sl wr _ edge).2 0 idx (bits N (32*idx) 32) rfl pos (by rw [value,space]; rfl)
    rw [space,hn] at h
    rw [hn]
    change some (bits n 0 32) = some (bits N (32*idx) 32) at h
    simpa only [Val.loaded,bits,pow_zero,Nat.div_one] using Option.some.inj h

/-- A product's destination is also written by the very unit whose
accumulator is being read. That write cannot feed the read, by the
two dependency edges and No Thin Air. -/
theorem unit_source {a x w : E} {op : AsyncOperand} {fp : List Loc} {loc : Loc}
    (ha : X.Admitted) (read : X.ev rd = .unit a ⟨fp,.read .weak (.feed op) v⟩)
    (edge : X.rf x loc rd) (hn : ¬X.IsInit rd)
    (hw : X.Writes w) (hit : X.In w loc) (hi : ¬X.IsInit w)
    (ne : w ≠ rd) (causal : X.Cause w rd)
    (last : ∀ y, X.Writes y → X.In y loc → ¬X.IsInit y → y ≠ w → ¬X.SameUnit rd y →
      X.Cause y w ∨ X.Cause rd y) : x = w := by
  by_contra neq
  have hf := ha.wf.rf_wf _ _ _ edge
  by_cases init : X.IsInit x
  · exact ha.no_read_init edge init hw hit hi ne causal
  have sep : ¬X.SameUnit rd x := by
    intro same
    have nr : ¬X.Writes rd := by rw [Exec.Writes,Exec.acc?,read]; nofun
    exact ha.time.2 _ _ _ edge (.single (.inr (.inl ⟨same,nr,hf.1⟩)))
  rcases last x hf.1 hf.2.2.1 init neq sep with pred | next
  · exact ha.co_cycle (ha.co_of_cause_rf edge hw hit (Ne.symm neq) ne causal)
      (ha.co_of_cause hf.1 hw ⟨loc,hf.2.2.1,hit⟩ neq pred)
  · exact ha.not_cause_rf edge next

theorem cell_from {ls : List Loc} (ha : X.Admitted) (space : X.space = d.V.spaceOf)
    (read : X.ev rd = .unit u ⟨[.cell c l col],.read .weak (.feed .tmem) v⟩)
    (write : X.ev wr = .unit i ⟨ls,.write .weak N⟩)
    (pos : ls[idx]? = some (.cell c l col)) (causal : X.Cause wr rd)
    (last : ∀ y, X.Writes y → X.In y (.cell c l col) → ¬X.IsInit y → y ≠ wr → ¬X.SameUnit rd y →
      X.Cause y wr ∨ X.Cause rd y) (choice : Nat) :
    v.loaded 4 choice = bits N (32*idx) 32 := by
  have reads : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have writes : X.Writes wr := by rw [Exec.Writes,Exec.acc?,write]; rfl
  have hn : ¬X.IsInit rd := by rintro ⟨_,_,h⟩; rw [read] at h; cases h
  have hi : ¬X.IsInit wr := by rintro ⟨_,_,h⟩; rw [write] at h; cases h
  have ne : wr ≠ rd := by rintro rfl; rw [write] at read; cases read
  have hp : (X.fp wr)[idx]? = some (.cell c l col) := by rw [Exec.fp,write]; exact pos
  have value : X.wv wr = .num N := by rw [Exec.wv,Exec.acc?,write]
  have hit : X.In rd (.cell c l col) := by
    rw [Exec.In,Exec.fp,read]; exact .head _
  obtain ⟨x,edge⟩ := ha.wf.rf_total _ _ reads hit
  have eq := unit_source ha read edge hn writes (List.mem_of_getElem? hp) hi ne causal last
  rw [eq] at edge
  exact cell_load ha.wf space read value hp edge choice

theorem qk_source {x : Nat} (hl : l < 128) (hx : x < 64) :
    (dst c 400 128)[128*(l%64)+(x+64*(l/64))]? = some (.cell c l (400+x)) := by
  rw [dst_at (by omega) (by omega)]
  congr 2 <;> omega

theorem pv_source {e : Nat} (own : e/128%2 = l/64)
    (place : 128*(e/256)+e%128 = col) :
    (dst c (128*(e/256)) 256)[256*(l%64)+e%256]? = some (.cell c l col) := by
  rw [dst_at (by omega) (by omega)]
  congr 2 <;> omega

end Lachesis.SparseAttention.Layout
