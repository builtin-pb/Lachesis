import Kernels.SparseAttention.OutputCover
import Kernels.SparseAttention.OutputFinal

/-! # The source of every output byte in an async-group copy -/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {rd : E}
  {c s w j : Nat} {vs : Nat → Nat → Nat}

/-- For each vector store in this strip, the corresponding 16 reads-from
edges to the selected TMA read. Values are indexed by head and vector. -/
def Observed (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E)
    (c s w j : Nat) (vs : Nat → Nat → Nat) : Prop :=
  ∀ h < 64, ∀ v < 8, ∃ wr,
    X.fp wr = smBytesAt c (dest s (64*w+h) j v) 16 ∧ X.wv wr = .num (vs h v) ∧
    ∀ z < 16, X.rf wr (sm c (dest s (64*w+h) j v + z)) rd

private theorem Observed.byte (obs : Observed X rd c s w j vs)
    (hw : w < 2) (hj : j < 4) {p : Nat × Nat × Nat} (hp : p ∈ indices 64 64) :
    let l := sm c (Head.out.atShared s (strip w j) p)
    ∃ wr, X.rf wr l rd ∧ X.wv wr = .num (vs p.1 (p.2.1 / 8)) ∧
      (X.fp wr)[2*(p.2.1%8)+p.2.2]? = some l := by
  obtain ⟨h,x,y⟩ := p
  obtain ⟨hh,hx,hy⟩ : h < 64 ∧ x < 64 ∧ y < 2 := mem_indices.mp hp
  have atByte := byte_at (s := s) (l := 64*w+h) (v := x/8) (x := x%8)
    (by omega) hj (by omega) (by omega) hy
  rw [show (64*w+h)%64 = h by omega,show (64*w+h)/64 = w by omega,
    show 64*strip w j+8*(x/8)+x%8 = 64*strip w j+x by omega] at atByte
  obtain ⟨wr,fp,val,rf⟩ := obs h hh (x/8) (by omega)
  have nz : 2*(x%8)+y < 16 := by omega
  have edge := rf _ nz
  rw [atByte] at edge
  refine ⟨wr,edge,val,?_⟩
  dsimp only
  rw [fp,smBytesAt,List.getElem?_map,List.getElem?_range nz,Option.map_some,atByte]
  rfl

private theorem halve {v x y : Nat} (hy : y < 2) :
    (Val.num v).part 8 (2*x+y) = (Val.num (bits v (16*x) 16)).part 8 y := by
  simp only [Val.part,bits]
  rw [show 8*(2*x+y) = 16*x+8*y by omega,pow_add,← Nat.div_div_eq_div_mul]
  rcases (by omega : y = 0 ∨ y = 1) with rfl|rfl <;> congr 1 <;> omega

/-- A TMA read cannot return an object. Each addressed byte has a numeric
source, and its significance in the response is the map's list index. -/
theorem Observed.sent (obs : Observed X rd c s w j vs)
    (wf : X.WF) (space : X.space = d.V.spaceOf) (hw : w < 2) (hj : j < 4)
    (reads : X.Reads rd) (fp : X.fp rd = Head.out.bank c s (strip w j)) :
    ∃ N, X.rv rd = .num N ∧ ∀ (i : Nat) (p : Nat × Nat × Nat), (indices 64 64)[i]? = some p →
      (Val.num N).part 8 i =
        (Val.num (bits (vs p.1 (p.2.1/8)) (16*(p.2.1%8)) 16)).part 8 p.2.2 := by
  have h := wf.rv_wf rd reads
  rw [fp] at h
  rcases h with ⟨obj,a,l,ha,e⟩ | ⟨⟨N,hN,_⟩,parts⟩
  · have hl := (wf.rf_wf _ _ _ ha).2.2.2
    rw [Exec.In,fp,Head.bank] at hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    obtain ⟨wr,hr,hv,_⟩ := obs.byte hw hj hp
    rw [e,wf.rf_unique _ _ _ _ ha hr,hv] at obj
    cases obj
  refine ⟨N,hN,?_⟩
  intro i p hi
  have hp := List.mem_of_getElem? hi
  obtain ⟨wr,hr,hv,hj'⟩ := obs.byte hw hj hp
  have hn : (Head.out.bank c s (strip w j))[i]? =
      some (sm c (Head.out.atShared s (strip w j) p)) := by
    change (indices 64 64)[i]? = some p at hi
    rw [Head.bank,List.getElem?_map,show Head.out.width = 64 from rfl,hi]
    rfl
  have hh := (parts wr _ hr).2 i _ (bits (vs p.1 (p.2.1/8)) (8*(2*(p.2.1%8)+p.2.2)) 8)
    hn hj' (by rw [space,hv]; rfl)
  rw [space,hN] at hh
  rw [← halve (mem_indices.mp hp).2.2]
  exact hh

end Lachesis.SparseAttention.Output
