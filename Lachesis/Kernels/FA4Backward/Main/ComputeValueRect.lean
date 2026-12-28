import Kernels.FA4Backward.Main.ComputeValueCensus
import Kernels.FA4Backward.Main.ComputeValueProtect

/-! # All visited cells lie within the two granted rectangles -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {t : S.Thread}
  {p : Product t} {c r d i n k m : Nat} {slot : Option Nat} {pos : S.Thread → Nat → Nat}
  {op : AsyncOp}

theorem Kind.bound (a : Kind D t k p slot) (component : Component H e p.x slot d) :
    d < 512 := by
  have small : p.x.d + (if p.x.m = 128 then 64 else 128) ≤ 512 := by
    cases a <;> simp [Product.score,Product.kv,Product.dq,scoreMma,kvMma,dqMma] <;> omega
  rcases component with ⟨_,_,hi⟩|⟨_,_,o,eq,_,hi⟩
  · omega
  cases a <;> simp only [reduceCtorEq,Option.some.injEq] at eq <;> omega

theorem Label.bounds (a : Label D H pos e t c r d n op) : r < 128 ∧ d < 512 := by
  have group := Compute.group_bound t
  cases a with
  | multiply _ _ _ h _ _ row a => exact ⟨row,h.bound a⟩
  | read => unfold Compute.readCol at *; omega
  | store => unfold Compute.writeCol at *; omega
  | final => unfold Final.column at *; split_ifs at * <;> omega
  | query => omega

theorem GrantCells.opens (g : GrantCells D H pos c e) : Opens H e := by
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := g
  exact ⟨_,_,_,_,_,_,ev⟩

theorem FreeCells.closes (g : FreeCells D H pos c e) : Closes H e := by
  obtain ⟨_,_,_,_,_,_,ev⟩ := g
  exact ⟨_,_,_,_,_,_,ev⟩

private theorem rectangle {l : Place} (hit : l ∈ Alloc.cells c) : CellPlace l := by
  obtain ⟨r,_,j,_,rfl⟩ := Alloc.mem_cells.mp hit
  exact ⟨_,_,_,rfl⟩

theorem GrantCells.whole (g : GrantCells D H pos c e) : Whole H e := by
  obtain ⟨t,_,_,_,_,_,_,ev⟩ := g
  refine Tensor.whole (fp:=Alloc.cells (block t) ++ Alloc.cells (block t+1)) ?_
    (fun _ => by rw [In,fp_own ev]; rfl)
  intro l h
  exact (List.mem_append.mp h).elim rectangle rectangle

theorem FreeCells.whole (g : FreeCells D H pos c e) : Whole H e := by
  obtain ⟨t,_,_,_,_,_,ev⟩ := g
  exact Tensor.whole (fp:=Alloc.cells (block t)) (fun _ => rectangle)
    (fun _ => by rw [In,fp_own ev]; rfl)

theorem FreeCells.bounds (g : FreeCells D H pos c e)
    (hit : H.X.In e (some 1,.cell c r d)) : r < 128 ∧ d < 512 := by
  obtain ⟨t,_,_,_,_,_,ev⟩ := g
  obtain ⟨_,hr,_,hd,eq⟩ := Alloc.mem_cells.mp (own_hit hit ev)
  cases eq
  exact ⟨hr,hd⟩

theorem GrantCells.contains (g : GrantCells D H pos c e)
    (bounds : r < 128 ∧ d < 512) : H.X.In e (some 1,.cell c r d) := by
  obtain ⟨t,_,_,_,cta,_,_,ev⟩ := g
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,.cell c r d) :=
    inferInstance
  rw [In,fp_own ev,one.mem]
  change (some 1,.cell c r d) ∈ Alloc.cells (block t) ++ Alloc.cells (block t+1)
  rw [List.mem_append]
  rcases (show c=block t ∨ c=block t+1 from by omega) with h|h
  · exact .inl (Alloc.mem_cells.mpr ⟨r,bounds.1,d,bounds.2,by rw [h]⟩)
  exact .inr (Alloc.mem_cells.mpr ⟨r,bounds.1,d,bounds.2,by rw [h]⟩)

theorem grant_free_ne {f : H.E} (g : Opens H e) (z : Closes H f) : e ≠ f := by
  rintro rfl
  obtain ⟨_,_,_,_,_,_,a⟩ := g
  obtain ⟨_,_,_,_,_,_,b⟩ := z
  rw [a] at b
  cases b

private theorem rect_addr (c : Nat) (fp : List Place) :
    S.host.address (Alloc.cells c ++ fp) = some 0 := by
  cases eq : Alloc.cells c with
  | nil =>
    have hit : (some 1,.cell c 0 0) ∈ Alloc.cells c :=
      Alloc.mem_cells.mpr ⟨0,by decide,0,by decide,rfl⟩
    rw [eq] at hit
    cases hit
  | cons l ls =>
    obtain ⟨a,j,k,rfl⟩ := rectangle (show l ∈ Alloc.cells c by rw [eq]; exact .head _)
    exact Launches.address_own (S:=S) (o:=some 1) (l:=.cell a j k) nofun (ls ++ fp)

theorem GrantCells.touch (g : GrantCells D H pos c e)
    (hit : H.X.In e (some 1,.cell c r d)) : Touch H e (some 1,.cell c r d) := by
  refine ⟨hit,g.opens.facts.1,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,ev⟩ := g
    exact proxy_own ev
  obtain ⟨t,_,_,_,_,_,_,ev⟩ := g
  rw [Exec.address,ev]
  exact rect_addr (S:=S) (block t) (Alloc.cells (block t+1))

theorem FreeCells.touch (g : FreeCells D H pos c e)
    (hit : H.X.In e (some 1,.cell c r d)) : Touch H e (some 1,.cell c r d) := by
  refine ⟨hit,g.closes.facts.1,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,ev⟩ := g
    exact proxy_own ev
  obtain ⟨t,_,_,_,_,_,ev⟩ := g
  rw [Exec.address,ev]
  change S.host.address (Alloc.cells (block t)) = some 0
  simpa only [List.append_nil] using rect_addr (S:=S) (block t) []

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.GrantCells.touch
