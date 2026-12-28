import Kernels.FA4SplitContext.InputUnitGlobal
import Kernels.FA4SplitContext.InputThread
import Kernels.FA4SplitContext.W15Heap

/-! # The only pure read of a descriptor byte is the copy's map operand
A thread read at that byte is part of the exchange which edits a field.
The copy's source coordinates range only over the disjoint Q, K, V arrays. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Maps
open Front Flow Prepare Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {d e : H.E}
  {v : Val} {x : Buffer} {n col row h off i j k : Nat} {l : Location}
  {y : Access Location Empty .thread}

private theorem thread_write (src : Source c p t y)
    (ev : H.X.ev d = .own t (t,i) k (.acc y)) (hit : H.X.In d l)
    (hj : j<c.bytes .maps) (loc : AtByte f.ℓ (c.base .maps+j) l) : H.X.Writes d := by
  cases src with
  | @header x k v kind fit =>
    obtain ⟨u,hu,at_⟩ := W15.word_byte fit ev hit
    rw [Nat.add_assoc] at at_
    have eq := (loc.same H.contract hj (show 4*k+u<c.bytes x by omega) at_).1
    rw [←eq] at kind
    simp at kind
  | mapEdit => rw [Writes,acc?,ev];rfl
  | argument | sharedWord =>
    obtain ⟨_,_,rfl⟩ := loc
    rw [In,fp_own ev] at hit
    obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    cases eq
  | @control bytes op obj home =>
    obtain ⟨_,hl,rfl⟩ := loc
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap hl
    rw [In,fp_own ev] at hit
    obtain ⟨⟨κ,z⟩,mem,eq⟩ := List.mem_map.mp hit
    cases z <;> first | exact (home _ mem _ _ rfl).elim | cases eq

private theorem disjoint (box : Strip.Region c x n col row h off)
    (ev : H.X.ev d=.unit e ⟨Strip.sources c p.ℓ x n col row h,.read .weak (.feed .src) v⟩)
    (hit : H.X.In d l) (hj : j<c.bytes .maps)
    (loc : AtByte f.ℓ (c.base .maps+j) l) : False := by
  rw [In,fp_unit ev] at hit
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  obtain ⟨list,inside⟩ := List.mem_filter.mp hi
  obtain ⟨_,he,hy⟩ := Strip.mem.mp list
  obtain ⟨lo,high⟩ := box.bounds (i:=i) he hy (of_decide_eq_true inside)
  let q := Strip.src c x col row h i - c.base x
  have small : q+1≤c.bytes x := by unfold q;omega
  have names := H.heap_names (i:=1) (by simp [H.launches])
    (fun _ => bytesAt.heap (H.bytes x small))
  change AtByte _ _ ((ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte
    (some 1,arrayLoc c p.ℓ x q)) at loc
  have same : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte
      (some 1,arrayLoc c p.ℓ x q) = (none,arrayLoc c p.ℓ x q) := (List.cons.inj names).1
  rw [same] at loc
  obtain ⟨_,fit,at_⟩ := W15.belongs H small (l:=arrayLoc c p.ℓ x q) (.head _)
  have eq := (loc.same H.contract hj fit at_).1
  have kind := box.kind
  rw [←eq] at kind
  simp at kind

theorem read (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (C : Soft.Certified H) (K : Corr.Fix.Certified H) (all : ∀ t, H.Present t)
    (ht : t.1.val=1) (who : H.X.thOf d=some t) (rd : H.X.Reads d)
    (hit : H.X.In d l) (hj : j<c.bytes .maps) (loc : AtByte f.ℓ (c.base .maps+j) l) :
    H.X.Writes d ∨ (t.2.2.val/32=14 ∧ ∃ i e v, H.X.ev e=.own t (t,i) 0 (.issue .bulkMb) ∧
      H.X.ev d=.unit e ⟨workspace c p.ℓ t.2.1.val 0 128,
        .read .weak (.feed (.map (c.base .maps+128*t.2.1.val))) v⟩) := by
  by_cases hw : t.2.2.val/32=15
  · have impossible := (W15.reads F D G ht hw (all t) who hit hj loc).1
    simp at impossible
  cases ev : H.X.ev d with
  | init => simp [Exec.Reads,acc?,ev] at rd
  | unit e b =>
    have sp : H.X.space l=.global := by
      obtain ⟨_,_,rfl⟩ := loc
      rw [H.graph.space]; rfl
    have warp := Async.loader_step F ht ev who hit sp
    obtain ⟨src,i,iss⟩ := unit_source F D G R U ht ev who hit sp
    cases src with
    | data box => exact (disjoint box ev hit hj loc).elim
    | descriptor => exact .inr ⟨warp,i,e,_,iss,rfl⟩
  | own u q k a =>
    obtain rfl : u=t := by simpa [thOf,ev] using who
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    cases a <;> try simp [Exec.Reads,acc?,ev] at rd
    case acc y =>
      have less : u.2.2.val/32<15 := by have := (Tile.limits H ht).2; omega
      have site := thread F D G R C K ht less ev (by simpa [Exec.Reads,acc?,ev] using rd)
      exact .inl (thread_write site ev hit hj loc)

end Lachesis.FA4SplitContext.Tile.Input.Maps
#print axioms Lachesis.FA4SplitContext.Tile.Input.Maps.read
