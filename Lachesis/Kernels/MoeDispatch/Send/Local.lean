import Kernels.MoeDispatch.Send.Find
import Kernels.MoeDispatch.Send.Separate
import Kernels.MoeDispatch.Finish.Private

/-! # All accesses to dispatch shared memory

The scratch words are write only. Every pointer cell has one writer
and may be read repeatedly, including for a null destination. -/

namespace Lachesis.Dispatch.Send.Plan
open Front Exec
open AllReduce (sharedBytes)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u : Nat}
    (p : Plan P j r n z u)

inductive Local : Nat → Nat → Access Location Empty .thread → Prop where
  | scratchQ (hu : u < 8) :
      Local (p.mapStep+14) 0 ⟨sharedBytes t.1.val t.2.1.val scratchName (4*u) 4,
        .write .weak (p.a.lane.peer u%2^32)⟩
  | scratchY (hu : u < 8) :
      Local (p.mapStep+15) 0 ⟨sharedBytes t.1.val t.2.1.val scratchName (4*u+32) 4,
        .write .weak (p.a.lane.ticket u%2^32)⟩
  | publish {d} (hn : n ≠ 0) (hu : u < 8) (hd : d < 4) :
      Local (p.cellStep d) 0 ⟨sharedBytes t.1.val t.2.1.val destName (8*u+64*d) 8,
        .write .weak (p.cellValue d%2^64)⟩
  | read {d a} (hn : n ≠ 0) (hd : d < 4) (hv : Owns d u 0) (ha : a < 8) :
      Local (p.colStep a) 0 ⟨sharedBytes t.1.val t.2.1.val destName (8*a+64*d) 8,
        .read .weak .ret ((p.a.ptr a).told.own 0)⟩

variable {i k c off : Nat} {name : String} {op : Access Location Empty .thread}

private theorem singleton {a : Access Location Empty .thread}
    (h : AllReduce.Record.Has ⟨[[.acc a]],[]⟩ k (.acc op)) : k=0 ∧ op=a :=
  ⟨h.singleton.1,Ev.acc.inj h.singleton.2⟩

private theorem scalar_off {κ : Fin S.launches.length} {v : Var} {o b : Nat} {x : Val}
    (h : AllReduce.Record.Has (argumentRead (S:=S) κ v o b x) k (.acc op))
    (m : (some t.1.val,Loc.byte name (some (c,none)) off) ∈ op.fp) : False := by
  obtain ⟨_,rfl⟩ := singleton h
  simp [paramBytes] at m

private theorem rendezvous_off {v : Told} {m pc x : Nat}
    (h : AllReduce.Record.Has (ballot (S:=S) t m pc x v) k (.acc op))
    (l : (some t.1.val,Loc.byte name (some (c,none)) off) ∈ op.fp) : False := by
  obtain ⟨st,hs,hx⟩ := h.mem
  simp [ballot,rendezvous] at hs
  rcases hs with rfl|rfl <;> simp at hx <;> subst op <;> simp [History.meet] at l

private theorem barrier_off {v : Told} {m pc : Nat}
    (h : AllReduce.Record.Has (barrier (S:=S) t m pc v) k (.acc op))
    (l : (some t.1.val,Loc.byte name (some (c,none)) off) ∈ op.fp) : False := by
  obtain ⟨st,hs,hx⟩ := h.mem
  simp [barrier,rendezvous,barEvs] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> simp at hx <;> subst op <;>
    simp [History.meet,History.bar] at l

private theorem read_off {q a o b w : Nat} {v : Told}
    (h : AllReduce.Record.Has (readVec (heapVec q a o b w) .weak v) k (.acc op))
    (m : (some t.1.val,Loc.byte name (some (c,none)) off) ∈ op.fp) : False := by
  obtain ⟨st,hs,hx⟩ := h.mem
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨fp,i⟩,hi,eq⟩ := List.mem_map.mp hx
  obtain rfl := Ev.acc.inj eq
  have hf : fp ∈ heapVec q a o b w := List.fst_mem_of_mem_zipIdx hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  simp [heapBytes] at m

set_option maxHeartbeats 1000000 in
theorem classify {rc : Record} (v : p.Visit i rc) (h : AllReduce.Record.Has rc k (.acc op))
    (m : (some t.1.val,Loc.byte name (some (c,none)) off) ∈ op.fp) : p.Local i k op := by
  cases v with
  | start | grid => cases h.singleton.2
  | arg | param => exact (scalar_off h m).elim
  | pair =>
    obtain ⟨st,hs,hx⟩ := h.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at hx
    rcases hx with rfl|rfl <;> simp [paramBytes] at m
  | vote => exact (rendezvous_off h m).elim
  | ready | copied => exact (barrier_off h m).elim
  | get | id => exact (read_off h m).elim
  | add => obtain ⟨_,rfl⟩ := singleton h; simp [heapBytes] at m
  | q | y =>
    obtain ⟨st,hs,hx⟩ := h.mem
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,x⟩,hf,eq⟩ := List.mem_map.mp hx
    obtain rfl := Ev.acc.inj eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.of_mem_zip hf).1
    simp [heapBytes] at m
  | scratchQ _ hu =>
    obtain ⟨rfl,rfl⟩ := singleton h
    exact .scratchQ hu
  | scratchY _ hu =>
    obtain ⟨rfl,rfl⟩ := singleton h
    exact .scratchY hu
  | publish hn hu hd =>
    obtain ⟨rfl,rfl⟩ := singleton h
    exact .publish hn hu hd
  | dest hn hd hv ha =>
    obtain ⟨rfl,rfl⟩ := singleton h
    exact .read hn hd hv ha
  | put => exact H.scatter_away h m |>.elim
  | finish mem => exact (p.last.internal mem h m).elim

end Lachesis.Dispatch.Send.Plan
#print axioms Lachesis.Dispatch.Send.Plan.classify
