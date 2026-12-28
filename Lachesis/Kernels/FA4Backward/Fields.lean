import Kernels.FA4Backward.Parameters

/-! # Parameter loads, scalar and vector

All the parameter addresses in these kernels are literals. Check their
alignment in the decoded layout once. A vector load checks the alignment
of the entire group, then returns one register per element. -/

namespace Lachesis.Backward
open Front Flow Setup History

abbrev Place := Option Nat × Loc
abbrev Record := StepOut Place

namespace Fields

def range (v : Var) (o n : Nat) := (List.range n).map (fun j => Loc.byte v.name none (o+j))

structure Load where
  arg : Nat
  off : Nat
  width : Nat
  dst : Nat
  second : Option Nat := none

namespace Load

variable (p : Load)

def address := 2^18 * (p.arg+1) + p.off

def dsts := p.dst :: p.second.toList

def line : Flow.Line := (none,.ld .weak (.sp .param) p.width p.dsts (.imm p.address))

def matchesAt (d : KDecoded) : Bool :=
  match d.params[p.arg]? with
  | some v =>
    d.bytes (p.width * p.dsts.length) p.width p.address == some (range v p.off p.width) &&
    (!p.second.isSome ||
      d.bytes 1 p.width (p.address+p.width) == some (range v (p.off+p.width) p.width))
  | none => false

def write (k : KLaunch) (b : Regs) : Regs :=
  let b' := (p.dst,(k.arg p.arg).field p.off p.width) :: b
  match p.second with
  | none => b'
  | some y => (y,(k.arg p.arg).field (p.off+p.width) p.width) :: b'

end Load

variable {S : Launches} {t : S.Thread}

private theorem grab {al n a : Nat} {ls : List Loc}
    (hb : (job t).d.bytes al n a = some ls) :
    (S.prog.env t).bytes (.sp .param) al n a = some (ls.map (some t.1.val, ·)) := by
  rw [Launches.env_own, Rename.bytes]
  have h := ((job t).ℓ.kenv (job t).d (block t) (tid t)).bytes _ _ _ _ hb
  unfold Launches.late
  split <;> exact congrArg (Option.map (List.map (some t.1.val, ·))) h

private theorem single {e : Env Reg Place} {k x : Nat} {a : List Place}
    (ha : e.bytes (.sp .param) (k*1) k x = some a) :
    e.elems (.sp .param) k 1 x = some [a] := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at ha
  obtain ⟨u,hg,h⟩ := ha
  simp only [Env.elems,Option.bind_eq_bind,hg,Option.bind_some,show List.range 1 = [0] from rfl,
    List.mapM_cons,List.mapM_nil,Nat.zero_mul,Nat.add_zero,h,Option.pure_def]

private theorem double {e : Env Reg Place} {k x : Nat} {a b : List Place}
    (ha : e.bytes (.sp .param) (k*2) k x = some a)
    (hb : e.bytes (.sp .param) 1 k (x+k) = some b) :
    e.elems (.sp .param) k 2 x = some [a,b] := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at ha hb
  obtain ⟨u,hg,h⟩ := ha
  obtain ⟨_,_,h'⟩ := hb
  simp only [Env.elems,Option.bind_eq_bind,hg,Option.bind_some,show List.range 2 = [0,1] from rfl,
    List.mapM_cons,List.mapM_nil,Nat.zero_mul,Nat.one_mul,Nat.add_zero,h,h',Option.pure_def]

theorem elements {p : Load} (h : p.matchesAt (job t).d) :
    ∃ v, (job t).d.params[p.arg]? = some v ∧
      (S.prog.env t).elems (.sp .param) p.width p.dsts.length p.address =
        some (paramBytes t.1.val v p.off p.width ::
          if p.second.isSome then [paramBytes t.1.val v (p.off+p.width) p.width] else []) := by
  unfold Load.matchesAt at h
  split at h
  · rename_i v hv
    refine ⟨v,hv,?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have lo := grab h.1
    rcases p with ⟨j,o,w,x,_|y⟩
    · simp only [Load.dsts,Option.toList_none,List.length_cons,List.length_nil] at lo
      have := single lo
      simpa only [range,List.map_map,paramBytes] using! this
    · have high : (job t).d.bytes 1 w ((Load.mk j o w x (some y)).address+w) =
          some (range v (o+w) w) := by simpa using h.2
      have := double lo (grab high)
      simpa only [range,List.map_map,paramBytes] using! this
  cases h

end Fields
end Lachesis.Backward
