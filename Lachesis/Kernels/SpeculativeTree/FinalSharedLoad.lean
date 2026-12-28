import Kernels.SpeculativeTree.FinalShared
import Kernels.MoeDispatch.Combine.Read

/-! # A preferred scalar load of a shared word or the low half of an index -/

namespace Lachesis.SpeculativeTree.FinalShared
open Front Flow
variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {line : Nat → Flow.Line} {N k j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {addr src : Src Reg} {i x v a o : Nat} {name : String}

theorem allowed (t : S.Thread) (name : String) (o : Nat)
    (ok : allow (read (S:=S) t name o (.num v))) :
    Follows (S:=S) t.1 allow (read (S:=S) t name o (.num v)) := by
  refine ⟨?_,by simp [read,refused],ok⟩
  intro j p off n y _ _ he
  simp only [read,argumentRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Access.mk.injEq,Op.read.injEq,and_true,true_and] at he
  have := congrArg (fun xs => xs[0]?) he.1
  cases n <;> simp [bytes,AllReduce.sharedBytes,paramBytes] at this

theorem load (P : T.Walk k j pc m b rs)
    (h : OfText (S.prog.env t) line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .shared) 4 [x] addr))
    (ha : opd 0 b addr = some a)
    (mem : (S.prog.env t).elems (.sp .shared) 4 1 a = some [bytes t name o])
    (hv : v < 2^32) (ok : ∀ y, allow (read (S:=S) t name o y) ↔ y = .num v) :
    T.Walk k (j+1) (pc+1) m ((x,v)::b) (rs ++ [(j,read (S:=S) t name o (.num v))]) := by
  apply P.readKnown h hp hc ha mem _ hv
  intro y
  exact ⟨fun hy => (ok _).mp hy.2.2,fun he => he.symm ▸ allowed t name o ((ok _).mpr rfl)⟩

theorem store (P : T.Walk k j pc m b rs)
    (h : OfText (S.prog.env t) line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.st .weak (.sp .shared) 4 addr [src]))
    (ha : opd 0 b addr = some a)
    (mem : (S.prog.env t).elems (.sp .shared) 4 1 a = some [bytes t name o])
    (hv : v < 2^32) (ok : opd 0 b src = some v) :
    T.Walk k (j+1) (pc+1) m b (rs ++ [(j,write (S:=S) t name o v)]) := by
  have hs : vals 0 b [src] = some [v] := by simp [vals,ok]
  have step := P.put h hp hc ha hs mem
  have hm : v % 2^(8*4) = v := Nat.mod_eq_of_lt hv
  simpa only [writeVec,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,hm,write]
    using step

theorem metadata {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
    (P : T.Walk k j pc m b rs)
    (h : OfText (S.prog.env t) line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .global) 4 [x] addr))
    (ha : opd 0 b addr = some ((calls (t.1.val/3)).addr .metadata i))
    (hi : i < (calls (t.1.val/3)).length .metadata) (hv : v < 2^32)
    (ok : ∀ y, allow (Chunk.metaRead (S:=S) (calls (t.1.val/3)) t i y) ↔ y = .num v) :
    T.Walk k (j+1) (pc+1) m ((x,v)::b)
      (rs ++ [(j,Chunk.metaRead (S:=S) (calls (t.1.val/3)) t i (.num v))]) := by
  apply P.readKnown h hp hc ha (H.elements_metadata_low t i hi) _ hv
  intro y
  refine ⟨fun hy => (ok _).mp hy.2.2,fun he => ⟨?_,by simp [Dispatch.oneRead,refused],(ok _).mpr he⟩⟩
  intro u p off w z _ _ e
  simp only [Dispatch.oneRead,argumentRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Access.mk.injEq,Op.read.injEq,and_true,true_and] at e
  have := congrArg (fun xs => xs[0]?) e.1
  cases w <;> simp [arrayBytes,paramBytes] at this
  obtain ⟨l,_,_,_,_,hl⟩ := H.array_heap t.1 .metadata
  exact Loc.noConfusion ((hl _ (Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < 8))).symm.trans this)

end Lachesis.SpeculativeTree.FinalShared
