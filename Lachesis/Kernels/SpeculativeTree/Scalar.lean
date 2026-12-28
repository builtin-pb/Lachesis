import Kernels.SpeculativeTree.Argument
import Kernels.SpeculativeTree.BufferInitial
import Kernels.SpeculativeTree.BufferElements

/-! # Scalar accesses to a tensor in the current call -/

namespace Lachesis.SpeculativeTree
open Front Flow
variable {S : Launches}

def wordRead (x : Batch) (t : S.Thread) (a : Tensor) (i : Nat) (v : Val) : Record :=
  ⟨[[.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width,
    .read .weak .ret v⟩]],[]⟩

def wordWrite (x : Batch) (t : S.Thread) (a : Tensor) (i v : Nat) : Record :=
  ⟨[[.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width,
    .write .weak v⟩]],[]⟩

namespace History
variable {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}
  (H : History S ds n calls) {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {line : Nat → Flow.Line} {N k j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {a : Tensor} {addr src : Src Reg} {i x v : Nat}


include H

theorem not_param (hi : i < ((calls (t.1.val/3))).length a) (y : Val) {p : Var} {o w : Nat} {z : Val} :
    wordRead (S:=S) (calls (t.1.val/3)) t a i y ≠ argumentRead (S:=S) t.1 p o w z := by
  have hp : 0 < a.width := by cases a <;> decide
  have bound : a.width*i < ((calls (t.1.val/3))).bytes a := Nat.mul_lt_mul_of_pos_left hi hp
  obtain ⟨l,_,_,_,_,hl⟩ := H.array_heap t.1 a
  intro h
  have he : arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a (a.width*i) a.width =
      paramBytes (S:=S) t.1 p o w := by
    simp only [wordRead,argumentRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
      Access.mk.injEq,Op.read.injEq,and_true,true_and] at h
    exact h.1
  have := congrArg (fun xs => xs[0]?) he
  cases w <;> simp [arrayBytes,paramBytes,hp] at this
  exact Loc.noConfusion ((hl _ bound).symm.trans this)

theorem store (P : T.Walk k j pc m b rs)
    (h : OfText (S.prog.env t) line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.st .weak (.sp .global) a.width addr [src]))
    (ha : opd 0 b addr = some (((calls (t.1.val/3))).addr a i)) (hi : i < ((calls (t.1.val/3))).length a)
    (hv : v < 256^a.width) (ok : opd 0 b src = some v) :
    T.Walk k (j+1) (pc+1) m b (rs ++ [(j,wordWrite (S:=S) (calls (t.1.val/3)) t a i v)]) := by
  have hs : vals 0 b [src] = some [v] := by simp [vals,ok]
  have step := P.put h hp hc ha hs (H.elements_word t a i hi)
  have hm : v % 2^(8*a.width) = v := by rw [pow_mul]; exact Nat.mod_eq_of_lt hv
  simpa only [writeVec,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,hm,wordWrite]
    using step

theorem load (P : T.Walk k j pc m b rs)
    (h : OfText (S.prog.env t) line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .global) a.width [x] addr))
    (ha : opd 0 b addr = some (((calls (t.1.val/3))).addr a i)) (hi : i < ((calls (t.1.val/3))).length a)
    (hv : v < 256^a.width)
    (ok : ∀ y, allow (wordRead (S:=S) (calls (t.1.val/3)) t a i y) ↔ y = .num v) :
    T.Walk k (j+1) (pc+1) m ((x,v)::b) (rs ++ [(j,wordRead (S:=S) (calls (t.1.val/3)) t a i (.num v))]) := by
  have mem := H.elements_word t a i hi
  have step (u : Told) (c : Pick) :
      Instr.step (S.prog.env t) (T.state j) u c (.ld .weak (.sp .global) a.width [x] addr) =
      some (wordRead (S:=S) (calls (t.1.val/3)) t a i (u.own 0),
        ((T.state j).set x ((u.own 0).loaded a.width (c.num 0))).adv) := by
    simp only [Instr.step,loadStep,P.here.kn.opd h ha,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  let u₀ := {Told.all with own := fun _ => Val.num v}
  have can : Can (S.prog.env t) (T.state j) (.ld .weak (.sp .global) a.width [x] addr) :=
    ⟨u₀,.all,_,_,step _ _⟩
  have l := P.here.fetch h hp hc
  have chosen : Follows (S := S) t.1 allow (T.recd j) := by
    apply T.prefer
    refine ⟨wordRead (S:=S) (calls (t.1.val/3)) t a i (.num v), ((T.state j).set x (Val.loaded a.width (.num v) 0)).adv,?_,?_⟩
    · unfold Valid
      rw [l]
      exact ⟨u₀,.all,step u₀ .all⟩
    · exact ⟨fun _ _ _ _ _ _ _ he => (H.not_param (t:=t) hi _ he).elim,
        by simp [wordRead,refused], (ok _).mpr rfl⟩
  obtain ⟨u,c,hs⟩ := T.took l can
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  have read := (ok _).mp (hr ▸ chosen.2.2)
  rw [read] at hr hz
  rw [Val.loaded,pow_mul,show (2:Nat)^8 = 256 by decide,Nat.mod_eq_of_lt hv] at hz
  exact ⟨P.path.act (P.live h hp) hr,by rw [hz]; exact (P.here.set _ _).next⟩

end History
end Lachesis.SpeculativeTree
