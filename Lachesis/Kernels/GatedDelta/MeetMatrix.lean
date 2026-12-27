import Kernels.GatedDelta.MeetTensor

/-! # Warp loads and stores of shared matrices

The supplier lanes offer row addresses. The meeting checks alignment
of every supplied row, including ones this lane does not read. The
record uses the cells of this lane only. It can therefore depend on
offers from other threads. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded}

def matrixWord (u : Told) (v : Pick) (j : Nat) : Nat :=
  let half := fun i => (u.own (2 + i)).loaded 2 (v.num i)
  cat 16 (half (2*j+1)) (half (2*j))

namespace Tree

def matrix (e : Env Nat Loc) (t : Thread k) (pc a : Nat) (tr : Bool) (n : Nat)
    (access : Told → List (List Loc) → List (Ev Loc)) (check : Told → Pick → Prop) : Action :=
  meeting t pc a false (e.matrixOk n)
    (fun u _ => ((e.matrixCells 2 tr n u.ins).map (access u)).toList)
    (fun u _ => (e.matrixCells 2 tr n u.ins).isSome) check

def matrixRead (e : Env Nat Loc) (t : Thread k) (pc a : Nat) (tr : Bool) (n : Nat)
    (check : Told → Pick → Prop) : Action :=
  matrix e t pc a tr n (fun u ls => ls.zipIdx.map fun (fp,j) =>
    .acc ⟨fp,.read .weak .ret (u.own (2+j))⟩) check

def matrixStore (e : Env Nat Loc) (t : Thread k) (pc a : Nat) (tr : Bool) (n : Nat)
    (xs : List Nat) (q : Tree) : Tree :=
  let ws := xs.flatMap fun w => (List.range 2).map fun h => bits w (16*h) 16
  .ask (matrix e t pc a tr n (fun _ ls => (ls.zip ws).map fun (fp,w) =>
    .acc ⟨fp,.write .weak w⟩) (fun _ _ => True)) fun _ _ => q

end Tree

namespace Walk
variable {t : Thread k} {pc m n : Nat} {b : Regs} {q : Tree}
  {tr : Bool} {src : Src Nat} {a : Nat}

theorem ldmatrix (h : Setup k d) {ds : List Nat} {check : Told → Pick → Prop}
    {next : Told → Pick → Tree} (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.ldmatrix tr ds src))
    (ha : opd 0 b src = some a) (hn : ds.length ∈ [1,2,4])
    (cont : ∀ u v, check u v → Walk (env k d t) n (pc+1) (m+1)
      ((ds.zipIdx.map fun r => (r.1,matrixWord u v r.2)).reverse ++ b) (next u v)) :
    Walk (env k d t) (n+1) pc m b
      (.ask (Tree.matrixRead (env k d t) t pc a tr ds.length check) next) := by
  refine meet h (after := fun s u v => ((env k d t).matrixCells 2 tr ds.length u.ins).map fun _ =>
    ds.zipIdx.foldl (fun z r => z.set r.1 (matrixWord u v r.2)) s) hp hc rfl ?_
      (fun _ _ _ => Option.isSome_map) ?_
  · intro s hs u v
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,guard,ite_eq_left hn,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases (env k d t).matrixCells 2 tr ds.length u.ins <;> rfl
  · intro s u v z hs haz good
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp haz
    have set := install (ds.zipIdx.map fun r => (r.1,matrixWord u v r.2)) hs
    rw [List.foldl_map] at set
    exact ⟨_,set,cont u v good⟩

theorem stmatrix (h : Setup k d) {args : List (Src Nat)} {xs : List Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.stmatrix 2 tr src args))
    (ha : opd 0 b src = some a) (hv : vals 0 b args = some xs)
    (hn : args.length ∈ [1,2,4]) (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b
      (Tree.matrixStore (env k d t) t pc a tr args.length xs q) := by
  refine meet h (after := fun s u _ => ((env k d t).matrixCells 2 tr args.length u.ins).map fun _ => s)
    hp hc rfl ?_ (fun _ _ _ => Option.isSome_map) ?_
  · intro s hs u v
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,hs.kn.opds (h.ofText t) hv,guard,ite_eq_left hn,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases (env k d t).matrixCells 2 tr args.length u.ins <;> rfl
  · intro s u v z hs haz _
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp haz
    exact ⟨_,hs,cont⟩

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.ldmatrix
#print axioms Lachesis.GatedDelta.Walk.stmatrix
