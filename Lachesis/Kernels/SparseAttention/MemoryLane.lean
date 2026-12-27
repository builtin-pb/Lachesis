import Kernels.SparseAttention.MemoryMatrix
import Kernels.SparseAttention.SoftLoop
import Kernels.SparseAttention.OutputTraceSite

/-! # The four consuming warps

The cursor has independent ordinals for asynchronous issues and
ordinary data stores. In particular skipping a denominator load
cannot shift an output store to a different batch. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {t : Thread k}

def pvMark (i : Nat) := MbOp.wait (229464+8*(i%3)) (i/3+1)
def masksDone (t : Thread k) (i : Nat) := MbOp.arrive (229600+8*(i%3)) (i/3) t.2

def powerPos (t : Thread k) (i j a : Nat) : Cursor :=
  if j = 0 then ⟨some (masksDone t i),0,1+a,false⟩ else ⟨some (pvMark (i-1)),0,a,false⟩

def scaled (i u : Nat) : Cursor := ⟨some (pvMark (i-1)),u,4,true⟩

def outPos (t : Thread k) (i : Nat) (live : Bool) (a : Nat) : Cursor :=
  ⟨some (pvMark i),a*(live.toNat + Output.sends t),8*a,true⟩

def chunks (t : Thread k) (i : Nat) (live : Bool) (a v : Nat) : Cursor :=
  let z := outPos t i live a
  ⟨z.mark,z.issues+live.toNat,z.stores+v,true⟩

def Read (t : Thread k) (ls : List Loc) (x : Rec) :=
  ∃ pc a, Effect none x (.ask (Tree.tcRead t pc a ls (fun _ _ => True)) fun _ _ => .done)

inductive Lane (t : Thread k) (r I : Nat) : Cursor → Rec → Prop
  | score {x j b} (hj : j < tiles k r) (hb : b < 2)
      (ev : Read t ((List.range 32).map fun z => Loc.cell t.1 t.2 (400+32*b+z)) x) :
      Lane t r I (block (229576+8*((I+j)%3)) ((I+j)/3+1) b) x
  | prob {x j a} (hj : j < tiles k r) (ha : a < 4) (f : Nat → Nat)
      (ev : Effect none x (Tree.store 4
        ((List.range 4).map fun u => smBytesAt t.1 (Soft.prob t a+u*4) 4)
        ((List.range 4).map fun u => f (4*a+u)) .done)) :
      Lane t r I (powerPos t (I+j) j a) x
  | scaleIn {x j u} (hj : j < tiles k r) (pos : 0 < j) (hu : u < 8)
      (ev : Read t (Scale.cells t u) x) :
      Lane t r I (scaled (I+j) (2*u)) x
  | scaleOut {x j u} (hj : j < tiles k r) (pos : 0 < j) (hu : u < 8) (f : Nat → Nat)
      (ev : Effect none x (Tree.tcStore t (732+53*u) (tmemAt (Scale.address t u) 0 0)
        (Scale.cells t u) ((List.range 32).map (Scale.word f)) .done)) :
      Lane t r I (scaled (I+j) (2*u+1)) x
  | finalIn {x a} (ha : a < 4) (ev : Read t (Output.cells t a) x) :
      Lane t r I (outPos t (I+tiles k r-1) true a) x
  | finalOut {x a v} (ha : a < 4) (hv : v < 8) (live : Bool) (b : Nat) (f : Nat → Nat)
      (ev : Effect none x (.ask (Output.chunk t.1
        (Output.dest ((I+tiles k r-1)%3) t.2 a v) b f) fun _ _ => .done)) :
      Lane t r I (chunks t (I+tiles k r-1) live a v) x
  | send {x a} (ha : a < 4) (hw : wp t < 2) (chosen : elected t) (live : Bool)
      (ev : Effect none x (Tree.oStore k t.1 r ((I+tiles k r-1)%3)
        (Output.strip (wp t) a) .done)) :
      Lane t r I (chunks t (I+tiles k r-1) live a 8) x

def Consumed (runs : Thread k → List Rec) (t : Thread k) : Sites := fun s tick x =>
  wp t < 4 ∧ tick = none ∧ ∃ r p I, Visit k t.1 0 0 (tasks k runs t.1) r p I ∧ Lane t r I s x

namespace Checks
variable {P : Sites} {s : Cursor} {q : Tree} {c i pc a w x : Nat}

theorem tcRead {ls : List Loc} {next : Told → Pick → Tree}
    (site : ∀ x, Read t ls x → P s none x)
    (more : ∀ u v, Checks P s.issue (next u v)) :
    Checks P s (.ask (Tree.tcRead t pc a ls (fun _ _ => True)) next) := by
  refine emit rfl (fun _ ev => site _ ⟨pc,a,ev⟩) ?_ more
  rintro _ _ _ _ rfl
  rfl

theorem single {fp : List Loc} (safe : Clean fp) (more : Checks P s.store q) :
    Checks P s (Tree.store w [fp] [x] q) := by
  refine .step (.none rfl) ?_ ?_
  · rintro _ _ _ _ rfl
    exact .inl ⟨Stages.one safe,by simp,by simp⟩
  · rintro _ _ _ _ rfl
    exact more

theorem read4 {next : Told → Pick → Tree} (h : 229376 ≤ a)
    (more : ∀ u v, Checks P s (next u v)) :
    Checks P s (.ask (Tree.read [smBytesAt t.1 a 4] (fun _ _ => True)) next) := by
  refine read ?_ more
  intro fp hfp
  obtain rfl := List.mem_singleton.mp hfp
  exact Clean.shared fun _ _ => Safe.shared (by omega)

end Checks
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Checks.tcRead
