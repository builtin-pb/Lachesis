import Kernels.FA4SplitContext.MatrixLayout
import Proofs.Kit.Step

/-! # A multiply under an election guard

The single issuer records every input, including the optional accumulator.
The packed output is `Mma.outs` with the step's own arbitrary words at
the positions where the arithmetic has no prescribed result. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {pc n m x g : Nat} {r : Regs}
  {winner : Fin 32} {tail : List (Entry Location)}

def only (e : Env Reg Location) (winner : Fin 32) (entry : Entry Location) :=
  if winner = e.lane then [entry] else []

def op (tm acc : Bool) (col cols a b : Nat) : Mma :=
  { dtype := 1, atype := 1, btype := 1, transA := false, transB := tm, n := cols, m := 128,
    sat := false, kind := .f16, aTmem := tm, d := col, a, b, accumulate := acc, masks := [] }

def multiply (pc x : Nat) (z : Mma) (A B : List Location) : Entry Location where
  pc := pc
  shape _ out :=
    let D := cells x z.d z.n
    let inputs := inputFP z.aTmem z.accumulate A B D
    ∃ f, z.arith Env.b300 = some f ∧ ∃ (v : Nat → Val) (pick : Nat → Nat),
      let ws := (z.outs f ((List.range inputs.length).map v)).zipIdx.map
        fun (w,i) => w.getD (pick i) % 2^32
      out = ⟨[[.issue z.issue]],
        [inputs.zipIdx.map (fun ((fp,tag),j) => ⟨fp,.read .weak (.feed tag) (v j)⟩) ++
          [⟨D,.write .weak (ws.foldr (fun w c => w + 2^32*c) 0)⟩]]⟩

variable {tm acc : Bool} {col cols a b : Nat}

private theorem arith : ((op tm acc col cols a b).arith Env.b300).isSome := by
  have : ((op false false 0 64 0 0).arith Env.b300).isSome := by decide +kernel
  exact this

private theorem destination (d : Device e x) (bound : col+cols ≤ 512) :
    e.mmaCells (op tm acc col cols a b) = some (cells x col cols) := by
  rw [← d.tile _ _ bound]
  have enabled : ∀ l, (op tm acc col cols a b).on 0 l = true :=
    fun l => by simp [Mma.on,op]
  have id' : ∀ w : Option Location, w.bind some = w := fun w => by cases w <;> rfl
  have pairs : (op tm acc col cols a b).cells 1 0 =
      (List.range 128).flatMap fun r => (List.range cols).map fun n => (r,n) := by
    simp only [Mma.cells,enabled,List.filter_true,Nat.div_one]
    try rfl
  have span : ((List.range 128).flatMap fun r => (List.range cols).map (tmemAt col r)) =
      ((List.range 128).flatMap fun r => (List.range cols).map fun n => (r,n)).map
        fun p => tmemAt col p.1 p.2 := by simp only [List.map_flatMap,List.map_map]; rfl
  rw [Env.mmaCells,pairs,Env.span,span,List.mapM_map]
  simp only [Option.bind_eq_bind,id']
  try rfl

private theorem nonempty (positive : 0 < cols) : cells x col cols ≠ [] := by
  simpa only [ne_eq,cells,List.map_eq_nil_iff] using
    (show rectangle x col 128 cols ≠ [] from rectangle_nonempty (by decide) positive)

variable (text : OfText e forward.line 5309 0) (d : Device e x)
include text d in

set_option maxHeartbeats 1200000 in
theorem mma {rd ra rb ri en : Src Reg} {off : Option Nat} {A B : List Location}
    (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (some (g,true),.mma .f16 rd 0 ra off rb ri [] none en))
    (hg : r.lookup g = some (ind (winner = e.lane)))
    (hx : ∀ s, At (fun _ => True) s pc m r →
      e.mmaOf s .f16 rd 0 ra off rb ri [] none en = some (op tm acc col cols a b))
    (ok : (op tm acc col cols a b).ok)
    (pos : 0 < cols) (bound : col+cols ≤ 512)
    (ha : if tm then e.span a 128 8 = some A else shared_operand e .f16 a false 128 A)
    (hb : shared_operand e .f16 b tm cols B)
    (next : Walk e n (pc+1) m r tail) :
    Walk e (n+1) pc m r (only e winner (multiply pc x (op tm acc col cols a b) A B) ++ tail) := by
  unfold only
  by_cases h : winner = e.lane
  swap
  · rw [if_neg h,List.nil_append]
    exact Go.skip text hp line (fun s hs => by rw [hs.guard hg,ind_zero h]; rfl) next
  rw [if_pos h,List.singleton_append]
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp (arith (tm:=tm) (acc:=acc) (col:=col)
    (cols:=cols) (a:=a) (b:=b))
  have hf' : (op tm acc col cols a b).arith e.arch = some f := d.arch.symm ▸ hf
  have D := destination (tm:=tm) (acc:=acc) (a:=a) (b:=b) d bound
  have ne := nonempty (x:=x) (col:=col) pos
  have reads := mmaReads_at (as:=A) (bs:=B) (ds:=cells x col cols) (x:=op tm acc col cols a b) text.window rfl rfl
    (by simp only [lanes_all (x:=op tm acc col cols a b) rfl]; exact ha) hb D ne
  intro s hs
  have hl := hs.fetch text hp line
  have gd : Guard.eval e s (some (g,true)) = some true := by rw [hs.guard hg,ind_one h]; rfl
  have key := mmaStep_some d.single (hx s hs) ok hf' reads D
  have can : Can e s (.mma .f16 rd 0 ra off rb ri [] none en) := ⟨.all,.all,_,_,key _ _⟩
  refine .inr (.inr ⟨can.valid hl gd,fun out z valid _ => .inl ?_⟩)
  obtain ⟨u,v,step⟩ := took hl gd valid
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((key u v).symm.trans step))
  refine ⟨some (multiply pc x (op tm acc col cols a b) A B),tail,
    ⟨rfl,?_,trivial,rfl⟩,next _ hs.next⟩
  refine ⟨f,hf,u.unit 0,fun i => v.num (Nat.pair 0 i),?_⟩
  rw [if_neg (show ¬ (cells x col cols).isEmpty = true by simpa using ne)]
  try rfl

end Lachesis.FA4SplitContext.Tile.Matrix
