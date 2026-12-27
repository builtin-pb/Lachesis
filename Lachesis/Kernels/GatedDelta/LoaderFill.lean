import Kernels.GatedDelta.LoaderRing

/-! # One input issue, independent of the unrolling and peeling

The elected lane expects a 16 KiB tile and supplies it in two 8 KiB
copies. Every lane tests the return word and acquires the descriptor
on chunk zero. The script keeps the three election sites distinct. -/

namespace Lachesis.GatedDelta.Loader
open Front Flow

inductive Piece
  | first | second | single | last | pad
  deriving DecidableEq

inductive Port
  | key | query | value
  deriving DecidableEq

def Port.x : Port → Channel
  | .key => .key | .query => .query | .value => .value

def Port.map : Port → Fin 4
  | .key => 1 | .query => 0 | .value => 2

def Port.offset : Port → Nat
  | .key => 33792 | .query => 1024 | .value => 99328

def Port.dest (l : Port) (z u : Nat) :=
  l.offset + 16384 * (z % l.x.depth) + 8192*u

theorem Port.room (l : Port) (z u : Nat) (hu : u < 2) :
    l.dest z u + 8192 ≤ smBytes ∧ l.dest z u % 1024 = 0 := by
  cases l <;> simp only [dest,offset,x,Channel.depth,smBytes] <;> omega

/-- A waiting thread computes the return address in the first four
instructions. The following three elections choose who expects the
transfer and who issues its first and second halves. In the singleton
value case, all the stage updates separate the copies. -/
structure Sites where
  wait : Nat
  expectReg : Nat
  fst : Nat
  copyReg : Nat
  width : Nat
  gap : Nat := 0

def sites : Piece → Port → Sites
  | .first,  .key   => ⟨5501,6557,5521,6571,10,0⟩
  | .first,  .query => ⟨5541,6591,5560,6604,9,0⟩
  | .first,  .value => ⟨5578,6622,5598,6636,10,0⟩
  | .second, .key   => ⟨5618,6656,5634,6666,11,0⟩
  | .second, .query => ⟨5656,6688,5673,6699,10,0⟩
  | .second, .value => ⟨5693,6719,5710,6730,11,0⟩
  | .single, .key   => ⟨5743,6759,5757,6767,11,0⟩
  | .single, .query => ⟨5779,6789,5790,6794,11,0⟩
  | .single, .value => ⟨5812,6816,5827,6825,8,15⟩
  | .last,   .key   => ⟨5858,6850,5878,6863,11,0⟩
  | .last,   .query => ⟨5900,6885,5919,6897,10,0⟩
  | .last,   .value => ⟨5939,6917,5959,6930,11,0⟩
  | .pad,    .key   => ⟨5994,6960,6007,6967,10,0⟩
  | .pad,    .query => ⟨6027,6987,6038,6992,11,0⟩
  | .pad,    .value => ⟨6060,7014,6072,7020,12,0⟩

def Sites.pc (v : Sites) (u : Nat) := v.fst + (v.width+v.gap)*u
def Sites.reg (v : Sites) (u : Nat) := v.copyReg + (v.width-2+(v.gap/5)*3)*u

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree} {ops : List MbOp}

def acquire (t : Thread k) (l : Port) (j : Nat) (q : Tree) : Tree :=
  if j = 0 then Tree.fence (.tmapAcquire (work k t.1 l.map)) q else q

def expect (t : Thread k) (p : Piece) (l : Port) (z : Nat) (q : Tree) : Tree :=
  Tree.whenElected t ((sites p l).wait+4)
    (Tree.arrive t.1 (l.x.word false z) (z/l.x.depth) 0 q) q

def copy (t : Thread k) (p : Piece) (l : Port) (a f h j z u : Nat) (q : Tree) : Tree :=
  Tree.whenElected t ((sites p l).pc u)
    (.ask (Walk.loadBox k t.1 l.map f h (a+64*j) u (l.dest z u)
      (l.x.word false z) (z/l.x.depth)) fun _ _ => q) q

def fill (t : Thread k) (p : Piece) (l : Port) (a f h j z : Nat) (q : Tree) : Tree :=
  Tree.wait t.1 (l.x.word true z) (z/l.x.depth) <|
  expect t p l z <| acquire t l j <|
  copy t p l a f h j z 0 <| copy t p l a f h j z 1 q

def chunk (t : Thread k) (p : Piece) (a f h j z : Nat) (q : Tree) : Tree :=
  fill t p .key a f h j z <| fill t p .query a f h j z <| fill t p .value a f h j z q

theorem acquireProjects (l : Port) (j : Nat) (pr : Tree.Projects q ops) :
    Tree.Projects (acquire t l j q) ops := by
  unfold acquire
  split
  · exact Tree.Projects.silent rfl pr
  · exact pr

private theorem announced (p : Piece) (l : Port) (z : Nat) (hl : elected t)
    (pr : Tree.Projects q ops) :
    Tree.Projects (expect t p l z q) (.arrive (l.x.word false z) (z/l.x.depth) 0 :: ops) :=
  Tree.Projects.whenElected (fun _ => .ask (rest := ops) (fun _ _ _ => pr)) (fun he => (he hl).elim)

private theorem issued (p : Piece) (l : Port) (a f h j z u : Nat) (hl : elected t)
    (pr : Tree.Projects q ops) :
    Tree.Projects (copy t p l a f h j z u q)
      (.arrive (l.x.word false z) (z/l.x.depth) (u+1) :: ops) :=
  Tree.Projects.whenElected (fun _ => .ask (rest := ops) (fun _ _ _ => pr)) (fun he => (he hl).elim)

theorem fillProjects (p : Piece) (l : Port) (a f h j r i start : Nat)
    (pr : Tree.Projects q ops) :
    Tree.Projects (fill t p l a f h j (start+j) q)
      (((Protocol.fill (decide (elected t)) r j l.x).map fun m => m.op i start) ++ ops) := by
  have eq : l.x.turn i (start+j) 0 = (start+j)/l.x.depth := by cases l <;> rfl
  by_cases hl : elected t
  · simp only [Protocol.fill,decide_eq_true hl,↓reduceIte,List.cons_append,List.nil_append,
      List.map_cons,List.map_nil,Protocol.Tick.op,Protocol.wait,Protocol.post,Channel.take,
      Channel.give,eq,Nat.add_zero]
    exact .ask (fun _ _ _ => announced p l _ hl
      (acquireProjects l j (issued p l a f h j _ 0 hl (issued p l a f h j _ 1 hl pr))))
  · simp only [Protocol.fill,decide_eq_false hl,Bool.false_eq_true,↓reduceIte,List.cons_append,
      List.nil_append,List.map_cons,List.map_nil,Protocol.Tick.op,Protocol.wait,
      Channel.take,eq,Nat.add_zero]
    refine .ask (rest := ops) (fun _ _ _ => ?_)
    refine .whenElected (fun e => (hl e).elim) (fun _ => acquireProjects l j ?_)
    refine .whenElected (fun e => (hl e).elim) (fun _ => ?_)
    exact .whenElected (fun e => (hl e).elim) (fun _ => pr)

theorem chunkProjects (p : Piece) (a f h j i start : Nat)
    (pr : Tree.Projects q ops) :
    Tree.Projects (chunk t p a f h j (start+j) q)
      (((Protocol.load (decide (elected t)) j).map fun m => m.op i start) ++ ops) := by
  simp only [Protocol.load,List.map_append,List.append_assoc]
  apply fillProjects
  apply fillProjects
  exact fillProjects _ _ _ _ _ _ _ _ _ pr

end Lachesis.GatedDelta.Loader
