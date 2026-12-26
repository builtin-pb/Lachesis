import Kernels.Adam.Flow.Route
import Proofs.Kit.Value.Registers

/-!
# Computing register origins with lists of writes

As for the walk, use the Kit's tables through their list representation. Only the uncut scan is needed here.
-/

namespace Lachesis.Flow.Origin

abbrev Sources := List (Nat × Origin)

def readList (b : Sources) (i : Nat) : Src Nat → Origin
  | .reg d => (b.lookup d).getD (.source 0 (.reg d))
  | .imm n => .source 0 (.imm n)
  | a => .source i a

theorem read_bank (b : Sources) (i : Nat) : read (bank b) i = readList b i := by
  funext a
  cases a <;> simp [read, readList, bank_get]

private def record (i : Nat) (b : Sources) (ds : List Nat) : Sources :=
  ds.foldl (fun t d => (d,.source i (.reg d)) :: t) b

private theorem snapshots_bank (i : Nat) (b : Sources) (ds : List Nat) :
    snapshots i (bank b) ds = bank (record i b ds) :=
  Route.fold_bank (fun d => (d,Origin.source i (.reg d))) ds b

private def update (b : Sources) (p : Line × Nat) : Sources :=
  let i := p.2
  let z := p.1.2
  if p.1.1.isSome then record (i+1) b (Instr.dsts z)
  else
    match z with
    | .alu o d as => (d,.alu o (as.map (readList b i))) :: b
    | .approx g ftz d as => (d,.approx g ftz (as.map (readList b i))) :: b
    | .unpack w ds a => ds.zipIdx.foldl (fun t (d,j) => (d,.part (readList b i a) (j*w) w) :: t) b
    | .tcLd _ false ds .. => ds.zipIdx.foldl (fun t (d,j) => (d,.tensor i j) :: t) b
    | _ => record (i+1) b (Instr.dsts z)

private theorem advance_bank (b : Sources) (p : Line × Nat) :
    advance (fun _ => false) (bank b) p = bank (update b p) := by
  obtain ⟨⟨g,z⟩,i⟩ := p
  simp only [advance,update,Bool.or_false,read_bank]
  split
  · apply snapshots_bank
  cases z <;> try apply snapshots_bank
  case alu => rfl
  case approx => rfl
  case unpack w ds a =>
    exact Route.fold_bank (fun (p : Nat × Nat) => (p.1,Origin.part (readList b i a) (p.2*w) w)) ds.zipIdx b
  case tcLd sh f ds a o y =>
    cases f
    · exact Route.fold_bank (fun (p : Nat × Nat) => (p.1,Origin.tensor i p.2)) ds.zipIdx b
    · apply snapshots_bank

def sources (code : List Line) : Array Sources := (code.zipIdx.scanl update []).toArray

theorem tables_get (code : List Line) (k : Nat) :
    (tables (fun _ => false) code)[k]? = (sources code)[k]?.map bank := by
  have scan_eq (xs : List (Line × Nat)) (b : Sources) :
      xs.scanl (advance (fun _ => false)) (bank b) = (xs.scanl update b).map bank := by
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih => rw [List.scanl_cons,List.scanl_cons,advance_bank,List.map_cons,ih]
  simp only [tables,sources,List.getElem?_toArray,← List.getElem?_map,← scan_eq,bank]

end Lachesis.Flow.Origin
