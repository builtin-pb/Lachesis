import Proofs.Kit.Barriers.Program.Slice

/-!
# Required register values at every step

Give the same backwards search every input as a root. A predicated
instruction may preserve the old destination. The eventual certificate
is the set of needed registers per PC. No search condition is trusted.
-/

namespace Lachesis.Flow.Barriers

namespace Operands

def reads (i : Instr Nat) :=
  match i with
  | .alu _ _ xs | .approx _ _ _ xs => xs
  | .unpack _ _ a | .mapa _ a (.imm 0) | .clcQuery _ a .. => [a]
  | .bra _ => []
  | .stmatrix _ a xs => a :: xs
  | .tryCancel a m true => [a,m]
  | .arrive _ .cluster _ a n k => [a,n,k]
  | _ => ((port i).map fun (p : Port) => p.inputs ++ p.data).getD []

def search (body : List Line) (fuel : Nat) :=
  let code := body.toArray
  let info : Array Uses := code.map fun x => { inputs := reads x.2, report := some fun _ _ => some [] }
  Program.backward (fun _ => false) code info fuel

def has (s : Live) : Src Nat → Bool
  | .reg d | .disp d .. => s.contains d
  | _ => true

def live (sites : Array Site) (pc : Nat) := (sites[pc]?.getD {}).live

def line (sites : Array Site) (n pc : Nat) (x : Line) :=
  let (g,i) := x
  let before := live sites pc
  g.all (fun (b : Nat × Bool) => before.contains b.1) && (reads i).all (has before) &&
    (Warp.succs pc g i).all fun q => q ≤ n &&
      (live sites q).toList.all (fun d => before.contains d || (g.isNone && (Warp.writesOf i).contains d))

def check (d : Front.KDecoded) (sites : Array Site) :=
  (live sites 0).toList.all (fun r => r < d.sregs.length) &&
    d.body.zipIdx.all fun (x,p) => line sites d.body.length p x

def tested (d : Front.KDecoded) (fuel : Nat) := (search d.body fuel).any (check d)

def Holds (sites : Array Site) (s : State) := ∀ r ∈ live sites s.pc, (s.regs r).isSome

def Available {L : Type} (e : Env Nat L) (s : State) (g : Guard Nat) (i : Instr Nat) :=
  (g.eval e s).isSome ∧ ((reads i).mapM (s.val e)).isSome

variable {sites : Array Site} {d : Front.KDecoded} {ℓ : Front.KLaunch}
  {s : State} {L : Type} {e : Env Nat L} {g : Guard Nat} {i : Instr Nat} {x : Src Nat}

private theorem value (present : Holds sites s) (hit : has (live sites s.pc) x) :
    (s.val e x).isSome := by
  cases x with
  | reg r => exact present r (by simpa [has] using hit)
  | disp r =>
    obtain ⟨n,h⟩ := Option.isSome_iff_exists.mp (present r (by simpa [has] using hit))
    simp [TState.val,h]
  | _ => rfl

private theorem all_values (present : Holds sites s) {xs : List (Src Nat)}
    (every : xs.all (has (live sites s.pc))) : (xs.mapM (s.val e)).isSome := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp every
    obtain ⟨_,ha⟩ := Option.isSome_iff_exists.mp (value (e := e) present h)
    obtain ⟨_,ht⟩ := Option.isSome_iff_exists.mp (ih hs)
    simp [List.mapM_cons,ha,ht]

theorem available {n : Nat} (ok : line sites n s.pc (g,i)) (present : Holds sites s) :
    Available e s g i := by
  simp only [line,Bool.and_eq_true] at ok
  obtain ⟨⟨guard,args⟩,_⟩ := ok
  refine ⟨?_,all_values present args⟩
  rcases g with _|⟨r,q⟩
  · rfl
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp (present r (by simpa using guard))
  simp [Guard.eval,TState.val,h]

theorem initial (ok : check d sites) (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    Holds sites ((ℓ.prog d).env t).start := by
  intro r hr
  have found : r ∈ (live sites 0).toList := by
    change r ∈ live sites 0 at hr
    simpa using hr
  have le : r < d.sregs.length := of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ found)
  simp [Env.start,Front.KLaunch.prog,Front.KLaunch.env,Front.threadEnv,List.getElem?_eq_getElem le]

end Operands
end Lachesis.Flow.Barriers
