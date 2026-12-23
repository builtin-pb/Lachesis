import Proofs.Kit.Matrix.Operands
import Proofs.Kit.Matrix.Multiply
import Proofs.Exist.Cluster.Cells
import Proofs.Kit.Barriers.Continue.Basic

/-! # A multiply that spans a pair has a step

The step needs its descriptors in a form the model reads, a measured path, and for each side the bytes of its operands
and the cells of its result. Its words are whatever the path gives. -/
namespace Lachesis.Project.Defined
open Flow Front

variable {L : Type} {e : Env Nat L} {s : State} {k : MmaKind} {d a b i en : Src Nat} {o : Nat} {aT : Option Nat}
  {ms : List (Src Nat)} {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} {x : Mma} {ss : List (Side L)}

theorem multiplies (hs : e.sides = some ss) (hx : e.mmaOf s k d o a aT b i ms sc en = some x) (ok : x.ok ss.length)
    (path : (x.arith e.arch).isSome) (reads : ∀ h < ss.length, (e.mmaReads x ss h).isSome)
    (cells : ∀ h : Nat, ∀ c, ss[h]? = some c → (e.mmaCells x c.tm ss.length h).isSome) :
    Can e s (.mma k d o a aT b i ms sc en) := by
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp path
  let vs (h : Nat) : List Val := List.replicate ((e.mmaReads x ss h).getD []).length (.num 0)
  let ws (h : Nat) := (x.outs f (vs h) ss.length h).map (·.getD 0)
  let cs := (List.range ss.length).map fun h => (vs h,ws h)
  have units : (((List.range ss.length).zip cs).mapM fun ((h,vs,ws) : Nat × List Val × List Nat) => do
      let rs ← e.mmaReads x ss h
      let ds ← e.mmaCells x (← ss[h]?).tm ss.length h
      let es := x.outs f vs ss.length h
      guard (vs.length = rs.length ∧ ws.length = es.length ∧ ∀ p ∈ es.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2))
      pure ((rs.zip vs).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access L Nat .unit)) ++
        if ds.isEmpty then [] else [(⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩ : Access L Nat .unit)])).isSome := by
    apply mapM_isSome
    rintro ⟨h,v,w⟩ mem
    have lt : h < ss.length := List.mem_range.mp (List.of_mem_zip mem).1
    obtain ⟨rfl,rfl⟩ : v = vs h ∧ w = ws h := by
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨l,r⟩ := List.getElem?_zip_eq_some.mp hj
      have jl := (List.getElem?_eq_some_iff.mp l).1
      rw [List.getElem?_eq_getElem jl,List.getElem_range,Option.some.injEq] at l
      subst l
      simp only [cs,List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.some.injEq,Prod.mk.injEq] at r
      exact ⟨r.1.symm,r.2.symm⟩
    obtain ⟨rs,hr⟩ := Option.isSome_iff_exists.mp (reads h lt)
    have side := List.getElem?_eq_getElem lt
    obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp (cells h _ side)
    have fine : (vs h).length = rs.length ∧ (ws h).length = (x.outs f (vs h) ss.length h).length ∧
        ∀ p ∈ (x.outs f (vs h) ss.length h).zip (ws h), p.2 < 2 ^ 32 ∧ p.1.all (· == p.2) :=
      ⟨by simp [vs,hr],List.length_map _,Mma.words hf _ _ _⟩
    simp only [hr,side,hd,Option.bind_eq_bind,Option.bind_some,Option.pure_def,guard,ite_eq_left fine,Option.isSome_some]
  obtain ⟨us,hu⟩ := Option.isSome_iff_exists.mp units
  have size : (guard (x.ok ss.length = true ∧ cs.length = ss.length) : Option Unit) = some () :=
    (Option.guard_eq_some' _).mpr ⟨ok,by simp [cs]⟩
  refine Barriers.Operands.existsStep (c := cs) ?_
  simp only [Instr.step,hx,hs,size,hf,Option.bind_eq_bind,Option.bind_some]
  erw [hu]
  rfl

end Lachesis.Project.Defined
