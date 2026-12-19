import Proofs.Kit.Barriers.Continue.Located
import Proofs.Kit.Barriers.Continue.Basic

/-!
# A checked site gives both a legal next step and any issued unit

The constants are justified by the same projection before the
instruction, including the case where the thread stops right there.
-/

namespace Lachesis.Flow.Barriers.Products
open Front Exec.Protocol

variable {x : Var} {d : KDecoded} {ℓ : KLaunch} {c t : Nat}
  {k : MmaKind} {dst a b i en : Src Nat} {o : Nat} {atmem : Option Nat} {s : State}
  {e : Env Nat Loc} {ns args : List Nat} {u : Mma} {rd : List (List Loc × AsyncOperand)} {ds : List Loc}

private theorem literal {dv av bv iv ev}
    (hd : s.val e dst = some dv) (ha : s.val e a = some av) (hb : s.val e b = some bv)
    (hi : s.val e i = some iv) (he : s.val e en = some ev) :
    e.mmaOf s k dst o a atmem b i [] none en = build k o atmem dv av bv iv (ev != 0) := by
  simp only [Env.mmaOf,build,hd,ha,hb,hi,he,Option.bind_eq_bind,Option.bind_some]
  simp only [TState.val,Option.bind_some]
  cases z : ev != 0 <;> rfl

theorem site (f : Footprints.Holds x d ℓ)
    (inputs : [dst,a,b,i,en].mapM (s.val (ℓ.env d c t)) = some ns)
    (values : [dst,a,b,i].mapM (s.val (ℓ.env d c t)) = some args)
    (test : allow x ℓ.arch (.mma k dst o a atmem b i [] none en) args) :
    ∃ u rd ds, (ℓ.env d c t).mmaOf s k dst o a atmem b i [] none en = some u ∧
      Located (ℓ.env d c t) u rd ds := by
  simp only [List.mapM_cons, List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at values
  obtain ⟨dv,hd,_,⟨av,ha,_,⟨bv,hb,_,⟨iv,hi,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := values
  simp only [List.mapM_cons, List.mapM_nil,hd,ha,hb,hi,Option.bind_eq_bind,Option.bind_some] at inputs
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at inputs
  obtain ⟨_,⟨_,⟨_,⟨_,⟨ev,he,_⟩,_⟩,_⟩,_⟩,_⟩ := inputs
  have both := List.all_eq_true.mp test (ev != 0) (by cases h : ev != 0 <;> simp)
  simp only [Option.any_eq_true] at both
  obtain ⟨u,eu,h⟩ := both
  obtain ⟨rd,ds,ok⟩ := locate (c := c) (t := t) f h (mmaOf_plain eu)
  exact ⟨u,rd,ds,(literal hd ha hb hi he).trans eu,ok⟩

theorem Located.step (h : Located e u rd ds) (single : e.pair = none)
    (hit : e.mmaOf s k dst o a atmem b i [] none en = some u) :
    Can e s (.mma k dst o a atmem b i [] none en) := by
  obtain ⟨ws,r,ok⟩ := mma_progress (vs := List.replicate rd.length (.num 0))
    single hit h.legal h.measured h.reads h.cells List.length_replicate
  exact ⟨_,r,s.adv,ok⟩

variable {Q : Type} [DecidableEq Q] {desc : Description Q}
  {g : Schedule Q LocalWord Nat} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {thread : Fin ℓ.nctas × Fin ℓ.nthreads} {fuel levels capacity arch : Nat}

theorem progress {remaining : Instr Nat → Bool} (test : audit desc fuel levels capacity arch d)
    (enough : capacity ≤ ℓ.dyn) (device : ℓ.arch = arch)
    (block : Blocks desc d ℓ v finish) (ready : desc.Evidence d g)
    (hr : (ℓ.prog d).Runs runs) (run : Run ((ℓ.prog d).env thread) ((ℓ.prog d).env thread).start (runs thread) s)
    (live : s.fault = false)
    (other : Operands.Needed (fun j => remaining j && (sources j).isNone) d ℓ thread s) :
    Operands.Needed remaining d ℓ thread s := by
  subst arch
  simp only [audit,Option.any_eq_true] at test
  obtain ⟨y,arr,covered⟩ := test
  intro guard z here on need ns read
  cases hv : sources z with
  | none => exact other here on (by simp [hv,need]) ns read
  | some _ =>
    obtain ⟨dom,ok⟩ := ready.supports (List.mem_of_getElem? here)
    unfold sources at hv
    split at hv
    · rename_i kind d0 o0 a0 am0 b0 i0 en0
      obtain ⟨_,values,h⟩ := (Watch.certified covered).atEnd block ready hr run live here on rfl
      cases kind with
      | tf32 | f8f6f4 | i8 | mxf8f6f4 | mxf4 | mxf4nvf4 => cases ok
      | f16 =>
        obtain ⟨_,_,_,eq,loc⟩ := site (c := thread.1) (t := thread.2) (dst := d0) (a := a0)
          (b := b0) (i := i0) (en := en0) (k := .f16) (o := o0) (atmem := am0)
          (Footprints.array_holds block.single arr enough) read values h
        exact loc.step (Warp.env_pair block.unpaired thread) eq
    contradiction

end Lachesis.Flow.Barriers.Products
