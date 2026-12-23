import Proofs.FA4.Invariance.Execution

/-!
# Reading an approximation at its decoded address

Cut register origins at approximate instructions. A use then names the
register immediately after the actual instruction. Take the first site matching the
operation and operand origin. Check that site and that the consumer
actually reads its result. A failed search returns the segment length,
which cannot pass the producer check.
-/

namespace Lachesis.FA4.Out.Exact

open Lachesis.Flow Lachesis.Front
open Lachesis.Flow.Origin (result tables Refines)

def pin (cs : List Flow.Line) (cut : Nat → Bool) (j : Nat) : Bool :=
  cut j || match cs[j]? with
    | some (_, .approx ..) => true
    | _ => false

def producer (cs : List Flow.Line) (t : Array Origin.Table) (op : Float.Fn) (a : Origin) (j : Nat) : Bool :=
  match cs[j]?, t[j]? with
  | some (none,.approx op' true _ [s]), some b => op' == op && Origin.read b j s == a
  | _,_ => false

def site (cs : List Flow.Line) (t : Array Origin.Table) (op : Float.Fn) (a : Origin) : Nat :=
  let js := cs.zipIdx.filterMap fun (l,j) => match l.2 with
    | .approx .. => some j
    | _ => none
  (js.find? (producer cs t op a)).getD cs.length

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {φ : Nat → List Nat → Nat}
  {i j start n : Nat} {cs : List Flow.Line} {cut : Nat → Bool} {op : Float.Fn} {a : Origin}

theorem observe (fixed : FixedApprox φ x) (seg : Origin.Segment x i cs)
    (pc : ∀ k < cs.length, (x.st (i+k)).pc = start+k)
    (check : producer cs (tables cut cs) op a j) (arg : Refines x i a {n}) :
    Refines x i (result cs j) {φ (start+j) [n]} ∧ Float.Holds op true [n] (φ (start+j) [n]) := by
  unfold producer at check
  split at check
  · rename_i op' dst s b hl hb
    have hj := (List.getElem?_eq_some_iff.mp hl).1
    obtain ⟨b',hb',ht⟩ := seg.inputs cut hj.le
    cases hb'.symm.trans hb
    simp only [Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨rfl,rfl⟩ := check
    have hi : i+j < (runs u).length := lt_of_lt_of_le (Nat.add_lt_add_left hj _) seg.live.1
    have hs := x.step (List.getElem?_eq_getElem hi)
    obtain ⟨ch,hv⟩ := took (seg.line hl) rfl hs.fault hs
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hv
    obtain ⟨vs,hvs,_,_,y,hg,_,hpost⟩ := hv
    have hr := fixed _ hi _ _ _ _ _ (seg.line hl) rfl _ hvs
    have hns : vs = [n] := by
      have h := ht.reads hvs
      obtain ⟨v,_,h₁,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h
      cases h₂
      exact congrArg (fun z => [z]) (Set.mem_singleton_iff.mp (arg h₁))
    rw [pc j hj,hns] at hr
    refine ⟨?_,?_⟩
    · intro m hm
      simp only [result,hl,Option.map_some,Option.getD_some,Instr.dsts,List.headD_cons,
        Origin.gives_source,← Nat.add_assoc] at hm
      exact Option.some.inj (hm.symm.trans hr)
    · rw [← hpost] at hr
      have he : y = φ (start+j) [n] := by simpa [TState.adv] using hr
      rw [← he,← hns]
      unfold Float.stepApprox at hg
      split at hg
      next h => cases hg; rw [h]; exact ch.2
      · contradiction
  · contradiction

open Softmax

def softTable (cs : List Flow.Line) (p : Bool) : Array Origin.Table :=
  tables (pin cs (Graph.cuts (layout p) cs p).contains) cs

def exponential (cs : List Flow.Line) (p : Bool) (a : Origin) :=
  site cs (softTable cs p) .ex2 a

def control (cs : List Flow.Line) : Bool :=
  let l := layout false
  let t := softTable cs false
  let a := result cs (Graph.delta l)
  let j := exponential cs false a
  producer cs t .ex2 a j &&
    Origin.computes cs t (Graph.factor l) .selp (Graph.select l cs (imm 0x3f800000) (result cs j))

def operands (cs : List Flow.Line) (p : Bool) (k : Nat) : Bool :=
  let t := softTable cs p
  let a := Graph.half cs k
  let j := fun i => exponential cs p (a i)
  producer cs t .ex2 (a 0) (j 0) && producer cs t .ex2 (a 1) (j 1) &&
    Origin.computes cs t (Graph.cvt casts cs k) convert [result cs (j 1), result cs (j 0)]

theorem sites (hd : decodeKernelText text = .ok d) (p : Bool) :
    control (code d false) ∧ ∀ k < 64, emulated k = false → operands (code d p) p k := by
  have h : (decodeKernelText text).toOption.map (fun d =>
      control (code d false) && [false,true].all (fun p =>
        (List.range 64).all fun k => emulated k || operands (code d p) p k)) =
      some true := by native_decide
  rw [hd] at h
  obtain ⟨hc,hp⟩ := Bool.and_eq_true_iff.mp (Option.some.inj h)
  refine ⟨hc,fun k hk he => ?_⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp hp p (by cases p <;> simp)) k (List.mem_range.mpr hk)
  simpa only [he,Bool.false_or] using h

#print axioms observe
#print axioms sites

end Lachesis.FA4.Out.Exact
