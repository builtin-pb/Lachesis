import Kernels.TopkMask.BeforeDigits
import Kernels.TopkMask.FirstTape
import Kernels.TopkMask.LaneTape
import Kernels.TopkMask.RadixRecords
import Kernels.TopkMask.RangeStageEvents
import Kernels.TopkMask.Rounds

/-! # The actions on a row

A turn stores the reply to the load of k, the actions that follow
it, and the two counts on entry. An arbitrary reply is still allowed.
Every record of a full digit has a unique position within its pass. -/

namespace Lachesis.TopkMask
open Front

structure Turn where
  phase : Nat
  meets : Nat
  limit : Val
  pick : Nat
  actions : Actions

namespace Turn
variable {S : Launches}

def value (a : Turn) := a.limit.loaded 4 a.pick

def ordinary (t : S.Thread) (a : Turn) := decide (a.value % 2^32 < vocab S.launches[t.1].ℓ)

def nextPhase (t : S.Thread) (a : Turn) := a.phase + if a.ordinary t then 5 else 1
def nextMeet (t : S.Thread) (a : Turn) := a.meets + if a.ordinary t then 111 else 2

noncomputable def list (t : S.Thread) (r : Nat) (a : Turn) : Actions :=
  Entry.argument t 72 3 ++ (78, kRecord t r a.limit)::a.actions

def Selected (t : S.Thread) (i r : Nat) (a : Turn) : Prop :=
  ∃ o first passes last, Setup.Start t a.value a.phase a.meets first ∧
    (∀ d < 4, Radix.Pass t i a.phase d (a.meets+4+25*d) (passes d)) ∧
    Lane.Mask t r (a.meets+104) last ∧
    a.actions = Stage.script t r Script.finish a.meets o ++ first ++
      (List.range 4).flatMap passes ++ last

def Copied (t : S.Thread) (i r : Nat) (a : Turn) : Prop :=
  ∃ o last, Copy.Handoff t i a.phase a.meets last ∧
    a.actions = Copy.script t r Script.finish a.meets o ++ last

def Correct (t : S.Thread) (i r : Nat) (a : Turn) : Prop :=
  if a.ordinary t then a.Selected t i r else a.Copied t i r

private theorem passes_cut (t : S.Thread) (i phase d count : Nat) (tail : Route)
    (m : Nat) (o : Replies) :
    ∃ f w, (∀ j < count, Radix.Pass t i phase (d+j) (m+25*j) (f j)) ∧
      Cut (Radix.digits t i phase d count tail m o)
        ((List.range count).flatMap f ++ tail (m+25*count) w) := by
  induction count generalizing d m o with
  | zero => exact ⟨fun _ => [],o,by simp,by simp [Radix.digits, Cut.refl]⟩
  | succ n ih =>
    obtain ⟨xs,p,hx,hcut⟩ := Radix.records t i phase d
      (Radix.digits t i phase (d+1) n tail) m o
    obtain ⟨f,w,hf,ht⟩ := ih (d+1) (m+25) p
    refine ⟨fun j => Nat.casesOn j xs f,w,?_,?_⟩
    · rintro (_|j) hj
      · simpa using hx
      · simpa only [Nat.casesOn, show d + (j+1) = d+1+j by omega,
          show m + 25*(j+1) = m+25+25*j by omega] using hf j (by omega)
    · rw [Radix.digits, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.append_assoc, show m + 25*(n+1) = m+25+25*n by omega]
      exact hcut.trans (Cut.front xs ht)

private theorem select_cut (t : S.Thread) (i phase r m : Nat) (v : Val) (p : Nat)
    (tail : Nat → Route) (o : Replies) :
    ∃ xs w, let a : Turn := ⟨phase,m,v,p,xs⟩
            a.Correct t i r ∧ Cut (Rounds.select t i phase r a.value tail m o)
              (xs ++ tail (a.nextPhase t) (a.nextMeet t) w) := by
  let x := v.loaded 4 p
  by_cases hx : x % 2^32 < vocab S.launches[t.1].ℓ
  · let out := Lane.maskPass t r (tail (phase+5))
    let digits := Radix.digits t i phase 0 4 out
    let after := Setup.script t x phase digits
    let q := fun j => o (j+VectorPass.count t)
    obtain ⟨first,s,hfirst,hs⟩ := Setup.setup_cut t x phase digits m q
    obtain ⟨f,b,hf,hb⟩ := passes_cut t i phase 0 4 out (m+4) s
    obtain ⟨last,w,hout,hw⟩ := Lane.mask_cut t r (tail (phase+5)) (m+104) b
    refine ⟨Stage.script t r Script.finish m o ++ first ++ (List.range 4).flatMap f ++ last,
      w, ?_⟩
    simp only [Correct, ordinary, value, nextPhase, nextMeet, Rounds.select,
      show v.loaded 4 p % 2^32 < vocab S.launches[t.1].ℓ from hx, decide_true, ↓reduceIte]
    refine ⟨⟨o,first,f,last,hfirst,fun d hd => by simpa only [Nat.zero_add] using hf d hd,
      hout,rfl⟩,?_⟩
    rw [Stage.split t r after]
    simp only [List.append_assoc]
    exact Cut.front _ (hs.trans (Cut.front _ (hb.trans (Cut.front _ hw))))
  · let after := Copy.handoff t i phase (tail (phase+1))
    let q := fun j => o (j+VectorPass.count t)
    obtain ⟨last,w,hh,hs⟩ := Copy.handoff_cut t i phase (tail (phase+1)) m q
    refine ⟨Copy.script t r Script.finish m o ++ last,w,?_⟩
    simp only [Correct, ordinary, value, nextPhase, nextMeet, Rounds.select,
      show ¬v.loaded 4 p % 2^32 < vocab S.launches[t.1].ℓ from hx,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨o,last,hh,rfl⟩,?_⟩
    rw [Copy.split t r after, List.append_assoc]
    exact Cut.front _ hs

theorem body_cut (t : S.Thread) (i phase r : Nat) (tail : Nat → Route) (m : Nat) (o : Replies) :
    ∃ a : Turn, ∃ w, a.phase = phase ∧ a.meets = m ∧ a.Correct t i r ∧
      Cut (Rounds.body t i phase r tail m o)
        (a.list t r ++ tail (a.nextPhase t) (a.nextMeet t) w) := by
  let v := (o 0).1.own 0
  let p := (o 0).2.num 0
  obtain ⟨xs,w,hc,hs⟩ := select_cut t i phase r m v p tail (fun j => o (j+1))
  refine ⟨⟨phase,m,v,p,xs⟩,w,rfl,rfl,hc,?_⟩
  rw [Rounds.body, Entry.param_eq, list, List.append_assoc, List.cons_append]
  exact Cut.front _ (Cut.front [(78,kRecord t r v)] hs)

end Turn
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Turn.body_cut
