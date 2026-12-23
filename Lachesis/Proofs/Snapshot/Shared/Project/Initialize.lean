import Proofs.Snapshot.Shared.Project.Stretch

/-! # A nonfaulting `mbarrier.init` determines its record, even on an issued tape -/
namespace Lachesis.Project
open Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}

theorem Trace.initialize (x : Trace e rs) (start : x.st 0 = e.start)
    {a b : Src Nat} {i p n : Nat} {fp : List L} {c : MbCount} (lt : i < rs.length)
    (site : e.code[(x.st i).pc]? = some (none,.mbInit a b))
    (ha : (x.st i).val e a = some p) (hn : (x.st i).val e b = some n)
    (word : e.mbar (.sp .shared) p = some fp) (count : mbCount (n % 2^32) = some c) :
    rs[i]? = some ⟨[[.acc ⟨fp,.fresh c⟩]],[]⟩ := by
  have step : Instr.step e (x.st i) (.mbInit a b) () =
      some (⟨[[.acc ⟨fp,.fresh c⟩]],[]⟩,(x.st i).adv) := by
    simp only [Instr.step,Option.bind_eq_bind,ha,hn,word,count,Option.bind_some,Option.pure_def]
  have hf := x.unfaulted start lt.le site rfl
  have ready : Ready e (x.st i) := Can.valid site rfl hf ⟨(),_,_,step⟩
  have atI := List.getElem?_eq_getElem lt
  obtain ⟨⟨⟩,result⟩ := took site rfl hf (ready.valid (x.step atI))
  exact atI.trans (congrArg some (congrArg Prod.fst (Option.some.inj (result.symm.trans step))))

end Lachesis.Project
