import Kernels.SpeculativeTree.FinePrior
import Kernels.SpeculativeTree.History

/-! # The two words of the coarse vector store have distinct names -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
open FinalShared (dynName)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {z w : H.E}
  {i v a : Nat}

theorem reset_unique
    (hw : (H.runs t)[i]? =
      some (writeVec (AllReduce.sharedVec t.1.val t.2.1.val dynName 2048 4 2) .weak 4 [v,a]))
    (he : H.X.ev z = .own t (t,i) 0 (.acc ⟨FinalShared.bytes t dynName 2048,.write .weak v⟩))
    (he' : H.X.ev w = .own t (t,i) 0 (.acc ⟨FinalShared.bytes t dynName 2048,.write .weak v⟩)) :
    z = w := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e} (he : H.X.ev e = .own t (t,i) 0
      (.acc ⟨FinalShared.bytes t dynName 2048,.write .weak v⟩)) : name e = .own t i 0 0 := by
    obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn he
    have hni : n = i := congrArg Prod.snd eq.symm
    subst n
    rw [ownAt,hw] at ho
    match j with
    | 0 => exact hname
    | 1 => cases ho
    | _+2 => cases ho
  exact inj ((one he).trans (one he').symm)

end Lachesis.SpeculativeTree.History
