import Kernels.FA4SplitContext.StreamObjects
import Kernels.FA4SplitContext.StreamEmpty
import Proofs.Kit.Launch

/-! # No obligations remain on the last write of a complete execution -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V

omit V in
private theorem initially_clear (S : Launches) (l : Location) : (S.prog.init l).owed=false := by
  rcases l with ⟨_|k,v⟩
  · cases v <;> try rfl
    case heap m b =>
      change (match S.init m b with | some n => Val.num n.val | none => .leftover).owed = false
      split <;> rfl
  · change (S.launches[k]?.elim .leftover fun g => g.ℓ.init g.d v).owed = false
    cases S.launches[k]? with
    | none => rfl
    | some g => exact g.ℓ.init_owed g.d v

theorem clear (done : S.prog.Complete H.runs) : ¬H.X.Leak := by
  rintro ⟨w,owed,last⟩
  have wr := writes_of_owed owed
  suffices (H.X.wv w).owed=false by exact Bool.false_ne_true (this.symm.trans owed)
  by_cases init : H.X.IsInit w
  · obtain ⟨l,v,ev⟩ := init
    rw [wv,ev,H.graph.initial_value ev]
    exact initially_clear S l
  obtain ⟨t,who,_⟩ := H.by_thread init
  rcases H.three t with ht|ht|ht
  · exact (Prepare.sound V.F ht who).free wr
  · by_cases eq : H.X.fp w=[]
    · exact (V.empty ht who (.inr wr) eq).2 wr
    obtain ⟨⟨κ,b⟩,hit⟩ := List.exists_mem_of_ne_nil _ eq
    change H.X.In w (κ,b) at hit
    rcases H.address_tag who hit with rfl|tag
    · obtain ⟨_,num⟩ := V.global_num wr init hit
      rw [num];rfl
    change κ=some t.1.val at tag
    rw [tag,ht] at hit
    exact (V.written init wr hit).owed V.fed done wr init hit last
  exact (Combine.sound V.F V.supply V.U ht (V.all t) who).free wr

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.clear
