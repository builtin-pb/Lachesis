import Kernels.DeepSeekRouter.Sync.BarOrdinal
import Kernels.DeepSeekRouter.Pending

/-! # Matching slots to the two grids

For a waiting thread only the slots through its own meeting matter.
For a finished thread every slot is in the trace. The latter fact
uses the explicit exit, which cannot occur in the unbounded tile loop. -/

namespace Lachesis.Router
open Front Exec Warp Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {test : Record → Prop} {P : H.Prefix t test}
    {i j m n : Nat} {l : Location} {o : Offer} {ins : Offers}

namespace Meet

def limit (t : S.Thread) : Nat :=
  if t.1.val = 0 then Producer.rounds t else Cluster.counterMeet t + 3

def tailAt (t : S.Thread) : Nat → Tail :=
  if t.1.val = 0 then Producer.action else Cluster.action t

structure Agenda (P : H.Prefix t test) : Prop where
  clear : P.Clear
  seen : ∀ {i}, i ≤ P.cut → ¬Exited (S.prog.env t) (P.state i) →
    ∀ {l o ins}, MeetR (P.recd i) l o ins →
      (P.state i).meets < limit t ∧ ∀ m ≤ (P.state i).meets, Mark P m (tailAt t m)
  complete : Exited (S.prog.env t) (P.state P.cut) →
    ∀ i, P.cut = i+1 → P.recd i = ⟨[[.exit]],[]⟩ → ∀ m < limit t, Mark P m (tailAt t m)

theorem Agenda.producer {T : Producer.Tracks H} (E : Producer.Election T)
    (ht : t.1.val = 0) (clear : (T t).Clear) : Agenda (T t) := by
  refine ⟨clear,?_,?_⟩
  · intro i hi live l o ins hit
    have w := E.path t ht
    have le := hi.trans ((T t).upper w)
    have lt := le.lt_of_ne (by
      intro eq
      rw [eq] at live
      exact live (by rw [Exited,w.here.pc,List.getElem?_eq_none (by omega)]))
    have hm := strict (P:=T t) hit (fun x _ hx => (w.path.at_step (Nat.zero_le _) hx).1) lt
    rw [w.here.mt] at hm
    rw [limit,ite_eq_left ht,tailAt,ite_eq_left ht]
    exact ⟨hm,fun _ h => E.mark ht (h.trans_lt hm)⟩
  · intro _ i hi r m
    rw [limit,ite_eq_left ht,tailAt,ite_eq_left ht]
    exact E.mark ht

private theorem complete_walk {P : Cluster.Start H t} (D : Cluster.Survey P)
    (ht : t.1.val = 1) (ex : Exited (S.prog.env t) (P.state P.cut))
    (hi : P.cut = i+1) (hr : P.recd i = ⟨[[.exit]],[]⟩) : D.Full := by
  rcases D.loop with early|⟨j,ys,z,_,_,path,_,_,w⟩
  · have before : Cluster.tileAt t A.ℓ D.d < P.cut := by
      rcases lt_trichotomy (Cluster.tileAt t A.ℓ D.d) P.cut with lt|eq|gt
      · exact lt
      · rw [← eq,Exited,D.front.here.pc,(Cluster.text H ht).1 (pc:=1070) (by decide)] at ex
        contradiction
      exact ((D.early.at_step (Nat.zero_le _) gt).1 ex).elim
    have h := early i (by omega) (by omega)
    rw [hr] at h
    rcases h with h|h|⟨_,_,_,ls,_,xs,_,h|h⟩
    · cases h
    · cases h
    all_goals rcases eq : ls.zip xs with _|⟨l,v⟩ <;>
      simp [AllReduce.writeVec,StepOut.fail,eq] at h
  exact ⟨j,_,z,⟨(D.early.append path).append w.path,w.here⟩⟩

theorem Agenda.cluster {P : Cluster.Start H t} (D : Cluster.Survey P)
    (ht : t.1.val = 1) (clear : P.Clear) : Agenda P := by
  have ne : t.1.val ≠ 0 := by omega
  refine ⟨clear,?_,?_⟩
  · intro i hi live l o ins hit
    rw [limit,ite_eq_right ne,tailAt,ite_eq_right ne]
    exact D.marked hi live hit
  · intro ex i hi r m
    rw [limit,ite_eq_right ne,tailAt,ite_eq_right ne]
    exact fun hm => D.mark hm (fun _ => complete_walk D ht ex hi r)

end Meet
end Lachesis.Router
