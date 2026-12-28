import Kernels.FA4SplitContext.SoftEarlier
import Kernels.FA4SplitContext.SoftMarks

/-! # The two object stages of a named barrier -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Tile Combine
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r : Record} {e : H.E}
  {i j k m pc u : Nat} {halt : Bool} {y : Ev Location} {v : Val}

theorem bar_stage (ht : t.1.val=1)
    (ev : H.X.ev e = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r)
    (hk : (r.own[k]?).bind (·[j]?)=some y)
    (hit : row t.2.1.val u (sub t) ∈ y.fp)
    (shape : (Prepare.named (S.prog.env t) pc (Corr.Fix.slot t.2.2.val u) 64 halt).shape m r)
    (raw : r.own[2]?=some [.acc ⟨[row t.2.1.val u (sub t)],bar v⟩]) :
    Stage H t i 2 [row t.2.1.val u (sub t)] (bar v) e ∨
      (halt=true ∧ ∃ a w, Stage H t i 2 [row t.2.1.val u (sub t)] (bar v) a ∧
       Stage H t i 3 [row t.2.1.val u (sub t)] (check v w) e) := by
  obtain ⟨s,V,_,_,rfl|⟨rfl,_⟩⟩ := shape
  · rw [row_id ht] at hr hk raw
    have eq : V.own 2=v := by
      simp [syncEvs,barEvs,bar] at raw
      exact raw
    subst v
    obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hk
    have mem := List.mem_of_getElem? hy
    cases k with
    | zero =>
      simp only [syncEvs,List.cons_append,List.getElem?_cons_zero,Option.some.injEq] at hs
      subst st
      rcases List.mem_cons.mp mem with rfl|mem
      · simp [row,meetEv,Ev.fp,History.meet] at hit
      obtain rfl := List.mem_singleton.mp mem
      simp [row,Ev.fp,History.meet] at hit
    | succ k =>
      cases k with
      | zero =>
        simp only [syncEvs,List.cons_append,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.some.injEq] at hs
        subst st
        obtain rfl := List.mem_singleton.mp mem
        simp [row,Ev.fp,History.meet] at hit
      | succ k =>
        cases k with
        | zero =>
          obtain rfl := Option.some.inj (raw.symm.trans hs)
          obtain rfl := List.mem_singleton.mp mem
          exact .inl ⟨ev,by rw [hr]; rfl⟩
        | succ k =>
          cases halt with
          | false => simp [syncEvs,barEvs] at hs
          | true =>
            cases k with
            | zero =>
              simp only [syncEvs,barEvs,if_true,List.cons_append,List.nil_append,
                List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hs
              subst st
              obtain rfl := List.mem_singleton.mp mem
              obtain ⟨w,W⟩ := earlier_stage ev (.inr ⟨rfl,by decide⟩) hr raw
              exact .inr ⟨rfl,w,V.own 3,W,ev,by rw [hr]; rfl⟩
            | succ k => simp [syncEvs,barEvs] at hs
  simp [StepOut.fail] at raw

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.bar_stage
