import Kernels.MoeDispatch.Combine.StaticPost

/-! # Turning a projection into a bound on all later issued writes

The cut need only reach the output pointer load. After that point take
a track over the raw remaining issue sequence, including refusals,
and apply the address-only invariant to that track. -/

namespace Lachesis.Dispatch.Combine.Static
open Front Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {allow : Record → Prop}
    {P : H.Prefix t allow} {i j r u : Nat}

private theorem suffix (hi : i ≤ P.cut) :
    ∃ z, Issues (S.prog.env t) (P.state i) ((H.runs t).drop i) z := by
  induction d : P.cut-i using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rcases hi.lt_or_eq with lt|eq
    · obtain ⟨z,hz⟩ := ih (P.cut-(i+1)) (by omega) lt rfl
      have he := P.agree _ lt
      rw [List.drop_eq_getElem_cons (lt.trans_le P.le)]
      rw [List.getElem?_eq_getElem (lt.trans_le P.le)] at he
      rw [Option.some.inj he]
      exact ⟨z,_,P.next i (P.running i lt),hz⟩
    · rw [eq]; exact P.suffix

private theorem any_suffix {pc : Nat} {b : Regs} {early : Bool}
    (hi : i ≤ P.cut) (pos : (P.state i).pc = pc) (kn : Knows (P.state i) b)
    (exec : ∀ {T : Track (S.prog.env t) (fun _ => True)},
      Trace (t:=t) T 0 0 pc b early → ∃ q, Trace (t:=t) T 0 q (S.prog.env t).code.length [] early)
    {k : Nat} {a : Record} (le : i ≤ k) (mem : (H.runs t)[k]? = some a) : Local t.1.val a early := by
  obtain ⟨z,hz⟩ := suffix hi
  obtain ⟨T,ini,_,_,get⟩ := AllReduce.Track.extend (good:=fun _ => True)
    hz (fun _ _ => trivial) none (by simp)
  have start : Trace (t:=t) T 0 0 pc b early := by
    apply Trace.atState <;> rw [ini] <;> assumption
  obtain ⟨q,close⟩ := exec start
  have at_k : ((H.runs t).drop i)[k-i]? = some a := by
    rw [List.getElem?_drop,Nat.add_sub_of_le le]; exact mem
  have lt : k-i < q := by
    by_contra! ge
    have present : q < ((H.runs t).drop i).length :=
      ge.trans_lt (List.getElem?_eq_some_iff.mp at_k).1
    have none : (S.prog.env t).code[(T.state q).pc]? = none := by
      rw [close.pos,List.getElem?_eq_none le_rfl]
    rcases (get (List.getElem?_eq_getElem present)).2 with hv|hf
    · rw [Valid,none] at hv; exact hv
    exact hf.noStep.1 none
  rw [← (get at_k).1]
  exact close.localOnly _ (Nat.zero_le _) lt

theorem local_suffix (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : t.2.1.val < C.rows j r) (hu : u < 256)
    (hi : i ≤ P.cut)
    (pc : (P.state i).pc = 58)
    (kn : Knows (P.state i) (preserved t.2.1.val u (C.tensor j r 6)))
    {k : Nat} {a : Record} (le : i ≤ k) (mem : (H.runs t)[k]? = some a) : Local t.1.val a true :=
  any_suffix hi pc kn (fun start => after_selection H (H.combine_text t hc) hc hr hj hx hu start) le mem

theorem late_suffix (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : t.2.1.val < C.rows j r) (hu : u < 256)
    (hi : i ≤ P.cut)
    (pc : (P.state i).pc = 103)
    (kn : Knows (P.state i) (atCount (output C j r t.2.1.val) u))
    {k : Nat} {a : Record} (le : i ≤ k) (mem : (H.runs t)[k]? = some a) : Local t.1.val a :=
  any_suffix hi pc kn (fun start => execute H (H.combine_text t hc) hc hr hj hx hu start) le mem

end Lachesis.Dispatch.Combine.Static
#print axioms Lachesis.Dispatch.Combine.Static.local_suffix
