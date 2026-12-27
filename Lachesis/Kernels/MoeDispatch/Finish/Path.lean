import Kernels.MoeDispatch.Finish.Bid
import Kernels.MoeDispatch.Finish.Flag

/-! # From the dependent-launch hint to the end of dispatch -/

namespace Lachesis.Dispatch.Finish
open Front Lachesis.Flow
open AllReduce (VectorRead)

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i j m n r u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem finish (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hn : C.rows j r = n) (ha : Send.Open (S:=S) t.1 allow)
    (arg : Send.Table C j r (S.launches[t.1].ℓ.arg 1)) (hu : u < 256)
    (w : T.Walk i i Site.dispatchTrigger m (Send.args n r u) []) :
    ∃ a : Data, T.Walk i (a.endStep i n u) (S.prog.env t).code.length (a.meetings m u) []
      (a.records (S:=S) t C i j r n u m) := by
  have h := H.kernel_text t hk
  suffices ∃ a : Data, T.Walk i (a.last i n u) Site.sendExit (a.meetings m u) []
      (trigger i a.first ++ a.body (S:=S) t C i r n u m) by
    obtain ⟨a,p⟩ := this
    exact ⟨a,p.exit h rfl rfl⟩
  obtain ⟨first,p⟩ := w.launchDependents h rfl rfl
  have p := p.alu (ns := [u,31]) (w := ind (31 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by decide : 31 < 2^32),Nat.mod_eq_of_lt (by omega)])
  have p := p.branch (w := ind (31 < u)) h rfl rfl rfl
  let skip : VectorRead := ⟨.all,.all⟩
  by_cases hw : u < 32
  case neg =>
    rw [ite_eq_right (ind_ne.mpr (by omega : 31 < u))] at p
    refine ⟨⟨first,⟨skip,.all,0⟩,.all,⟨skip,skip⟩,⟨skip,.all⟩⟩,?_⟩
    simp only [Data.last,Data.meetings,Data.body,hw,↓reduceIte]
    exact p.keep _ trivial
  rw [ite_eq_left (ind_zero (by omega : ¬ 31 < u))] at p
  have hold := H.contract.valid.step j (hj ▸ H.contract.bound t.1)
  have lim := (hold.2.2.1 r (by omega)).trans (hold.2.1.trans H.contract.valid.room)
  obtain ⟨b,q⟩ := bid (i:=i) (n:=n) H hk hr ha arg hw (by omega)
    (p.resume.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
  by_cases yes : b.chosen
  case neg =>
    rw [ite_eq_right yes] at q
    refine ⟨⟨first,b,.all,⟨skip,skip⟩,⟨skip,.all⟩⟩,?_⟩
    simp only [Data.last,Data.meetings,Data.body,hw,yes,↓reduceIte,List.append_nil]
    exact p.join (q.keep _ trivial)
  rw [ite_eq_left yes] at q
  obtain ⟨f,k⟩ := hand (i:=i) h ha.meet hw q.resume
  obtain ⟨a,l⟩ := count H hk hr ha arg hw k.resume
  obtain ⟨d,g⟩ := flag H hk hr ha arg hw l.resume
  refine ⟨⟨first,b,f,a,d⟩,?_⟩
  simp only [Data.last,Data.meetings,Data.body,hw,yes,↓reduceIte]
  exact p.join (q.join ((k.join l).join g))

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.finish
