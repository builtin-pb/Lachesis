import Kernels.AllReduce.CountPaths
import Kernels.AllReduce.CountProgress
import Kernels.AllReduce.OrderHangAligned

/-! # The increment of every advanced block is done

In a stall an issue before the pending event is done, as is an issue before an exit. Completion of the asynchronous unit then follows from the stall rule, without a fence. -/

namespace Lachesis.AllReduce.Stall
open Front Exec
variable {S : Launches} {C : Calls} (σ : Stall S C) (A : σ.H.Control)
    {j r : Nat} {t : S.Thread}

private theorem advanced {b p k x}
    (hr : r < 8) (ht : t.1.val = norm j r) (lane : t.2.2.val = 0)
    (hb : σ.X.ev b = .own t (t,p) k x) (past : entry t.1.val + 52 < p)
    (hi : p < (A.path t).cut) (done : ∀ e, σ.X.po e b → σ.D e) :
    ∃ a, σ.H.Added r j t.2.1.val a := by
  have hn : 8 ≤ t.1.val%16 := by unfold norm at ht; omega
  obtain ⟨_,v,hv⟩ := (A.norm t hn).2.1 lane
  have recd : (σ.runs t)[entry t.1.val+52]? = some (countAdd t.1.val v) :=
    ((A.path t).agree _ (past.trans hi)).trans (congrArg some hv)
  obtain ⟨a,i,⟨ls,op⟩,ha,he,name,eq⟩ := σ.hx.unit_event recd (u := 0) (j := 0)
    (b0 := ⟨heapBytes t.1.val 8 32 4,
      .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4) none v⟩)
    rfl (x := .issue .elem) (by rw [ownAt,recd]; rfl)
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  have di := done i (Prog.po_own ro he hb (.inl past))
  have da := σ.hang.2.2.1 a i di (by simp [issueOf,ha])
  cases op <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  obtain ⟨_,ev⟩ := σ.hp.unit_rmw (x := ⟨a,da⟩) ha
  exact ⟨⟨a,da⟩,t,⟨i,di⟩,_,ht,rfl,lane,σ.hp.own_iff.mpr he,ev⟩

include A in
theorem advanced_lane (hr : r < 8) (ht : t.1.val = norm j r) (lane : t.2.2.val = 0)
    (reached : ∀ b p k x, σ.X.WaitsAt σ.D b → σ.X.ev b = .own t (t,p) k x → entry t.1.val+52 < p)
    (peer : σ.Finished t ∨ ∃ b, σ.Waiting t b) :
    ∃ a, σ.H.Added r j t.2.1.val a := by
  rcases peer with ⟨q,k,e,he⟩|⟨b,hb,th⟩
  · obtain ⟨p,rfl,_,_⟩ := σ.H.exit_pos he
    have hi := (A.path t).seen (A.aligned t) he
    have hn : 8 ≤ t.1.val%16 := by unfold norm at ht; omega
    have le : A.grid t ≤ p := by
      by_contra! lt
      obtain ⟨j,hj⟩ := (A.path t).own (A.aligned t) he
      obtain ⟨stage,hk,hm⟩ := Option.bind_eq_some_iff.mp hj
      exact (A.norm t hn).2.2.1 p lt _ (List.mem_of_getElem? hk) (List.mem_of_getElem? hm)
    exact σ.advanced A hr ht lane (σ.hp.own_iff.mp he) (((A.norm t hn).2.1 lane).1.trans_le le)
      hi (fun e' h => σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property h)
  · obtain ⟨u,q,k,x,ev⟩ := blocks_thread hb.2.1
    have : u = t := by simpa [thOf,ev] using th
    subst u
    obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
    obtain ⟨p,_,rfl,_⟩ := Prog.own_name hn ev
    exact σ.advanced A hr ht lane ev (reached _ _ _ _ hb ev) (σ.wait_seen (A.path t) hb ev) hb.2.2

end Lachesis.AllReduce.Stall
