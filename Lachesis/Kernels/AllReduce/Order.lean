import Kernels.AllReduce.OrderGrid

/-! # The norm can start before the push ends

The norm's first loads and copies precede its own grid wait. To order work from earlier calls before those accesses, follow the push's grid wait into its release fence and from there into the norm's start. Only a trigger that counts as first can carry that order. The argument uses block zero of the push, without selecting which of its threads gets there first. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)
variable {a b w : H.E} {u t v : S.Thread}

include H in
private theorem first_block (hn : 8 ≤ t.1.val % 16) :
    ∃ v : S.Thread, v.1.val + 8 = t.1.val ∧ v.2.1.val = 0 := by
  let k : Fin S.launches.length := ⟨t.1.val - 8, by have := t.1.isLt; omega⟩
  have hk : k.val + 8 = t.1.val := by dsimp [k]; omega
  obtain ⟨_, _, grid, block⟩ := H.contract.pushing k (by omega)
  have hc : 0 < S.launches[k].ℓ.nctas := by
    change 0 < PTX.vol S.launches[k].ℓ.grid
    rw [grid]
    have := (H.contract.bounds k).1
    simp only [PTX.vol, Nat.mul_one]
    omega
  have ht : 0 < S.launches[k].ℓ.nthreads := by
    change 0 < PTX.vol S.launches[k].ℓ.block
    rw [block]
    decide
  exact ⟨⟨k, ⟨0, hc⟩, ⟨0, ht⟩⟩, hk, rfl⟩

/-- The alternative in which the thread has ended without its block calling is impossible here. -/
private theorem first_caller (fenced : H.Released) (push : v.1.val % 16 < 8)
    (zero : v.2.1.val = 0) (go : H.X.LetsGo (fun _ => True) v) :
    ∃ g, H.X.Triggers true g ∧ H.X.ctaOf g = H.X.cta v := by
  rcases go with ⟨g,_,first,hg⟩ | ⟨ended,none⟩
  · exact ⟨g,first,hg⟩
  obtain ⟨_,_,_,_,h⟩ := H.exit_of_ended ended
  obtain ⟨g,q,k,first,hg⟩ := fenced.exit push zero h
  cases first
  · exact (none g trivial ⟨_,_,_,hg⟩ (ctaOf_own hg)).elim
  · exact ⟨g,⟨_,_,_,hg⟩,ctaOf_own hg⟩

/-- Where the push is in flight, the fence before a first trigger orders the norm's start. -/
private theorem early (fenced : H.Released) {q k}
    (hw : H.X.ev w = .own t q k (.asyncWait .start))
    (push : v.1.val % 16 < 8) (zero : v.2.1.val = 0)
    (idx : v.1.val + 8 = t.1.val) (flight : v.1.val ∈ S.launches[t.1].inFlight) :
    ∃ f p, H.X.thOf f = some p ∧ p.1.val = v.1.val ∧ H.PastGrid f ∧ H.X.Plain f ∧ H.X.BaseEdge f w := by
  have start : H.X.IsStart w := ⟨_,_,_,hw⟩
  have tw : H.X.thOf w = some t := by simp [thOf,hw]
  obtain ⟨g,⟨p,r,m,hg⟩,cta⟩ := H.first_caller fenced push zero
    (H.ok.gridsEnded.2 w v t start tw (H.flight flight))
  obtain ⟨_,_,_,_,_,hc,_⟩ := H.graph
  rw [ctaOf_own hg, hc] at cta
  change (p.1.val,p.2.1.val) = (v.1.val,v.2.1.val) at cta
  obtain ⟨eq, block⟩ := Prod.mk.inj cta
  obtain ⟨f,_,_,hf,wait,po⟩ := fenced.fence (eq.symm ▸ push) (block.trans zero) hg
  have th : H.X.thOf f = some p := by simp [thOf,hf]
  have plain : H.X.Plain f := by simp [Plain,tcgen05,issueOf,hf]
  refine ⟨f,p,th,eq,wait,plain,fun _ => .inr (.inr (.inr (.inr (.inr (.inr ?_)))))⟩
  refine ⟨?_,?_,?_,start,g,p,t,po,⟨_,_,_,hg⟩,th,tw,H.flight (eq.symm ▸ flight)⟩
  · rw [rel,hf]; rfl
  · simp [Writes,acc?,hf]
  · have scope : H.X.scope? f = some .gpu := by rw [scope?,hf]
    simp only [ScopeIncludes, scope, H.own_device hf, H.own_device hw]
    omega

/-- A start in the norm follows some wait for each launch older than its push. If the push already ended, use the stream's prerequisite relation. If it may overlap, use the fence. -/
theorem norm_wait (fenced : H.Released) {q k}
    (hw : H.X.ev w = .own t q k (.asyncWait .start))
    (hn : 8 ≤ t.1.val % 16) (lt : u.1.val + 8 < t.1.val) (rank : u.1.val % 8 = t.1.val % 8) :
    ∃ z, H.X.WaitsFor z u ∧ Relation.ReflTransGen H.X.BaseEdge z w := by
  have hs : H.X.IsStart w := ⟨_,_,_,hw⟩
  have ht : H.X.thOf w = some t := by simp [thOf,hw]
  by_cases earlier : u.1.val ∈ S.launches[t.1].prereqs
  · exact ⟨w,⟨t,ht,.inl ⟨hs,H.prereq earlier⟩⟩,.refl⟩
  obtain ⟨v,idx,zero⟩ := H.first_block hn
  rcases ((H.contract.call t.1).order v.1.val).mpr (by omega) with done | flight
  · have pre : u.1.val ∈ S.launches[v.1].prereqs := by
      refine (((H.contract.call v.1).order u.1.val).mpr (by omega)).resolve_right ?_
      have sub := (H.accepts.2.2 _ _ (List.getElem?_eq_getElem t.1.isLt)).1 _ done
      exact fun h => earlier (sub.2 _ (List.getElem?_eq_getElem v.1.isLt) h)
    have wait : H.X.WaitsFor w v := ⟨t,ht,.inl ⟨hs,H.prereq done⟩⟩
    obtain ⟨_,_,e,he⟩ := H.exited wait
    obtain ⟨z,hz,rfl | p⟩ := H.starts he (by omega)
    · rw [hz] at he; cases he
    have after : H.X.AfterGrid e w := ⟨v, by simp [thOf,he],wait⟩
    have path := CausalPo.ordinary p (by simp [tcgen05,hz]) (by simp [tcgen05,he])
    exact ⟨z,⟨v,by simp [thOf,hz],.inl ⟨⟨_,_,_,hz⟩,H.prereq pre⟩⟩,
      .tail (.single path.edge) (after.edge hs)⟩
  · obtain ⟨f,p,hf,eq,past,plain,edge⟩ := H.early fenced hw (by omega) zero idx flight
    obtain ⟨z,wait,kind,_,l⟩ := H.grid_wait (u := u) hf past (by omega) (by omega)
    exact ⟨z,wait,.tail (l.path kind.plain plain).to_reflTransGen edge⟩

/-- Even an early start implies that all threads of earlier calls on this device have exited. -/
theorem norm_exit (fenced : H.Released) (hb : H.X.thOf b = some t)
    (hn : 8 ≤ t.1.val % 16) (lt : u.1.val + 8 < t.1.val) (rank : u.1.val % 8 = t.1.val % 8) :
    ∃ q k e, H.X.ev e = .own u q k .exit := by
  obtain ⟨_,hw,_⟩ := H.after_start hb (by omega)
  obtain ⟨_,wait,_⟩ := H.norm_wait fenced hw hn lt rank
  exact H.exited wait

/-- All earlier calls' accesses are visible to the norm's generic accesses. The start crosses addresses, including for access by the unit issuing a copy. -/
theorem norm_proxy (fenced : H.Released) (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t)
    (hn : 8 ≤ t.1.val % 16) (lt : u.1.val + 8 < t.1.val) (rank : u.1.val % 8 = t.1.val % 8)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic) :
    H.X.ProxyPreserved a b := by
  obtain ⟨s,hs,l⟩ := H.after_start hb (by omega)
  obtain ⟨z,wait,path⟩ := H.norm_wait fenced hs hn lt rank
  have after : H.X.AfterGrid a z := ⟨_,ha,wait⟩
  have start : H.X.IsStart s := ⟨_,_,_,hs⟩
  refine ⟨H.prior_ne ha hb (by omega), .inr ⟨s,after.reach path,.inl ga,
    .inl ⟨gb,.inr ⟨s,.inr start,.refl,?_⟩⟩⟩⟩
  rcases l with rfl | l
  · exact .refl
  · exact (l.path start.awaits.plain plain).along a

end Lachesis.AllReduce.History

#print axioms Lachesis.AllReduce.History.norm_proxy
#print axioms Lachesis.AllReduce.History.grid_before
