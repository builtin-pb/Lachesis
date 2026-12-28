import Kernels.FA4Backward.Post.Owner

/-! # Reading back a converted pair

The same byte map serves the weak writer and the weak reader. For each
byte the CTA handoff excludes initialization. Unique ownership excludes
every other noninitial source, and Returns then gives the pair itself. -/

namespace Lachesis.Backward.Post
open Front Setup Exec

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread} {x : Grad}
    {i j k m n p q z : Nat} {w r : H.E} {c c' : Calculation} {v : Val}

private theorem fp {op : Op Empty .thread}
    (he : H.X.ev w = .own t (t,i) 0 (.acc ⟨sharedWord t p k,op⟩)) :
    H.X.fp w = sharedWord t p k := by
  rw [fp_own he]
  exact List.map_congr_left (g:=id) (fun _ h => (shared_lone h).byte) |>.trans (List.map_id _)

theorem transfer (h : Active D x t) (ok : H.Sound)
    (spill : H.X.ev w = .own u (u,m) 0 (.acc ⟨sharedWord u p k,.write .weak z⟩))
    (read : H.X.ev r = .own t (t,n) 0 (.acc ⟨sharedWord t q k,.read .weak .ret v⟩))
    (launch : u.1.val = t.1.val) (cta : block u = block t)
    (eq : sharedWord u p k = sharedWord t q k) (hz : z < 2^32) : v = .num z := by
  have hr : H.X.Reads r := by rw [Reads,acc?,read]; rfl
  have hv : H.X.rv r = v := by rw [rv,acc?,read]; rfl
  have hw : H.X.wv w = .num z := by rw [wv,acc?,spill]; rfl
  have cause := Barrier.cause h ok spill read launch cta
  rw [← hv,← hw]
  refine H.ok.rv_eq hr ?_ ((fp spill).trans (eq.trans (fp read).symm)) (.inr ⟨z,8,hw,?_,?_⟩)
  · intro l hl
    obtain ⟨a,rf⟩ := H.ok.wf.rf_total _ _ hr hl
    have mem : l ∈ sharedWord u p k := by rw [In,fp read,← eq] at hl; exact hl
    suffices a = w by rwa [← this]
    refine Barrier.visible spill read cause mem ?_ rf
    intro e wr hit non
    have inW : H.X.In w l := by rw [In,fp spill]; exact mem
    obtain ⟨d,_,rfl⟩ := shared_mem.mp mem
    rw [launch,h.launch] at inW hit
    exact shared_unique (x:=x) D ok wr (by rw [Writes,acc?,spill]; rfl)
      non (not_init_own spill) hit inW
  · rw [fp read]
    intro l hl
    obtain ⟨d,_,rfl⟩ := shared_mem.mp hl
    rw [H.graph.space]
    change (((some t.1.val).bind (S.launches[·]?)).elim Space.global
      (·.d.V.spaceOf (.byte sharedName (some (block t,none)) (q-1024+k*4+d)))).bits = 8
    rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
    rfl
  rw [fp read]
  exact hz

theorem Computed.pending_pair (h : Computed D H x t c) (ht : Active D x t)
    (all : S.prog.Executes H.runs H.X) (source : Computed D H x u c')
    (launch : u.1.val = t.1.val) (cta : block u = block t)
    (eq : sharedVec u (scatter x u (tid t%16)) = sharedVec t (gather t j))
    (hj : j < 16) (hk : k < 4) (live : row t j < left D x t) :
    pending c.answers c.choices j k = c'.scale.pairs (4*(tid t%16)+k) := by
  obtain ⟨w,_,spill⟩ := source.sent_pair all (by omega : tid t%16 < 16) hk
  obtain ⟨r,_,read⟩ := h.got_pair all hj hk live
  have same := congrArg (fun xs : List (List Place) => xs[k]?) eq
  simp only [shared_word _ _ hk,Option.some.injEq] at same
  have small := ConvertTrace.lt source.1 (by omega : 4*(tid t%16)+k < 64)
  rw [pending,transfer ht (.inl all) spill read launch cta same small,Val.loaded]
  exact Nat.mod_eq_of_lt small

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Computed.pending_pair
