import Kernels.MoeDispatch.Maps.Store

/-! # What a combine map load can read

A rank's stream orders every map writer against this reader. Its
own dispatch has finished. Per-byte coherence then identifies the
word with no assumption about the source of any load. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {j r z u o : Nat} {w e : H.E} {t : S.Thread}

theorem Entry.order (a : D.Entry r z u o w)
    (hc : t.1.val/8%6=5) (rank : t.1.val%8=r)
    (th : H.X.thOf e=some t) (plain : H.X.Plain e) (gen : H.X.proxy e=.generic) :
    (H.X.launchAt w/48 ≤ t.1.val/48 → H.X.Cause w e) ∧
    (t.1.val/48 < H.X.launchAt w/48 → H.X.Cause e w) := by
  have idx := a.idx
  obtain ⟨s,hs,ks,p,g⟩ := a.thread
  constructor
  · intro le
    exact H.stream_cause hs th (by omega) (by omega) (.inr (by omega)) plain gen
  intro lt
  exact H.stream_cause th hs (by omega) (by omega) (.inl (by omega)) p g

variable (D : H.Sends) (R : H.Ready)
include D R

theorem answers : Combine.Answers H H.route where
  valid j hj r hr := (D.counters R).route_valid (D.ids R) hj hr
  map := by
    intro t i k e v o hc hz hu ho ev
    have th : H.X.thOf e=some t := by simp [thOf,ev]
    have plain : H.X.Plain e := by simp [Plain,tcgen05,issueOf,ev]
    have rd : H.X.Reads e := by simp [Reads,acc?,ev,Op.reads]
    have hr : t.1.val%8 < 8 := by omega
    have hj := H.contract.bound t.1
    obtain ⟨w,M⟩ := D.mapping R hj hr hz hu ho (by
      intro s idx
      unfold Dispatch.launch at idx
      exact H.stream_exit th (by omega) (by omega) (.inr (by omega)))
    obtain ⟨s,m,store⟩ := M.store
    have idx := M.which
    unfold Dispatch.launch at idx
    have before := (M.entry.order hc rfl th plain (proxy_own ev)).1 (by omega)
    have diff : w≠e := by rw [H.own_launch store] at idx
                          exact H.prior_ne (u:=s) (by simp [thOf,store]) th (by omega)
    have fw := H.buffer_fp store hr
    have fe := H.buffer_fp ev hr
    have val : H.X.wv w = .num (H.field (t.1.val/48) (t.1.val%8) t.2.1.val (t.2.2.val%32) o) := by
      rw [wv,acc?,store]; rfl
    change v = .num (H.field _ _ _ _ o)
    rw [← show H.X.rv e = v by rw [rv,acc?,ev]; rfl,← val]
    refine H.ok.rv_eq rd ?_ (fw.trans fe.symm) (.inr ⟨_,8,val,?_,?_⟩)
    · intro l hl
      have mem := hl
      rw [In,fe] at hl
      obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp hl
      refine H.latest rd mem (put_word hr hb store) (not_init_own store) diff before ?_
      intro f wr ni hit
      have d := D.entry R hr (row_bound (H:=H) hj hr hz) hu ho hb wr ni hit
      rcases lt_trichotomy (H.X.launchAt f) (H.X.launchAt w) with lt|eq|gt
      · exact .inr (.inl ⟨by rintro rfl; omega,d.cause M.entry lt⟩)
      · exact .inl (d.same M.entry hu ho eq)
      have := d.idx
      exact .inr (.inr ((d.order hc rfl th plain (proxy_own ev)).2 (by omega)))
    · rw [fe]; exact AllReduce.globalBytes.eight H.graph
    rw [fe,AllReduce.globalBytes.length]
    exact M.small

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.answers
