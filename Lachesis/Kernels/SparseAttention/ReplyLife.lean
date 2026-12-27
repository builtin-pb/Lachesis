import Kernels.SparseAttention.ReplyExit
import Kernels.SparseAttention.CancelRetry
import Kernels.SparseAttention.StartPath

/-! # Both writes of each cancellation unit finish before the scheduler exits -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
  {C : Clock H H.start} {o c i j p n : Nat} {e f : H.E} {b : Bool}

variable {x : Nat} {s w z : H.E} {v : Val}

private theorem after_start (C : Clock H H.start) (past : H.Past t i)
    (pos : 0 < ((H.runs t).take i).countP (heard t.1)) : H.start t ≤ i := by
  by_contra! early
  have zero : ((H.runs t).take i).countP (heard t.1) = 0 := by
    apply List.countP_eq_zero.mpr
    intro r hr
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_take] at lt
    rw [List.getElem?_take_of_lt (by omega)] at hj
    suffices heard t.1 r = false by simp [this]
    apply not_heard
    rintro ⟨m,u,v,rfl⟩
    rcases (C.pre (past.mono (by omega)) (by omega) hj).2 with h|⟨_,h⟩
    · have mem : sm t.1 229624 ∈ mb t.1 229624 := by rw [mb,mem_word]; omega
      exact h.1 _ (.head _) _ (.head _) _ _ mem (.inl (by decide))
    simp [Shield.waitRec,initRec] at h
  omega


theorem Request.exit_signal (h : C.Request t i n x s)
    (he : (k.prog d).Executes H.runs H.X) (paths : H.Paths) :
    ∃ j z a u, H.X.ev z = .own t (t,j) 0 .exit ∧
      H.X.ev a = .unit s (.signal (mb t.1 229624) (.mb 0 (-16)) u) ∧ H.X.BasePath a z := by
  have live : H.runs t ≠ [] := by
    obtain ⟨_,hr⟩ := h.rec_
    intro nil
    simp [nil] at hr
  obtain ⟨j,z,hz,count⟩ := scheduler_exit he paths h.hw live
  have past := H.past_of hz
  have low := (List.getElem?_eq_some_iff.mp h.answer.1).1
  obtain ⟨_,_,eq,ho⟩ := H.own hz
  cases eq
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp ho
  have site : C.Site t j := ⟨past,after_start C past (by omega),(List.getElem?_eq_some_iff.mp hr).1⟩
  rw [site.heard] at count
  obtain ⟨u,l,y,s',a,w,hc,h',ha,path,_⟩ := waited_for (n := n) site
    (by omega) hz (by simp [tcgen05,hz])
  obtain ⟨rfl,_⟩ := h.eq h' hc.symm
  exact ⟨j,z,a,w,hz,ha,path⟩


theorem within {l : Loc} (C : Clock H H.start)
    (he : (k.prog d).Executes H.runs H.X) (paths : H.Paths) (cancel : H.X.CancelIn w l) :
    H.X.InLifetime (H.X.home l) w := by
  obtain ⟨hl,s,x,hw,hs⟩ := cancel
  obtain ⟨z,ev⟩ : ∃ z, H.X.ev w = .unit s z := by
    unfold issueOf at hw
    split at hw
    · cases hw;exact ⟨_,by assumption⟩
    · cases hw
  obtain ⟨t,i,r,y,u,j,a,hy,hr,hm,eq⟩ := unit_at ev
  obtain rfl : y = .issue (.tryCancel x) := by
    cases y <;> simp [asyncOp,hy] at hs
    rw [hs]
  obtain ⟨n,h⟩ := C.issued hy
  obtain ⟨_,hx⟩ := h.rec_
  rw [hx] at hr
  cases hr
  obtain ⟨m,f,b,v,hf,hb,path⟩ := h.exit_signal he paths
  have local_ : H.X.home l = t.1.val := by
    have hlo : l ∈ a.fp := by rw [← eq.fp.1];simpa [Exec.In,Exec.fp,ev] using hl
    rcases u with _|u <;> rcases j with _|_|j <;> simp [Shield.askRec] at hm
    all_goals
      subst a
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hlo
      obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
      rw [home]
      rfl

  rw [local_]
  refine ⟨⟨s,⟨_,_,_,_,hy⟩,H.graph.own_cta hy,.inr (.single (.inl (.inr (.inl hw))))⟩,
    f,⟨_,_,_,hf⟩,H.graph.own_cta hf,.inl ?_⟩
  rcases u with _|u <;> rcases j with _|_|j <;> simp [Shield.askRec] at hm
  · subst a
    rw [eq.write] at ev
    have completed : H.X.CompletedBy w b :=
      ⟨by simp [Exec.obj,acc?,ev,Op.obj],.inl ⟨⟨s,hw,by simp [issueOf,hb]⟩,
        by simp [Exec.obj,acc?,hb,Access.signal,Op.obj,Upd.obj]⟩⟩
    exact completed.reach.path path
  · subst a
    rw [eq.signal] at ev
    obtain rfl := one_unit ev hb hy hx rfl
    exact path.reach

end Lachesis.SparseAttention.CLC.Clock
#print axioms Lachesis.SparseAttention.CLC.Clock.within

