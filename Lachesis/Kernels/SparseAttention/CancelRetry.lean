import Kernels.SparseAttention.CancelOrder

/-! # No request after observing a refusal

One scheduler issues all a CTA's requests. In a prefix of its path
the first failed answer has no successor. Each earlier request
preceded that one, hence also the write and the read of the failure. -/

namespace Lachesis.SparseAttention
open Front Flow Exec
variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
    {t : Thread k} {i j raw : Nat} {r : Rec}

theorem Jobs.failed_last {row : Nat} {xs : List Nat} (jobs : Jobs k row xs)
    (atp : xs[i]? = some raw) (failed : clcAnswer k.clusters raw = some none) :
    i+1 = xs.length := by
  induction jobs generalizing i with
  | stop _ _ =>
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp atp
    rw [List.length_singleton] at hi ⊢
    omega
  | next _ ans _ _ ih =>
    cases i with
    | zero =>
      cases atp
      rw [ans] at failed
      cases failed
    | succ i =>
      rw [List.length_cons]
      exact congrArg Nat.succ (ih (i := i) atp)

theorem Setup.request_ordinal (h : Setup k d) (hw : wp t = 9) (hl : ln t = 8)
    {ts : List (Option Tree.Item)} {q soft : Tree} {m n : Nat}
    (path : (Tree.plan (env k d t)).Path m (Tree.prologue t (Tree.dispatch t
      (tasks k runs t.1) soft)) (runs t) ts n q)
    (hr : (runs t)[i]? = some r) (ha : askOf r = some raw) :
    (tasks k runs t.1)[((runs t).take i).countP (fun r => (askOf r).isSome)]? = some raw := by
  rcases (Tree.records path).2 i r hr with ⟨_,rfl⟩|⟨x,hi,rfl,_⟩
  · cases ha
  obtain ⟨_,he,_,next,pre,_⟩ := Tree.position path hi
  exact h.task_of_request hw hl hr ha rfl (Tree.scheduler_phase hw hl pre he ha).1

namespace CLC.Clock
open Shield
variable {H : History k d} {start : Thread k → Nat} {C : Clock H start}
  {a e w rd : H.E} {n p : Nat}

theorem issued (C : Clock H start) (he : H.X.ev a = .own t (t,i) p (.issue (.tryCancel raw))) :
    ∃ n, C.Request t i n raw a := by
  obtain ⟨_,j,eq,ho⟩ := H.own he
  cases eq
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp ho
  have no : ¬r.NoCancel := by
    intro h
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hm
    exact h st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx)
  have past := H.past_of he
  have le : start t ≤ i := le_of_not_gt fun lt => no (C.pre past lt hr).1
  have site : C.Site t i := ⟨past,le,(List.getElem?_eq_some_iff.mp hr).1⟩
  rcases site.classified hr with ⟨_,hn,_⟩ | ⟨n,m,_,hh,h,_⟩
  · exact (no hn).elim
  cases h <;> rcases p with _|_|p <;> rcases j with _|j <;>
    simp [waitRec,askRec,fenceRec,arriveRec,toldRec] at hm
  exact ⟨n,hh,by assumption,he⟩

private theorem footprint (h : C.Contact t i e) :
    ∃ o n, H.X.fp e = smBytesAt t.1 o n := by
  cases h with
  | init h => exact ⟨_,8,h.fp⟩
  | seat h => exact ⟨_,8,h.fp⟩
  | @look b _ _ _ he | @wait b _ _ _ he =>
    refine ⟨offset b,8,?_⟩
    simp [Exec.fp,he,Ev.fp,tested,waited,mb]
  | tell _ _ he => exact ⟨230688,16,by simp [Exec.fp,he,Ev.fp,loaded]⟩
  | put _ _ _ he => exact ⟨230688,16,by simp [Exec.fp,he,asked]⟩

private theorem home {l : Loc} (h : C.Request t i n raw a) (hw : H.X.issueOf w = some a)
    (hn : ¬H.X.Reads w) (hrf : H.X.rf w l rd) (ht : H.X.IsThread rd) :
    H.X.ctaOf rd = t.1.val := by
  obtain ⟨z,he⟩ : ∃ z, H.X.ev w = .unit a z := by
    unfold Exec.issueOf at hw
    split at hw
    · cases hw; exact ⟨_,by assumption⟩
    · cases hw
  obtain ⟨u,j,r,y,l',j',b,ha,hr,hm,hz⟩ := unit_at he
  rw [h.issue] at ha
  cases ha
  obtain ⟨_,hx⟩ := h.rec_
  rw [hx] at hr
  cases hr
  have fp : H.X.fp w = smBytesAt t.1 230688 16 := by
    rcases l' with _|l' <;> rcases j' with _|_|j' <;> simp [askRec] at hm
    · subst b; rw [hz.write] at he; simp [Exec.fp,he]
    · subst b; rw [hz.signal] at he; simp [Reads,Exec.acc?,he,Access.signal,Op.reads] at hn
  obtain ⟨_,read,hw',hl⟩ := H.ok.wf.rf_wf _ _ _ hrf
  rw [Exec.In,fp,smBytesAt,List.mem_map] at hw'
  obtain ⟨x,hx,rfl⟩ := hw'
  rw [List.mem_range] at hx
  obtain ⟨u,q,p,y,hy⟩ := ht
  obtain ⟨j,_,rfl,_⟩ := H.own hy
  have hc : H.X.ctaOf rd = u.1.val := H.graph.own_cta hy
  rw [hc]
  cases y <;> simp [Reads,Exec.acc?,hy] at read
  have contact := C.own_contact hy (c := t.1) (p := 230688+x) (.inr (by omega))
    (by simpa [Exec.In,Exec.fp,hy,Ev.fp] using hl)
  obtain ⟨o,N,hfp⟩ := footprint contact
  rw [Exec.In,hfp,mem_word] at hl
  exact hl.1.symm

end CLC.Clock

theorem Setup.no_retry {H : History k d} {start : Thread k → Nat}
    (h : Setup k d) (A : CLC.Started H start)
    (schedule : ∀ t : Thread k, wp t = 9 → ln t = 8 → ∃ m soft ts n q,
      (Tree.plan (env k d t)).Path m (Tree.prologue t (Tree.dispatch t
        (tasks k H.runs t.1) soft)) (H.runs t) ts n q) :
    ¬H.X.RetryCancel := by
  rintro ⟨a,w,l,rd,b,hw,hn,rf,thread,ct,absent,t₁,q₁,j₁,x₁,t₂,q₂,j₂,x₂,
    first,failed,other,ne⟩
  obtain ⟨n₁,_,rfl,_⟩ := H.own first
  obtain ⟨n₂,_,rfl,_⟩ := H.own other
  obtain ⟨p₁,h₁⟩ := A.clock.issued first
  obtain ⟨p₂,h₂⟩ := A.clock.issued other
  have bc : H.X.ctaOf b = t₂.1.val := H.graph.own_cta other
  have tc : t₁.1 = t₂.1 := Fin.ext ((CLC.Clock.home h₁ hw hn rf thread).symm.trans (ct.trans bc))
  obtain rfl : t₁ = t₂ := Prod.ext tc (Fin.ext (h₁.hw.trans h₂.hw.symm))
  have wp9 : wp t₁ = 9 := by rw [wp,h₁.hw]
  have ln8 : ln t₁ = 8 := by rw [ln,h₁.hw]
  obtain ⟨_,_,_,_,_,path⟩ := schedule _ wp9 ln8
  have task {x i p} {a : H.E} (req : A.clock.Request t₁ i p x a) :
      (tasks k H.runs t₁.1)[p]? = some x := by
    obtain ⟨v,hr⟩ := req.rec_
    have hq := h.request_ordinal wp9 ln8 path hr (show askOf _ = some x from rfl)
    rw [req.hit.toSite.counts.2 req.hw,req.hit.last (by decide),
      show (7*p+2+4)/7 = p by omega] at hq
    exact hq
  obtain ⟨_,_,_,_,_,_,_,_,_,ans⟩ := H.graph
  rw [ans] at failed
  have last := (h.tasks_jobs H.issued.2.2 _).failed_last (task h₁) failed
  have lt : p₂ < p₁ := by
    have := (List.getElem?_eq_some_iff.mp (task h₂)).1
    have en : p₂ ≠ p₁ := by
      rintro rfl
      obtain rfl := h₁.hit.unique h₂.hit
      exact ne rfl
    omega
  obtain ⟨u,_,_,s',e,_,hc,req,signal,_,before⟩ := h₁.prior_signal lt
  obtain ⟨rfl,_⟩ := h₂.eq req hc.symm
  have prior : H.X.Before b e := .single (.inl (.inr (.inl (by simp [issueOf,signal]))))
  have issued : H.X.Before a w := .single (.inl (.inr (.inl hw)))
  have read : H.X.Before w rd := .single (.inr (.inr ⟨l,rf⟩))
  exact absent (.inr ((prior.trans before).trans (issued.trans read)))

end Lachesis.SparseAttention
