import Kernels.SparseAttention.GuideProgram

/-! # The positions of allocation, relinquish and deallocation

The launch has three such meetings. The first two belong to warp two
before the first CTA barrier. The last is warp three's final meeting. -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m w i j r n c : Nat} {x : Call} {o : Offer} {ins : Offers}

private def workCalls (w n : Nat) : List Call :=
  if w < 8 then .fixed 2152 w :: gatherCalls n
  else if w = 8 then [.fixed 2430 0] else []

noncomputable def agenda (H : History k d) (t : Thread k) : List Call :=
  introCalls (wp t) ++
    if wp t < 4 then H.rowCalls t.1 (wp t) t.1 (initialMeetings t) (tasks k H.runs t.1)
    else workCalls (wp t) (tasks k H.runs t.1).length

theorem agenda_script (H : History k d) (t : Thread k) : H.Script t (H.agenda t) := by
  intro u hc hw
  rw [agenda,← hw,← hc,show initialMeetings t = initialMeetings u by unfold initialMeetings; rw [hw]]
  refine Ready.prologue ?_ _
  unfold Tree.dispatch
  split
  · exact Ready.soft
  unfold workCalls
  split
  · exact Ready.gather (by assumption)
  unfold Tree.producers
  by_cases h : wp u = 8
  · rw [ite_eq_right (by omega : wp u ≠ 9),ite_eq_left h,ite_eq_left h]
    exact Ready.issuer
  rw [ite_eq_right h,ite_eq_right h]
  split
  · exact Ready.warpNine
  · exact Ready.rotary

private theorem internal (hx : x ∈ H.loopCalls c w j n m) : 125 < x.pc ∧ x.pc < 2150 := by
  induction n generalizing j m with
  | zero =>
    rw [loopCalls] at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [Call.fixed]
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [Call.fixed]
    obtain ⟨l,_,h⟩ := List.mem_flatMap.mp hx
    unfold batchCalls sendCalls at h
    have bounds : 125 < Output.loadPC l ∧ Output.loadPC l+1 < 2150 ∧
        125 < Output.electPC l ∧ Output.electPC l < 2150 ∧
        125 < Output.syncPC l ∧ Output.syncPC l < 2150 := by
      rcases l with _|_|_|l <;> simp [Output.loadPC,Output.syncPC,Output.electPC]
    split_ifs at h <;> simp at h
    all_goals
      repeat' first | subst x | (rcases h with h|h)
    all_goals simp [Call.fixed] <;> omega
  | succ n ih =>
    rw [loopCalls] at hx
    rcases List.mem_append.mp hx with h|h
    swap
    · exact ih h
    unfold tileCalls at h
    rcases List.mem_append.mp h with h|h
    · unfold scoreCalls at h
      split at h <;> simp at h <;> rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [Call.fixed]
    rcases List.mem_cons.mp h with rfl|h
    · simp [Call.fixed]
    rcases List.mem_cons.mp h with rfl|h
    · simp [Call.fixed]
    unfold scaleCalls at h
    split at h
    · obtain ⟨l,lt,h⟩ := List.mem_flatMap.mp h
      rw [List.mem_range] at lt
      simp [stripCalls] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp [Call.fixed] <;> omega
    · cases h

private theorem final_only {xs : List Nat}
    (hx : (H.rowCalls c w r m xs)[i]? = some x) (special : x.pc ≤ 124 ∨ x.pc = 2150) :
    w = 3 ∧ x = .fixed 2150 (Nat.pair 512 0) ∧ i+1 = (H.rowCalls c w r m xs).length := by
  induction xs generalizing r m i with
  | nil =>
    rw [rowCalls] at hx ⊢
    split at hx
    · rename_i h
      rw [ite_eq_left h]
      cases i <;> simp at hx
      exact ⟨h,hx.symm,rfl⟩
    · simp at hx
  | cons v xs ih =>
    rw [rowCalls] at hx ⊢
    rw [List.length_append]
    rw [List.getElem?_append] at hx
    split at hx
    · have := internal (List.mem_of_getElem? hx); omega
    · obtain ⟨hw,eq,last⟩ := ih hx
      exact ⟨hw,eq,by omega⟩

private theorem work_at (mem : x ∈ workCalls w n) : 2150 < x.pc := by
  have all (g : Nat) : x ∈ gatherCalls g → 2150 < x.pc := by
    induction g with
    | zero => simp [gatherCalls]
    | succ g ih =>
      rw [gatherCalls]
      intro h
      rcases List.mem_cons.mp h with rfl|h
      · simp [Call.fixed]
      rcases List.mem_cons.mp h with rfl|h
      · simp [Call.fixed]
      · exact ih h
  unfold workCalls at mem
  split at mem
  · rcases List.mem_cons.mp mem with rfl|h
    · simp [Call.fixed]
    · exact all n h
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    simp [Call.fixed]
  · cases mem

private theorem early (hx : (introCalls w)[i]? = some x) (special : x.pc = 118 ∨ x.pc = 124 ∨ x.pc = 2150) :
    w = 2 ∧ ((i = 2 ∧ x = .fixed 118 (Nat.pair 512 (adr 229648))) ∨
      (i = 4 ∧ x = .fixed 124 0)) := by
  unfold introCalls grantCalls at hx
  split_ifs at hx <;> rcases i with _|_|_|_|_|_|i <;> simp at hx
  all_goals subst x; simp [Call.fixed] at special ⊢
  all_goals assumption

theorem allocator_at {r : Rec} (hr : (H.runs t)[i]? = some r) (past : H.Past t i)
    (hx : MeetR r (.meet t.1 (wp t) full m) o ins)
    (special : o.site = 118 ∨ o.site = 124 ∨ o.site = 2150) :
    (wp t = 2 ∧ ((m = 2 ∧ o = ⟨118,Nat.pair 512 (adr 229648)⟩) ∨ (m = 4 ∧ o = ⟨124,0⟩))) ∨
    (wp t = 3 ∧ o = ⟨2150,Nat.pair 512 0⟩ ∧ m+1 = (H.agenda t).length) := by
  obtain ⟨x,he,site,arg⟩ := (agenda_script H t).offers m hr hx past
  rw [site] at special
  rw [agenda,List.getElem?_append] at he
  split at he
  · obtain ⟨hw,⟨hm,rfl⟩|⟨hm,rfl⟩⟩ := early he special
    · exact .inl ⟨hw,.inl ⟨hm,by cases o; simp [Call.fixed] at site arg; simp [site,arg]⟩⟩
    · exact .inl ⟨hw,.inr ⟨hm,by cases o; simp [Call.fixed] at site arg; simp [site,arg]⟩⟩
  split at he
  · rename_i low
    obtain ⟨hw,rfl,last⟩ := final_only he (by omega)
    exact .inr ⟨hw,by cases o; simp [Call.fixed] at site arg; simp [site,arg],by
      rw [agenda,ite_eq_left low,List.length_append]; omega⟩
  have := work_at (List.mem_of_getElem? he)
  omega

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.allocator_at
