import Kernels.GatedDelta.ProtocolInjective

/-! # Every seat has an issuing instruction

Membership in a thread's complete projection does not imply that the
issue has been reached. Here the projection is used only to place the
missing seats of a blocked query in the schedule. -/

namespace Lachesis.GatedDelta.Protocol

def Supplies (lead : Nat → Nat) (n : Nat) (x : Channel) (b : Bool) (j u p : Nat) : Prop :=
  ∃ w < 12, ∃ l < 32, ∃ r, post r j x b p u ∈ body w l (decide (l = lead w)) n

def Uses (n : Nat) (x : Channel) (b : Bool) (j u : Nat) : Prop :=
  if x = .state then
    if b then j ≤ n ∧ u = 0 else j = 0 ∧ u = 0 ∨ j < n ∧ u = 1
  else j < n ∧ u < turns x

variable {lead : Nat → Nat} {n j p u : Nat} {x : Channel} {b : Bool}

private theorem pairOf (hn : n % 2 = 0) (hj : j < n) :
    ∃ a < n/2, j = 2*a ∨ j = 2*a+1 := ⟨j/2,by omega,by omega⟩

private theorem inverse_issue_at {y : Channel} {d : Bool} {v : Nat}
    (hn : n % 2 = 0) (hj : j < n) (hp : p < 128)
    (h : ∀ a, (j = 2*a ∨ j = 2*a+1) → ∃ r, post r j y d p v ∈ inverse p (2*a)) :
    Supplies lead n y d j v p := by
  obtain ⟨a,ha,e⟩ := pairOf hn hj
  obtain ⟨r,hr⟩ := h a e
  refine ⟨p/32,by omega,p%32,by omega,r,?_⟩
  simp only [body,show p/32 < 4 by omega,↓reduceIte,Nat.div_add_mod]
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,hr⟩

private theorem state_issue_at {y : Channel} {d : Bool} {v q : Nat}
    (hj : j < n) (hp : p < 128)
    (h : ∃ r, post r j y d q v ∈ state p j) :
    Supplies lead n y d j v q := by
  obtain ⟨r,hr⟩ := h
  refine ⟨4+p/32,by omega,p%32,by omega,r,?_⟩
  simp only [body,show ¬4+p/32 < 4 by omega,show 4+p/32 < 8 by omega,↓reduceIte,
    show 32*(4+p/32)+p%32-128=p by omega]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hr⟩))

private theorem first_issue_at {y : Channel} {d : Bool} {v : Nat}
    (hl : lead 8 < 32) (hn : n % 2 = 0) (hj : j < n)
    (h : ∀ a, (j = 2*a ∨ j = 2*a+1) → ∃ r, post r j y d p v ∈ first true (2*a)) :
    Supplies lead n y d j v p := by
  obtain ⟨a,ha,e⟩ := pairOf hn hj
  obtain ⟨r,hr⟩ := h a e
  refine ⟨8,by decide,lead 8,hl,r,?_⟩
  simp only [body,show ¬8 < 4 by decide,show ¬8 < 8 by decide,↓reduceIte,decide_true]
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,hr⟩

private theorem second_issue_at {y : Channel} {d : Bool} {v : Nat}
    (hl : lead 10 < 32) (hj : j < n)
    (h : ∃ r, post r j y d p v ∈ second true j) :
    Supplies lead n y d j v p := by
  obtain ⟨r,hr⟩ := h
  refine ⟨10,by decide,lead 10,hl,r,?_⟩
  simp only [body,show ¬10 < 4 by decide,show ¬10 < 8 by decide,show (10:Nat) ≠ 8 by decide,
    show (10:Nat) ≠ 9 by decide,↓reduceIte,decide_true]
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hr⟩

private theorem load_issue_at (hl : lead 9 < 32) (hj : j < n)
    (h : ∃ r, post r j x false p ∈ load true j) :
    Supplies lead n x false j 0 p := by
  obtain ⟨r,hr⟩ := h
  refine ⟨9,by decide,lead 9,hl,r,?_⟩
  simp only [body,show ¬9 < 4 by decide,show ¬9 < 8 by decide,show (9:Nat) ≠ 8 by decide,
    ↓reduceIte,decide_true]
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hr⟩

private theorem fetch_issue_at (hj : j < n) (hp : p < 32)
    (h : ∃ r, post r j x false p ∈ fetch p j) :
    Supplies lead n x false j 0 p := by
  obtain ⟨r,hr⟩ := h
  refine ⟨11,by decide,p,hp,r,?_⟩
  simp only [body,show ¬11 < 4 by decide,show ¬11 < 8 by decide,show (11:Nat) ≠ 8 by decide,
    show (11:Nat) ≠ 9 by decide,show (11:Nat) ≠ 10 by decide,↓reduceIte]
  by_cases early : j < 4
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),hr⟩)
  · refine List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨j-4,List.mem_range.mpr (by omega),?_⟩)
    rw [store,show j-4+4 = j by omega,ite_eq_left hj]
    exact List.mem_append_left _ hr

private theorem stateSupply (hl : lead 10 < 32) (use : Uses n .state b j u)
    (hp : p < (MbWord.mk .state b 0).mode.slots) :
    Supplies lead n .state b j u p := by
  cases b <;> simp [Uses,MbWord.mode,Channel.fullCount,Channel.backCount,
    Channel.parts,Exec.Ring.Mode.slots] at use hp
  · subst p
    rcases use with ⟨rfl,rfl⟩ | ⟨hj,rfl⟩
    · exact ⟨4,by decide,0,by decide,1,by simp [body,init]⟩
    · apply second_issue_at hl hj
      simp [second,post,wait]
  · obtain ⟨hj,rfl⟩ := use
    rcases hj.eq_or_lt with rfl | lt
    · refine ⟨4+p/32,by omega,p%32,by omega,pair j+1,?_⟩
      simp [body,finish,show ¬4+p/32 < 4 by omega,show 4+p/32 < 8 by omega,
        show 32*(4+p/32)+p%32-128=p by omega]
    · apply state_issue_at lt hp
      unfold state
      split <;> simp [post,wait]

local macro "sent" : tactic => `(tactic|
  (simp [post,wait,inverse,first,second,load,fill,fetch,exists_or] <;> omega))

set_option maxHeartbeats 1800000 in
theorem supplies (leadOK : ∀ w < 12, lead w < 32) (hn : n % 2 = 0)
    (use : Uses n x b j u) (back : b → x.paired)
    (hp : p < (MbWord.mk x b 0).mode.slots) : Supplies lead n x b j u p := by
  by_cases eq : x = .state
  · subst x
    exact stateSupply (leadOK _ (by decide)) use hp
  simp only [Uses,ite_eq_right eq] at use
  obtain ⟨hj,hu⟩ := use
  have La := leadOK 8 (by decide)
  have Lb := leadOK 10 (by decide)
  have Ll := leadOK 9 (by decide)
  cases x <;> cases b <;>
    simp [Channel.paired,MbWord.mode,Channel.fullCount,Channel.backCount,Channel.parts,
      Exec.Ring.Mode.slots,turns] at eq back hp hu
  all_goals try subst u
  all_goals try subst p
  · apply load_issue_at Ll hj
    sent
  · interval_cases p
    · apply first_issue_at La hn hj
      rintro a (rfl|rfl) <;> sent
    · apply second_issue_at Lb hj
      sent
  · apply load_issue_at Ll hj
    sent
  · interval_cases p
    · apply first_issue_at La hn hj
      rintro a (rfl|rfl) <;> sent
    · apply second_issue_at Lb hj
      sent
  · apply load_issue_at Ll hj
    sent
  · apply state_issue_at (p := 32*p) hj (by omega)
    unfold state
    split <;> sent
  · apply fetch_issue_at hj hp
    sent
  · by_cases small : p < 128
    · apply inverse_issue_at hn hj small
      rintro a (rfl|rfl) <;> sent
    · apply state_issue_at (p := p-128) hj (by omega)
      unfold state
      split <;> sent
  · apply fetch_issue_at hj hp
    sent
  · apply inverse_issue_at hn hj hp
    rintro a (rfl|rfl) <;> sent
  · apply second_issue_at Lb hj
    sent
  · apply state_issue_at hj hp
    unfold state
    split <;> sent
  · apply first_issue_at La hn hj
    rintro a (rfl|rfl) <;> sent
  · apply inverse_issue_at hn hj hp
    rintro a (rfl|rfl) <;> sent
  · apply second_issue_at Lb hj
    sent
  · apply state_issue_at hj hp
    unfold state
    split <;> sent
  · apply inverse_issue_at hn hj hp
    rintro a (rfl|rfl) <;> sent
  · apply second_issue_at Lb hj
    sent
  · apply inverse_issue_at hn hj hp
    rintro a (rfl|rfl) <;> sent
  · apply second_issue_at Lb hj
    sent
  · apply state_issue_at hj hp
    unfold state
    split <;> sent
  · apply state_issue_at hj hp
    unfold state
    split <;> sent
  · apply state_issue_at hj hp
    unfold state
    split <;> sent
  · apply state_issue_at hj hp
    unfold state
    split <;> sent
  · apply state_issue_at hj hp
    unfold state
    split <;> sent
  · refine ⟨11,by decide,p,hp,single j+47,?_⟩
    simp only [body,show ¬11 < 4 by decide,show ¬11 < 8 by decide,show (11:Nat) ≠ 8 by decide,
      show (11:Nat) ≠ 9 by decide,show (11:Nat) ≠ 10 by decide,↓reduceIte]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr hj,by simp [store]⟩)

end Lachesis.GatedDelta.Protocol
