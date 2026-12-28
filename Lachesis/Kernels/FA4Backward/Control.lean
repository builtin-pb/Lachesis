import Kernels.FA4Backward.Replies

/-! # Control that depends on rendezvous

In a stopped run only the first disputed answer is constrained. An
offer beyond it has a strictly greater ordinal. Thus to identify all
the offers at ordinal m, only answers at smaller ordinals are needed. -/

namespace Lachesis.Backward
open Front Exec Setup Warp Script Lachesis.Flow

variable {S : Launches} {H : History S} {t : S.Thread} {m i j n : Nat} {r : Record}
  {l : Place} {o : Offer} {ins : Offers} {A : Type} {s z : State}
  {p : Script A} {f : List A} {rs : List Record}

theorem Script.Quiet.noMeet (h : Quiet t r) (hm : MeetR r l o ins) : False := by
  obtain ⟨st,hs,he⟩ := hm.mem
  rcases h with rfl|⟨_,v,hv,hx⟩
  · cases hs
  rw [hv,List.mem_singleton] at hs
  subst st
  obtain ⟨_,_,_,_,_,ha⟩ := hx _ he
  cases ha

theorem Script.Reads.of_meet {k g bs cs}
    (h : p.Reads t m f bs rs k g cs) (hr : r ∈ rs)
    (hm : MeetR r l o ins) : ∃ a v, p.shape a v r := by
  induction h with
  | nil => cases hr
  | quiet q _ _ ih =>
    rcases List.mem_cons.mp hr with rfl|h'
    · exact (q.noMeet hm).elim
    exact ih h'
  | act h _ _ _ ih =>
    rcases List.mem_cons.mp hr with rfl|h'
    · exact ⟨_,_,h⟩
    exact ih h'

namespace Slots

/-- All offers observed at this counter have a particular form. -/
def Form (H : History S) (t : S.Thread) (m : Nat) (shape : S.Thread → Nat → Record → Prop) :=
  ∀ ⦃v : S.Thread⦄ ⦃i : Nat⦄ ⦃r : Record⦄ ⦃o ins⦄, (H.runs v)[i]? = some r →
    H.Present v i → MeetR r ((S.prog.env t).meet full m) o ins → shape v m r

variable (program : S.Thread → Script A) (shape : S.Thread → Nat → Record → Prop)

/-- A disputed control answer in a covered record must concern a
full-mask rendezvous. Check the record occurrence first, so a control
load can be discharged directly from the execution. -/
structure Uniform (H : History S) (κ : Nat) : Prop where
  walk : ∀ t : S.Thread, t.1.val = κ → ∃ n f,
    Sim (S.prog.env t) (fun _ _ => True) ((program t).plan t) n (S.prog.env t).start (f,[])
  seen : ∀ ⦃t : S.Thread⦄, t.1.val = κ → ∀ ⦃a k r m o ins⦄,
    (program t).shape a k r → MeetR r ((S.prog.env t).meet full m) o ins → shape t m r
  bad : ∀ ⦃t : S.Thread⦄, t.1.val = κ → ∀ ⦃a k r⦄,
    (program t).shape a k r → ¬(program t).reply a k r →
    ∀ i, (H.runs t)[i]? = some r → H.Covered t i →
      ∃ m o ins, MeetR r ((S.prog.env t).meet full m) o ins ∧ ¬ Form H t m shape

variable {program shape} {κ : Nat}

theorem first (D : Setup S) (u : Uniform program shape H κ)
    (ht : t.1.val = κ) (hr : (H.runs t)[i]? = some r) (he : H.Present t i)
    (hm : MeetR r ((S.prog.env t).meet full m) o ins)
    (prev : ∀ k < m, Form H t k shape) : shape t m r := by
  obtain ⟨n,f,sim⟩ := u.walk t ht
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨pre,post,k,g,cs,eq,_,reads,last⟩ := follow sim run
  rcases lt_trichotomy i pre.length with lt | eqi | gt
  · rw [eq,List.getElem?_append_left lt] at hr
    obtain ⟨a,b,h⟩ := reads.of_meet (List.mem_of_getElem? hr) hm
    exact u.seen ht h hm
  · rw [eq,eqi,List.getElem?_append_right le_rfl,Nat.sub_self] at hr
    cases last with
    | more | exited => cases hr
    | field h _ =>
      cases hr
      exact (Script.Quiet.noMeet (t:=t) (.inr h) hm).elim
    | wrong h _ =>
      cases hr
      exact u.seen ht h hm
  have hc := he.before gt
  have pos : (H.runs t)[pre.length]? = post[0]? := by
    rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases last with
  | more | exited =>
    rw [eq,List.append_nil,List.getElem?_eq_none (by omega)] at hr; cases hr
  | field _ hn => exact (hn (Fields.heard H D pos (fun h => hc h))).elim
  | wrong h hn =>
    obtain ⟨m₀,o₀,ins₀,h₀,no⟩ := u.bad ht h hn _ pos hc
    apply (no (prev m₀ ?_)).elim
    rw [shuffle_slot] at h₀ hm
    exact order pos h₀ hr hm gt

theorem Uniform.all (D : Setup S) (u : Uniform program shape H κ) (ht : t.1.val = κ)
    (m : Nat) : Form H t m shape := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v i r o ins hr he hm
    rw [shuffle_slot] at hm
    obtain ⟨hv,bc,bw⟩ := loc hr hm
    have eq (k : Nat) : (S.prog.env v).meet full k = (S.prog.env t).meet full k := by
      rw [shuffle_slot,shuffle_slot,hv,bc,bw]
    apply first D u (hv.trans ht) hr he (m:=m) (o:=o) (ins:=ins)
    · rwa [eq,shuffle_slot]
    intro k lt
    unfold Form
    rw [eq]
    exact ih k lt

theorem Uniform.reply (D : Setup S) (u : Uniform program shape H κ) (ht : t.1.val = κ)
    {a} (hr : (H.runs t)[i]? = some r) (hc : H.Covered t i)
    (h : (program t).shape a m r) : (program t).reply a m r := by
  by_contra hn
  obtain ⟨k,_,_,_,bad⟩ := u.bad ht h hn i hr hc
  exact bad (u.all D ht k)

end Slots
end Lachesis.Backward
#print axioms Lachesis.Backward.Slots.Uniform.reply
