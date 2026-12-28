import Kernels.FA4Backward.Post.Addresses
import Kernels.FA4Backward.Barrier
import Kernels.FA4Backward.Control

/-! # Control of the converter warps

The first shuffle broadcasts the shared base. Every lane must offer
1024. The remaining slots carry barrier names. For the shuffle, recover
the offers from the arrivals counted by the wait, including in a stalled
execution where an arbitrary record need not be present in the graph. -/

namespace Lachesis.Backward.Post
open Front Setup Warp Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread} {H : History S}
  {m i : Nat} {r : Record} {l : Place} {o : Offer} {ins : Offers}

def Broadcast (r : Record) : Prop :=
  ∀ l o ins, (r.own[0]?).bind (·[0]?) = some (.meet l o ins) →
    ∀ j : Fin 32, ins j = some ⟨o.site,1024⟩

theorem Broadcast.shfl (h : Broadcast r) : ShflReply r :=
  fun l o ins he j => ⟨1024,h l o ins he j⟩

theorem Broadcast.value {pc y q u} (h : Broadcast (shuffleRecord (S:=S) t m pc y q u))
    (j : Fin 32) : u.ins j = some ⟨pc,1024⟩ :=
  h _ _ _ shuffle_head j

def broadcastSite (x : Grad) := if x = .q then 12 else 11

/-- PC, barrier name and count operand. The count at the last barrier
is omitted in both texts. -/
def barSpec (x : Grad) (m : Nat) : Nat × BarId × Nat :=
  if x = .q then (if m = 1 then (340,8,128) else (341,0,0)) else (300,0,0)

def meeting (x : Grad) (t : S.Thread) (m : Nat) (r : Record) : Prop :=
  if m = 0 then ∃ u, r = shuffleRecord t m (broadcastSite x) 1024 0 u
  else (m = 1 ∨ x = .q ∧ m = 2) ∧
    ∃ u, r = barRecord t m (barSpec x m).1 (barSpec x m).2.1 (barSpec x m).2.2 u

theorem meeting.offer (h : meeting x t m r) (he : MeetR r l o ins) :
    l = (S.prog.env t).meet full m ∧
      o = (if m = 0 then ⟨broadcastSite x,1024⟩ else ⟨(barSpec x m).1,(barSpec x m).2.1.val⟩) := by
  unfold meeting at h
  by_cases z : m = 0
  · rw [ite_eq_left z] at h ⊢
    obtain ⟨_,rfl⟩ := h
    exact ⟨(Slots.offer he).1,(Slots.offer he).2.1⟩
  rw [ite_eq_right z] at h ⊢
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨(bar_offer he).1,(bar_offer he).2.1⟩

theorem meeting.head (h : meeting x t m r) :
    ∃ o ins, MeetR r ((S.prog.env t).meet full m) o ins := by
  unfold meeting at h
  split at h
  · obtain ⟨_,rfl⟩ := h
    exact ⟨_,_,0,0,shuffle_head⟩
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨_,_,0,0,bar_head⟩

theorem Active.post_block (h : Active D x t) : (job t).ℓ.block = (128,1,1) := by
  cases x with
  | q => rw [D.dq t h.launch]; exact D.inv.dq.shape.2.1
  | k => rw [D.dk t h.launch]; exact D.inv.dk.shape.2.1
  | v => rw [D.dv t h.launch]; exact D.inv.dv.shape.2.1

theorem align (form : Slots.Form H t 0 (meeting x)) :
    Slots.Aligned H t.1 (block t) (warp t) 0 (broadcastSite x) := by
  intro v i r o ins hr he hm
  rw [← shuffle_slot] at hm
  have shape := form hr he hm
  rw [meeting,ite_eq_left rfl] at shape
  obtain ⟨u,rfl⟩ := shape
  exact ⟨_,_,_,rfl⟩

/-- As in `Slots.answered`, each lane has a real arrival. Keep the
arrival's event as evidence of presence for `Form`, which forces the
word offered by that particular thread. -/
theorem broadcast {u : Told} (h : Active D x t) (ok : H.Sound)
    (hr : (H.runs t)[i]? = some (shuffleRecord t 0 (broadcastSite x) 1024 0 u))
    (hc : H.Covered t i) (form : Slots.Form H t 0 (meeting x)) :
    Broadcast (shuffleRecord (S:=S) t 0 (broadcastSite x) 1024 0 u) := by
  have hw : (job t).ℓ.nthreads % 32 = 0 := by rw [KLaunch.nthreads,h.post_block]; rfl
  have a := align form
  have yes := Slots.ready ok a hr hc
  have waited : ownAt H.runs t i 1 0 = some (.acc ⟨[(S.prog.env t).meet full 0],
      .read .weak (.wait (.reached 32)) (u.own 1)⟩) := by
    rw [ownAt,hr,shuffleRecord]
    conv => rhs; rw [← History.full_peers hw]
    simp only [yes,↓reduceIte]
    split <;> rfl
  obtain ⟨e,he⟩ := hc waited
  rw [shuffle_slot] at he
  intro l o ins head j
  rw [shuffle_head] at head
  obtain ⟨rfl,rfl,rfl⟩ := Ev.meet.inj (Option.some.inj head)
  obtain ⟨b,hb,hj⟩ := Slots.lanes D a he j
  obtain ⟨v,n,y,q,w,hn,eq,hl,ev⟩ := Slots.arrival D a hb
  have slot := eq.trans (shuffle_slot t 0).symm
  have met : MeetR (shuffleRecord v 0 (broadcastSite x) y q w)
      ((S.prog.env t).meet full 0) ⟨broadcastSite x,y % 2^32⟩ w.ins :=
    ⟨0,0,by rw [← slot]; exact shuffle_head⟩
  have shape := form hn ⟨b,_,_,ev⟩ met
  rw [meeting,ite_eq_left rfl] at shape
  obtain ⟨_,same⟩ := shape
  exact shuffle_from H.issued.2.1 hr (hn.trans (congrArg some same)) slot (hl.symm.trans hj)

theorem resolve (h : Active D x t) (ok : H.Sound) (shape : meeting x t m r)
    (hr : (H.runs t)[i]? = some r) (hc : H.Covered t i)
    (form : Slots.Form H t m (meeting x)) :
    if m = 0 then Broadcast r else BarReply r := by
  by_cases z : m = 0
  · subst m
    rw [meeting,ite_eq_left rfl] at shape
    rw [ite_eq_left rfl]
    obtain ⟨_,rfl⟩ := shape
    exact broadcast h ok hr hc form
  rw [meeting,ite_eq_right z] at shape
  rw [ite_eq_right z]
  obtain ⟨_,_,rfl⟩ := shape
  refine bar_covered ok hr hc ?_
  intro v n s o ins hs hv hm
  have same := ((form hs hv hm).offer hm).2
  rwa [ite_eq_right z] at same

/-- To verify a concrete script, classify its actions once. A normal
action has no meeting and always accepts. For a collective it suffices
to supply its slot and the reply condition for that slot. -/
theorem uniform_of_actions {A : Type} (D : Setup S) (x : Grad) (p : S.Thread → Script A)
    (ok : H.Sound)
    (walk : ∀ t : S.Thread, Active D x t → ∃ n f,
      Sim (S.prog.env t) (fun _ _ => True) ((p t).plan t) n (S.prog.env t).start (f,[]))
    (actions : ∀ ⦃t : S.Thread⦄, Active D x t → ∀ ⦃a k r⦄, (p t).shape a k r →
      ((p t).reply a k r ∧ ∀ l o ins, ¬MeetR r l o ins) ∨
      (meeting x t k r ∧ ((if k = 0 then Broadcast r else BarReply r) → (p t).reply a k r))) :
    Slots.Uniform p (meeting x) H (launchId x) where
  walk t ht := walk t ⟨ht⟩
  seen := by
    intro t ht a k r m o ins hs hm
    rcases actions (t:=t) ⟨ht⟩ hs with ⟨_,none⟩ | ⟨shape,_⟩
    · exact (none _ _ _ hm).elim
    have eq := (shape.offer hm).1
    simp only [shuffle_slot,Prod.mk.injEq,Loc.meet.injEq,true_and] at eq
    subst m
    exact shape
  bad := by
    intro t ht a k r hs no i hr hc
    rcases actions (t:=t) ⟨ht⟩ hs with ⟨yes,_⟩ | ⟨shape,accept⟩
    · exact (no yes).elim
    obtain ⟨o,ins,hm⟩ := shape.head
    refine ⟨k,o,ins,hm,?_⟩
    intro form
    exact no (accept (resolve (D:=D) (x:=x) (t:=t) ⟨ht⟩ ok shape hr hc form))

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.resolve
#print axioms Lachesis.Backward.Post.uniform_of_actions
