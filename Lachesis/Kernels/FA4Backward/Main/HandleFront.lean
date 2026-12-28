import Kernels.FA4Backward.Main.Issuer
import Kernels.FA4Backward.Indexed

/-! # What precedes the first return of the Tensor Memory handle

The issuer warp's slot 7 is the sync before the handle load. An
untrusted continuation after such a load cannot offer at or before
that slot. Resolve those slots in the same induction as Slots.first,
leaving later offers in warp twelve entirely unrestricted.
-/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Warp Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
  {i k m : Nat} {r : Record} {a : Act} {o : Offer} {ins : Offers}

def granted (D : Setup S) (t : S.Thread) :=
  prologue D t ++ [firstAction t,Act.alloc t]

def front (D : Setup S) (t : S.Thread) :=
  granted D t ++ [Act.barrier t 762 5 416 true]

structure Paths (D : Setup S) (f : S.Thread → List Act)
    (finish : S.Thread → List Record → Prop) : Prop where
  walk : ∀ t : S.Thread, Active D t → ∃ n, Sim (S.prog.env t) (fun _ _ => True)
      ((script t (finish t)).plan t) n (S.prog.env t).start (f t,[])
  agree : ∀ t u : S.Thread, Active D t → SameWarp t u → route f t = route f u
  issuer : ∀ t : S.Thread, Active D t → warp t = 12 →
    ∃ g, f t = front D t ++ .handle :: g
  others : ∀ t : S.Thread, Active D t → warp t ≠ 12 → Act.handle ∉ f t

theorem Paths.run (P : Paths D f finish) (h : Active D t) :
    ∃ n, Sim (S.prog.env t) (fun _ _ => True)
        ((schedule f finish t).plan t) n (S.prog.env t).start (f t,[]) := by
  obtain ⟨n,w⟩ := P.walk t h
  exact ⟨n,reindex (fun _ => rfl) w rfl⟩

open Init in
theorem front_info (D : Setup S) (t : S.Thread) (hw : warp t = 12) :
    Act.handle ∉ front D t ∧
      ((granted D t).map (script t (fun _ => True)).meetings).sum = 7 := by
  by_cases e : lane t = leader D t <;>
    simp [front,granted,prologue,headerActs,loader,Init.program,Init.init,Init.meeting,picked,gate,hw,e,fixed,elect,together,firstAction,
      Act.alloc,Alloc.request,Act.barrier,script,point]

private theorem equalPoint {p : Point} (b : shape t a k r) (eq : point a = some p) :
    p.form t k r := by
  cases a with
  | handle | localStep => cases eq
  | broadcast => cases eq; exact b
  | check => cases eq; exact b.2

private theorem named (hs : (schedule f finish t).shape a k r)
    (hm : MeetR r ((S.prog.env t).meet full m) o ins) : meeting f t m r := by
  obtain ⟨h,index⟩ := hs
  cases e : point a with
  | none =>
    cases a with
    | handle =>
      obtain ⟨_,rfl⟩ := h
      obtain ⟨st,hst,he⟩ := hm.mem
      obtain rfl := List.mem_singleton.mp hst
      simp at he
    | localStep => exact (h.2 _ _ _ hm).elim
    | broadcast | check => cases e
  | some p =>
    have form := equalPoint h e
    have eq := Point.slot form hm
    simp only [shuffle_slot,Prod.mk.injEq,Loc.meet.injEq,true_and] at eq
    subst m
    exact ⟨p,index _ e,form⟩

private theorem Paths.bad (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (hs : (schedule f finish t).shape a k r) (no : ¬answer t a r)
    (hr : (H.runs t)[i]? = some r) (hc : H.Covered t i) (ne : a ≠ .handle) :
    (∃ o ins, MeetR r ((S.prog.env t).meet full k) o ins) ∧
    ¬ Slots.Form H t k (meeting f) := by
  obtain ⟨hs,index⟩ := hs
  have notReply : ¬∀ p, point a = some p → p.reply r := by
    cases a with
    | handle => exact (ne rfl).elim
    | localStep | broadcast | check => exact no
  obtain ⟨p,ne⟩ := not_forall.mp notReply
  obtain ⟨e,bad⟩ := not_imp.mp ne
  have form := equalPoint hs e
  refine ⟨Point.head form,?_⟩
  intro group
  apply bad
  refine Point.resolve h ok hr hc form ?_
  intro u j q o ins hu pe hm
  obtain ⟨p',atU,shape'⟩ := group hu pe hm
  rw [shuffle_slot] at hm
  obtain ⟨launch,blockEq,warpEq⟩ := Slots.loc hu hm
  rw [← P.agree t u h ⟨launch.symm,blockEq.symm,warpEq.symm⟩,index p e] at atU
  cases atU
  exact shape'

def Early (t : S.Thread) (m : Nat) := warp t ≠ 12 ∨ m < 8

/-- Before any occurrence of .handle there must already be a successful
slot 7. This uses no fact about the suffix of the issuer. -/
theorem Paths.beyond (P : Paths D f finish) (h : Active D t)
    {pre post cs g}
    (eq : H.runs t = pre ++ post)
    (path : (schedule f finish t).Reads t 0 (f t) [] pre k (.handle::g) cs)
    (hr : (H.runs t)[i]? = some r) (hm : MeetR r ((S.prog.env t).meet full m) o ins)
    (lt : pre.length < i) : ¬Early t m := by
  obtain ⟨acts,log,pos,seq,_,_,entries⟩ := path.positions
  have hw : warp t = 12 := by
    by_contra nw
    apply P.others t h nw
    rw [seq]
    simp
  obtain ⟨rest,q⟩ := P.issuer t h hw
  have le : (front D t).length ≤ acts.length := by
    by_contra! lt
    have member : (front D t)[acts.length]? = some .handle := by
      rw [← show (front D t ++ .handle :: rest)[acts.length]? = _ from
          List.getElem?_append_left lt,← q,seq,
        List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    exact (front_info D t hw).1 (List.mem_of_getElem? member)
  have same : acts.take (granted D t).length = granted D t := by
    have mx := congrArg (List.take (granted D t).length) (seq.symm.trans q)
    simp only [front,List.length_append,List.length_singleton] at le
    rw [List.take_append_of_le_length (by omega),front,List.append_assoc,List.take_left] at mx
    exact mx
  have atBar : acts[(granted D t).length]? = some (.barrier t 762 5 416 true) := by
    simp only [front,List.length_append,List.length_singleton] at le
    rw [← show (acts ++ .handle :: g)[(granted D t).length]? = _ from
        List.getElem?_append_left (by omega),← seq,q,front,
      List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨q',_,hx,hs,_⟩ := entries.seen _ _ atBar
  have mp : 0 + ((acts.take (granted D t).length).map (schedule f finish t).meetings).sum = 7 := by
    rw [Nat.zero_add,same]
    exact (front_info D t hw).2
  rw [mp] at hs
  obtain ⟨u,head⟩ := Checks.head hs.1.2
  have jp := (List.getElem?_eq_some_iff.mp hx).1
  have hx' : (H.runs t)[pos (granted D t).length]? = some q' := by
    rwa [eq,List.getElem?_append_left jp]
  rw [shuffle_slot] at head hm
  have ord := Slots.order hx' head hr hm (jp.trans lt)
  rintro (no|small)
  · exact no hw
  omega

private theorem Paths.first (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (hr : (H.runs t)[i]? = some r) (he : H.Present t i)
    (hm : MeetR r ((S.prog.env t).meet full m) o ins) (early : Early t m)
    (prev : ∀ k < m, Slots.Form H t k (meeting f)) : meeting f t m r := by
  obtain ⟨_,sim⟩ := P.run h
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨pre,post,k,g,cs,eq,_,reads,last⟩ := follow sim run
  rcases lt_trichotomy i pre.length with lt | eqi | gt
  · rw [eq,List.getElem?_append_left lt] at hr
    obtain ⟨_,_,hs⟩ := reads.of_meet (List.mem_of_getElem? hr) hm
    exact named hs hm
  · rw [eq,eqi,List.getElem?_append_right le_rfl,Nat.sub_self] at hr
    cases last with
    | more | exited => cases hr
    | field hs _ =>
      cases hr
      exact (Script.Quiet.noMeet (t:=t) (.inr hs) hm).elim
    | wrong hs _ =>
      cases hr
      exact named hs hm
  have hc := he.before gt
  have pos : (H.runs t)[pre.length]? = post[0]? := by
    rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases last with
  | more | exited =>
    rw [eq,List.append_nil,List.getElem?_eq_none (by omega)] at hr; cases hr
  | field _ hn => exact (hn (Fields.heard H D pos (fun e => hc e))).elim
  | @wrong a _ _ _ _ hs hn =>
    have ne : a ≠ .handle := by
      intro x
      subst a
      exact P.beyond h eq reads hr hm gt early
    obtain ⟨⟨o₀,ins₀,h₀⟩,no⟩ := P.bad ok h hs hn pos hc ne
    apply (no (prev k ?_)).elim
    rw [shuffle_slot] at h₀ hm
    exact Slots.order pos h₀ hr hm gt

theorem Paths.all (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (early : Early t m) : Slots.Form H t m (meeting f) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v i r o ins hr he hm
    rw [shuffle_slot] at hm
    obtain ⟨hv,bc,bw⟩ := Slots.loc hr hm
    have eq (k : Nat) : (S.prog.env v).meet full k = (S.prog.env t).meet full k := by
      rw [shuffle_slot,shuffle_slot,hv,bc,bw]
    apply P.first ok ⟨hv.trans h.launch⟩ hr he (m:=m) (o:=o) (ins:=ins)
    · rwa [eq,shuffle_slot]
    · unfold Early
      rwa [bw]
    intro k lt
    unfold Slots.Form
    rw [eq]
    apply ih k lt
    exact early.imp_right (Nat.lt_trans lt)

theorem Paths.reply (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (hs : (schedule f finish t).shape a k r)
    (hr : (H.runs t)[i]? = some r) (hc : H.Covered t i)
    (early : Early t k) (ne : a ≠ .handle) : answer t a r := by
  by_contra no
  exact (P.bad ok h hs no hr hc ne).2 (P.all ok h early)

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.Paths.reply
