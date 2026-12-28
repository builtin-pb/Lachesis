import Kernels.FA4Backward.Main.HandleTailResume

/-! # Which answers are needed after the issuer reads its handle?

A possible bad handle affects exactly one meeting, the deallocation.
Prove agreement of offers at all *other* points. At deallocation
even a failing issue can only take the slot of the canonical free.
-/

namespace Lachesis.Backward.Main.Handle.Tail
open Front Setup Script Warp Lachesis.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
    {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
    {s z : State} {r : Record} {acts : List Act} {a : Act} {p : Point}
    {k i m : Nat} {o : Offer} {ins : Offers}

def site : Point → Nat
  | .broadcast pc _ | .check pc _ => pc

def Aligned (f : S.Thread → List Act) (t : S.Thread) (m : Nat) (r : Record) : Prop :=
  ∀ p, (route f t)[m]? = some p → site p ≠ 1609 → p.form t m r

private theorem site_eq (step : Valid (S.prog.env t) s r z) (hs : p.form t k r) :
    s.pc = site p := by
  cases p with
  | broadcast pc x =>
    obtain ⟨_,rfl⟩ := hs
    exact offered step (o:=⟨pc,x%2^32⟩) ⟨0,0,shuffle_head⟩
  | check =>
    obtain ⟨_,met⟩ := Checks.head hs
    exact offered step met

open private named from Kernels.FA4Backward.Main.HandleFront in
theorem aligned (hs : (schedule f finish t).shape a k r)
    (hm : MeetR r ((S.prog.env t).meet full m) o ins) : Aligned f t m r := by
  obtain ⟨_,atP,form⟩ := named hs hm
  intro p hp _
  cases atP.symm.trans hp
  exact form

open private equalPoint from Kernels.FA4Backward.Main.HandleFront in
theorem bad (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (step : Valid (S.prog.env t) s r z) (pc : s.pc ≠ 1609)
    (hs : (schedule f finish t).shape a k r) (no : ¬answer t a r)
    (hr : (H.runs t)[i]? = some r) (hc : H.Covered t i) (ne : a ≠ .handle) :
    (∃ o ins, MeetR r ((S.prog.env t).meet full k) o ins) ∧
    ¬ Slots.Form H t k (Aligned f) := by
  obtain ⟨hs,index⟩ := hs
  have notReply : ¬∀ p, point a = some p → p.reply r := by
    cases a with
    | handle => exact (ne rfl).elim
    | localStep | broadcast | check => exact no
  obtain ⟨p,ne⟩ := not_forall.mp notReply
  obtain ⟨e,wrong⟩ := not_imp.mp ne
  have form := equalPoint hs e
  refine ⟨Point.head form,?_⟩
  intro group
  apply wrong
  refine Point.resolve h ok hr hc form ?_
  intro u j q o ins hu pe hm
  have agree := group hu pe hm
  rw [shuffle_slot] at hm
  obtain ⟨launch,blockEq,warpEq⟩ := Slots.loc hu hm
  apply agree p
  · rw [← P.agree t u h ⟨launch.symm,blockEq.symm,warpEq.symm⟩]
    exact index p e
  exact fun eq => pc ((site_eq step form).trans eq)

open private named from Kernels.FA4Backward.Main.HandleFront in
theorem last (h : Active D t) (pos : s.pc = 1609)
    (walk : Going f finish t (correct s) acts) (actual : Next (S.prog.env t) s r z)
    (hm : MeetR r ((S.prog.env t).meet full m) o ins) : Aligned f t m r := by
  obtain ⟨v,_,same⟩ := (next_meets actual).2 _ _ _ hm
  rw [Slots.slot_eq,Slots.slot_eq] at same
  simp only [Prod.mk.injEq,Loc.meet.injEq] at same
  have count : m = s.meets := same.2.2.2.2
  have pc : (correct s).pc = 1609 := pos
  obtain ⟨q,y,valid⟩ := walk.active (by rw [pc,h.text.code rfl]; rfl)
  have fact := factsAt h pc rfl (g:=none) (op:=.dealloc (.reg 654) (.reg 1193)) rfl valid
  obtain ⟨o',ins',meet⟩ := fact.fires rfl rfl
  rw [maskAt_full (show (Instr.dealloc (.reg 654) (.reg 1193) : Instr Reg).mask =
    some (.imm full) from rfl)] at meet
  rcases walk.step valid with ⟨quiet,_⟩|⟨_,_,_,hs,_⟩
  · exact (quiet.noMeet meet).elim
  obtain ⟨p,atP,form⟩ := named hs meet
  intro p' hp ne
  rw [count] at hp
  have id : p = p' := Option.some.inj (atP.symm.trans hp)
  subst p'
  exact (ne ((site_eq valid form).symm.trans pc)).elim

open private extension prior stopped from Kernels.FA4Backward.Main.HandleFrontLog in
theorem frontOffer (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (hr : (H.runs t)[i]? = some r) (pe : H.Present t i)
    (hm : MeetR r ((S.prog.env t).meet full m) o ins) :
    Aligned f t m r ∨ ∃ n < i, Cut D H t n ∧ H.Covered t n := by
  obtain ⟨_,sim⟩ := P.run h
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨pre,post,_,g,_,eq,_,reads,last⟩ := follow sim run
  rcases lt_trichotomy i pre.length with lt|atEnd|gt
  · rw [eq,List.getElem?_append_left lt] at hr
    obtain ⟨_,_,hs⟩ := reads.of_meet (List.mem_of_getElem? hr) hm
    exact .inl (aligned hs hm)
  · rw [eq,atEnd,List.getElem?_append_right le_rfl,Nat.sub_self] at hr
    cases last with
    | more | exited => cases hr
    | field hs _ =>
      cases hr
      exact (Script.Quiet.noMeet (t:=t) (.inr hs) hm).elim
    | wrong hs _ => cases hr; exact .inl (aligned hs hm)
  obtain ⟨acts,log,p,seq,_,count,path⟩ := reads.positions
  obtain ⟨pos,mono,endAt,same⟩ := extension path
  have earlier := prior path eq seq reads.passes mono endAt same le_rfl
  have lt := endAt.trans_lt gt
  have here : (H.runs t)[pos acts.length]? = post[0]? := by
    rw [endAt,eq,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases last with
  | more | exited =>
    rw [eq,List.append_nil,List.getElem?_eq_none (by omega)] at hr; cases hr
  | field _ hn => exact (hn (Fields.heard H D here (fun e => pe.before lt e))).elim
  | wrong hs hn =>
    obtain ⟨n,le,cut⟩ := stopped P ok h here (pe.before lt) seq earlier mono hs count hn
    exact .inr ⟨n,le.trans_lt lt,cut,pe.before (le.trans_lt lt)⟩

end Lachesis.Backward.Main.Handle.Tail
#print axioms Lachesis.Backward.Main.Handle.Tail.last
#print axioms Lachesis.Backward.Main.Handle.Tail.frontOffer
