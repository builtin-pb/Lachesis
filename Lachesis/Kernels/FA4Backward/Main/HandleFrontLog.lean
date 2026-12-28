import Kernels.FA4Backward.Main.HandleFront

/-! # Locating the end of the trusted part of a run

All observed actions share one position map. Even if the last action
has a disputed reply, all actions strictly before it are accounted for,
in order, with their replies. For an issuer, stop the map just after
the first handle load, even when that load happens to read zero.
-/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Warp Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
  {pos : Nat → Nat} {i j k m : Nat} {r : Record} {a : Act}
  {acts rest : List Act} {pre post log : List Record}

structure Earlier (H : History S) (t : S.Thread) (actions : List Act)
    (pos : Nat → Nat) (j : Nat) : Prop where
  seen : ∀ l < j, ∀ b, actions[l]? = some b →
    ∃ p q, (H.runs t)[pos l]? = some q ∧ shape t b p q ∧ answer t b q ∧ q.fails = false
  cover : ∀ u < pos j, ∀ q, (H.runs t)[u]? = some q →
    Quiet t q ∨ ∃ l < j, pos l = u

/-- An index into the action list. The final read or offer need not
have returned. -/
def Label (D : Setup S) (H : History S) (t : S.Thread) (actions : List Act)
    (pos : Nat → Nat) (i : Nat) (r : Record) : Prop :=
  ∃ j a m, actions[j]? = some a ∧ pos j = i ∧ shape t a m r ∧
    (warp t = 12 → j ≤ (front D t).length) ∧ Earlier H t actions pos j

/-- State of the action log at the first load. -/
structure Cut (D : Setup S) (H : History S) (t : S.Thread) (i : Nat) : Prop where
  issuer : warp t = 12
  read : ∃ v, (H.runs t)[i]? = some (handleRead t v)
  prior : ∃ pos, StrictMono pos ∧ pos (front D t).length = i ∧
    Earlier H t (front D t) pos (front D t).length

private theorem extension
    (path : (schedule f finish t).Positions t 0 pre acts log pos) :
    ∃ loc : Nat → Nat, StrictMono loc ∧ loc acts.length = pre.length ∧
      ∀ j < acts.length, loc j = pos j := by
  let loc := fun j => if j < acts.length then pos j else pre.length + (j-acts.length)
  refine ⟨loc,?_,by simp [loc],fun j lt => if_pos lt⟩
  intro i j lt
  change loc i < loc j
  unfold loc
  by_cases hi : i < acts.length
  · obtain ⟨_,_,hr,_⟩ := path.seen i _ (List.getElem?_eq_getElem hi)
    have lt' := (List.getElem?_eq_some_iff.mp hr).1
    rw [ite_eq_left hi]
    split
    · exact path.mono lt
    omega
  rw [ite_eq_right hi,ite_eq_right (by omega)]
  omega

private theorem prior
    (path : (schedule f finish t).Positions t 0 pre acts log pos)
    (run : H.runs t = pre ++ post) (seq : f t = acts ++ rest)
    (passed : ∀ q ∈ pre, q.fails = false)
    {loc : Nat → Nat} (mono : StrictMono loc) (last : loc acts.length = pre.length)
    (same : ∀ j < acts.length, loc j = pos j) (le : j ≤ acts.length) :
    Earlier H t (f t) loc j := by
  constructor
  · intro l lt b atL
    have small := lt.trans_le le
    rw [seq,List.getElem?_append_left small] at atL
    obtain ⟨q,_,h,⟨hs,_⟩,yes⟩ := path.seen l b atL
    refine ⟨_,q,?_,hs,yes,passed _ (List.mem_of_getElem? h)⟩
    rw [same l small,run,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]
  intro u hu q hq
  have small : u < pre.length := last ▸ hu.trans_le (mono.monotone le)
  rw [run,List.getElem?_append_left small] at hq
  rcases path.cover _ _ hq with ⟨quiet,_⟩|⟨l,lt,hl⟩
  · exact .inl quiet
  have eq := (same l lt).trans hl
  exact .inr ⟨l,mono.lt_iff_lt.mp (eq.symm ▸ hu),eq⟩

private theorem Paths.cut (P : Paths D f finish) (h : Active D t)
    (hw : warp t = 12) (mono : StrictMono pos)
    (prior : Earlier H t (f t) pos j) (gt : (front D t).length < j) :
    Cut D H t (pos (front D t).length) := by
  obtain ⟨g,seq⟩ := P.issuer t h hw
  have atLoad : (f t)[(front D t).length]? = some .handle := by
    rw [seq,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  obtain ⟨m,r,hr,⟨v,rfl⟩,_⟩ := prior.seen _ gt _ atLoad
  refine ⟨hw,⟨_,hr⟩,pos,mono,rfl,?_,?_⟩
  · intro l lt b hb
    apply prior.seen l (lt.trans gt)
    rwa [seq,List.getElem?_append_left lt]
  intro u lt q hq
  rcases prior.cover u (lt.trans (mono gt)) q hq with quiet | ⟨l,_,eq⟩
  · exact .inl quiet
  exact .inr ⟨l,mono.lt_iff_lt.mp (eq.symm ▸ lt),eq⟩

private theorem Paths.stopped (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (atR : (H.runs t)[pos acts.length]? = some r)
    (hc : H.Covered t (pos acts.length))
    (seq : f t = acts ++ (a :: rest))
    (prior : Earlier H t (f t) pos acts.length) (mono : StrictMono pos)
    (hs : (schedule f finish t).shape a k r)
    (mcount : k = 0 + (acts.map (schedule f finish t).meetings).sum)
    (wrong : ¬answer t a r) :
    ∃ n ≤ pos acts.length, Cut D H t n := by
  have hw : warp t = 12 := by
    by_contra ne
    apply wrong
    apply P.reply ok h hs atR hc (.inl ne)
    intro x
    subst a
    apply P.others t h ne
    rw [seq]
    simp
  obtain ⟨g,eq⟩ := P.issuer t h hw
  have joined := seq.symm.trans eq
  rcases lt_trichotomy (front D t).length acts.length with sm|atFront|more
  · exact ⟨_,(mono sm).le,P.cut h hw mono prior sm⟩
  · have ident := congrArg (List.take acts.length) joined
    rw [List.take_left,← atFront,List.take_left] at ident
    subst acts
    have same := List.append_cancel_left joined
    obtain ⟨rfl,_⟩ := List.cons.inj same
    obtain ⟨v,rfl⟩ := hs.1
    refine ⟨_,le_rfl,hw,⟨_,atR⟩,pos,mono,rfl,?_,prior.cover⟩
    intro l lt b hb
    apply prior.seen l lt
    rwa [eq,List.getElem?_append_left lt]
  have ne : a ≠ .handle := by
    intro he
    have here := congrArg (fun xs : List Act => xs[acts.length]?) joined
    simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
      List.getElem?_append_left more] at here
    apply (front_info D t hw).1
    exact List.mem_of_getElem? (here.symm.trans (congrArg some he))
  have small : acts.length ≤ (granted D t).length := by
    simp only [front,List.length_append,List.length_singleton] at more
    omega
  have idActs := congrArg (List.take acts.length) joined
  rw [List.take_left,front,List.append_assoc,List.take_append_of_le_length small] at idActs
  have count : ((granted D t).map (schedule f finish t).meetings).sum = 7 :=
    (front_info D t hw).2
  have aux := congrArg (fun xs : List Act => (xs.map (schedule f finish t).meetings).sum)
    (List.take_append_drop acts.length (granted D t))
  simp only [List.map_append,List.sum_append,← idActs,count] at aux
  exact (wrong (P.reply ok h hs atR hc (.inr (by omega)) ne)).elim

theorem Paths.logged (P : Paths D f finish) (ok : H.Sound) (h : Active D t) :
    ∃ pos : Nat → Nat, StrictMono pos ∧
    ∀ ⦃i r⦄, (H.runs t)[i]? = some r → H.Present t i →
      Quiet t r ∨ Label D H t (f t) pos i r ∨
      ∃ n < i, Cut D H t n ∧ H.Covered t n := by
  obtain ⟨_,sim⟩ := P.run h
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨pre,post,_,g,_,eq,_,reads,last⟩ := follow sim run
  obtain ⟨acts,log,p,seq,_,count,path⟩ := reads.positions
  obtain ⟨pos,mono,endAt,same⟩ := extension path
  have prev := fun j (le : j ≤ acts.length) =>
    prior path eq seq reads.passes mono endAt same le
  refine ⟨pos,mono,?_⟩
  intro i r hr pe
  have place {j a k} (le : j ≤ acts.length) (index : (f t)[j]? = some a)
      (line : pos j = i) (hs : shape t a k r) :
      Label D H t (f t) pos i r ∨ ∃ n < i, Cut D H t n ∧ H.Covered t n := by
    by_cases bound : warp t = 12 → j ≤ (front D t).length
    · exact .inl ⟨j,a,k,index,line,hs,bound,prev _ le⟩
    obtain ⟨hw,gt⟩ := not_imp.mp bound
    have lt := Nat.lt_of_not_ge gt
    have small := (mono lt).trans_eq line
    exact .inr ⟨_,small,P.cut h hw mono (prev _ le) lt,pe.before small⟩
  rcases lt_trichotomy i pre.length with lt|atEnd|gt
  · rw [eq,List.getElem?_append_left lt] at hr
    rcases path.cover _ _ hr with ⟨quiet,_⟩|⟨j,hj,line⟩
    · exact .inl quiet
    obtain ⟨_,_,hr',⟨hs,_⟩,_⟩ := path.seen j _ (List.getElem?_eq_getElem hj)
    obtain rfl := Option.some.inj (hr'.symm.trans (line.symm ▸ hr))
    apply Or.inr
    refine place hj.le ?_ ((same j hj).trans line) hs
    rw [seq,List.getElem?_append_left hj]
    exact List.getElem?_eq_getElem hj
  · rw [eq,atEnd,List.getElem?_append_right le_rfl,Nat.sub_self] at hr
    cases last with
    | more | exited => cases hr
    | field hs _ => cases hr; exact .inl (.inr hs)
    | wrong hs _ =>
      cases hr
      apply Or.inr
      refine place (le_refl acts.length) ?_ (endAt.trans atEnd.symm) hs.1
      rw [seq,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
  have lt := endAt.trans_lt gt
  have here : (H.runs t)[pos acts.length]? = post[0]? := by
    rw [endAt,eq,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases last with
  | more | exited =>
    rw [eq,List.append_nil,List.getElem?_eq_none (by omega)] at hr; cases hr
  | field _ hn => exact (hn (Fields.heard H D here (fun e => pe.before lt e))).elim
  | wrong hs hn =>
    obtain ⟨n,le,cut⟩ := P.stopped ok h here (pe.before lt) seq (prev _ le_rfl)
      mono hs count hn
    exact .inr (.inr ⟨n,le.trans_lt lt,cut,pe.before (le.trans_lt lt)⟩)

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.Paths.logged
