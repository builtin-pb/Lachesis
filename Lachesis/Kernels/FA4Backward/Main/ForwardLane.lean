import Kernels.FA4Backward.Main.ForwardOrdinary

/-! # Ordinary meeting arrivals have distinct lane numbers

Use the nominal embedding to recover a lane's position even from
an incomplete record. An arrival suffices to recover its own offer.
The corresponding action in the reference lane fixes the point. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Exec Named Warp

set_option maxRecDepth 12288
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j : Nat} {p : Point} {a : Act}
  {name : H.E → Name S.Thread Place} {e f : H.E}

variable (emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))

open private Named.offered_point from Kernels.FA4Backward.Main.NamedRank in
include emb in
theorem footprint (h : Active D t) (ha : (actions D t)[i]? = some a)
    (hp : point a = some p) (hx : Named.line p ≠ 761)
    (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (arr : H.X.Arrival (some 1,.meet (block t) (warp t) full (slot D t i)) e) :
    ∃ u : S.Thread, ∃ j r, SameWarp t u ∧ Slots.laneOf H e = (S.prog.env u).lane ∧
      slot D u j = slot D t i ∧ H.Present u (pos u j) ∧
      (∃ b, (actions D u)[j]? = some b ∧ point b = some p) ∧
      (H.runs u)[pos u j]? = some r ∧ Ordinary u (slot D t i) r ∧
      ∃ k d s v, name e = .own u (pos u j) k d ∧
        (r.own[k]?).bind (·[d]?) = some (.acc ⟨[(S.prog.env u).meet full (slot D t i)],
          .rmw s .rendezvousArrive none v⟩) := by
  obtain ⟨u,_,k,s,v,ev⟩ := arr
  obtain ⟨j,d,rfl,nm,atJ⟩ := Prog.own_name named ev
  obtain ⟨r,hr,atOwn⟩ := Option.bind_eq_some_iff.mp atJ
  obtain ⟨st,hs,got⟩ := Option.bind_eq_some_iff.mp atOwn
  obtain ⟨o,ins,met⟩ := (Slots.named D H u r (List.mem_of_getElem? hr)).1 st
    (List.mem_of_getElem? hs) _ (List.mem_of_getElem? got) (.head _)
  obtain ⟨launch,cta,war⟩ := Slots.loc hr met
  have hu : Active D u := ⟨launch⟩
  have same : SameWarp t u := ⟨h.launch.trans launch.symm,cta.symm,war.symm⟩
  have pres : H.Present u j := ⟨_,_,_,ev⟩
  rcases (emb u hu).observed hr pres with quiet|⟨n,b,m,hb,rfl,sh⟩
  · exact (quiet.noMeet met).elim
  obtain ⟨q,hq⟩ := Named.offered_point sh.1 met
  have eq : (S.prog.env u).meet full (slot D t i) =
      (some 1,.meet (block t) (warp t) full (slot D t i)) := by
    rw [Slots.slot_eq,launch,cta,war]
  rw [← eq] at met atOwn
  have ord := ordinal (emb u hu) pres hr met
  obtain ⟨n',y,hy,yp,peer⟩ := Named.peer ha hp same
  obtain rfl : n' = n := by
    rcases lt_trichotomy n' n with lt|eq|gt
    · exact ((slot_lt hy yp lt).ne (peer.trans ord.symm)).elim
    · exact eq
    exact ((slot_lt hb hq gt).ne (ord.trans peer.symm)).elim
  cases Option.some.inj (hy.symm.trans hb)
  have aligned := Meeting.location sh.1 met
  rw [Slots.slot_eq,Slots.slot_eq] at aligned
  have me : m = slot D t i := (Loc.meet.inj (Prod.mk.inj aligned).2).2.2.2.symm
  subst m
  refine ⟨u,_,r,same,?_,ord,pres,⟨_,hy,yp⟩,hr,?_,k,d,s,v,nm,atOwn⟩
  · simp [Slots.laneOf,thOf,ev]
  exact Ordinary.of_point hu (Named.Site.all D u _ (List.mem_of_getElem? hy)) yp hx sh.1

include emb in
theorem one_lane (h : Active D t) (ha : (actions D t)[i]? = some a)
    (hp : point a = some p) (hx : Named.line p ≠ 761)
    (left : H.X.Arrival (some 1,.meet (block t) (warp t) full (slot D t i)) e)
    (right : H.X.Arrival (some 1,.meet (block t) (warp t) full (slot D t i)) f)
    (eq : Slots.laneOf H e = Slots.laneOf H f) : e = f := by
  obtain ⟨name,inj,_,named,_⟩ := H.graph
  obtain ⟨u,j,r,hu,le,ord,_,⟨b,hb,bp⟩,hr,⟨d,one,_⟩,_,_,_,_,ne,ae⟩ :=
    footprint emb h ha hp hx named left
  obtain ⟨v,k,s,hv,lf,num,_,⟨c,hc,cp⟩,hs,_,_,_,_,_,nf,af⟩ :=
    footprint emb h ha hp hx named right
  have ln := congrArg Fin.val (le.symm.trans (eq.trans lf))
  rw [lane_val,lane_val] at ln
  have wu := hu.2.2
  have wv := hv.2.2
  obtain rfl : u = v := Setup.thread_ext (hu.1.symm.trans hv.1) (hu.2.1.symm.trans hv.2.1)
    (by unfold lane at ln; unfold warp at wu wv; omega)
  obtain rfl : j = k := by
    rcases lt_trichotomy j k with lt|eq|gt
    · exact ((slot_lt hb bp lt).ne (ord.trans num.symm)).elim
    · exact eq
    exact ((slot_lt hc cp gt).ne (num.trans ord.symm)).elim
  cases Option.some.inj (hr.symm.trans hs)
  obtain ⟨x,y⟩ := one _ _ _ _ ae
  obtain ⟨u,v⟩ := one _ _ _ _ af
  rw [x,y] at ne
  rw [u,v] at nf
  exact inj (ne.trans nf.symm)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.one_lane
