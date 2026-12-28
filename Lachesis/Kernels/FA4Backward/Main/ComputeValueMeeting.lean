import Kernels.FA4Backward.Main.ComputeValueEvents
import Kernels.FA4Backward.Main.MeetingSafe

/-! # Which arrivals belong to a warp barrier

A lane has exactly one record with this meeting ordinal. Since that
record is the warp barrier, its only arrival is stage zero, index one.
In particular this is not the 33-arrival permit of the allocator. -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Exec Script Warp

set_option maxHeartbeats 1400000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {m pc i j c w : Nat} {v : Told} {e : H.E}
  {name : H.E → Name S.Thread Place}

def Joined (H : History S) (t : S.Thread) (i m pc : Nat) (v : Told) : Prop :=
  (H.runs t)[i]? = some ⟨syncEvs (S.prog.env t) {pc:=pc,meets:=m} full 0 true v,[]⟩

def Aligned (H : History S) (c w m pc : Nat) : Prop :=
  ∀ t : S.Thread, t.1.val = 1 → block t = c → warp t = w →
    ∃ i v, Joined H t i m pc v

theorem Aligned.identify (aligned : Aligned H c w m pc) (D : Setup S)
    (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (arr : H.X.Arrival (some 1,.meet c w full m) e) :
    ∃ t : S.Thread, ∃ i, t.1.val = 1 ∧ block t = c ∧ warp t = w ∧
      (∃ v, Joined H t i m pc v) ∧ Slots.laneOf H e = (S.prog.env t).lane ∧
      name e = .own t i 0 1 := by
  obtain ⟨t,_,k,s,x,ev⟩ := arr
  obtain ⟨i,j,_,nm,atJ⟩ := Prog.own_name named ev
  have lane : Slots.laneOf H e = (S.prog.env t).lane := by simp [Slots.laneOf,thOf,ev]
  obtain ⟨r,hr,atOwn⟩ := Option.bind_eq_some_iff.mp atJ
  obtain ⟨st,hs,atEv⟩ := Option.bind_eq_some_iff.mp atOwn
  obtain ⟨o,ins,met⟩ := (Slots.named D H t r (List.mem_of_getElem? hr)).1 st
    (List.mem_of_getElem? hs) _ (List.mem_of_getElem? atEv) (.head _)
  obtain ⟨launch,cta,warpEq⟩ := Slots.loc hr met
  obtain ⟨n,v,sync⟩ := aligned t launch cta warpEq
  have peer : MeetR
      ⟨syncEvs (S.prog.env t) {pc:=pc,meets:=m} full 0 true v,[]⟩
      (some 1,.meet c w full m) ⟨pc,0⟩ v.ins :=
    ⟨0,0,by rw [← launch,← cta,← warpEq,← Slots.slot_eq]; rfl⟩
  obtain rfl : i = n := by
    rcases lt_trichotomy i n with lt|eq|gt
    · exact (Nat.lt_irrefl _ (Slots.order hr met sync peer lt)).elim
    · exact eq
    exact (Nat.lt_irrefl _ (Slots.order sync peer hr met gt)).elim
  refine ⟨t,i,launch,cta,warpEq,⟨v,sync⟩,lane,?_⟩
  obtain rfl := Option.some.inj (hr.symm.trans sync)
  have hit : ((syncEvs (S.prog.env t) {pc:=pc,meets:=m} full 0 true v)[k]?).bind (·[j]?) =
      some (.acc ⟨[(some 1,.meet c w full m)],.rmw s .rendezvousArrive none x⟩) :=
    Option.bind_eq_some_iff.mpr ⟨st,hs,atEv⟩
  rcases k with _|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
  exact nm

theorem Aligned.same (aligned : Aligned H c w m pc) (D : Setup S) {a : H.E}
    (left : H.X.Arrival (some 1,.meet c w full m) e)
    (right : H.X.Arrival (some 1,.meet c w full m) a)
    (eq : Slots.laneOf H e = Slots.laneOf H a) : e = a := by
  obtain ⟨name,inj,_,valid,_⟩ := H.graph
  obtain ⟨t,i,ht,ct,wt,⟨v,first⟩,le,ne⟩ := aligned.identify D valid left
  obtain ⟨u,j,hu,cu,wu,⟨z,second⟩,la,na⟩ := aligned.identify D valid right
  have ln := congrArg Fin.val (le.symm.trans (eq.trans la))
  rw [lane_val,lane_val] at ln
  obtain rfl : t = u := Setup.thread_ext (ht.trans hu.symm) (ct.trans cu.symm)
    (by unfold lane at ln; unfold warp at wt wu; omega)
  have met (x : Told) : MeetR
      ⟨syncEvs (S.prog.env t) {pc:=pc,meets:=m} full 0 true x,[]⟩
      (some 1,.meet c w full m) ⟨pc,0⟩ x.ins :=
    ⟨0,0,by rw [← ht,← ct,← wt,← Slots.slot_eq]; rfl⟩
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with lt|same|gt
    · exact (Nat.lt_irrefl _ (Slots.order first (met v) second (met z) lt)).elim
    · exact same
    exact (Nat.lt_irrefl _ (Slots.order second (met z) first (met v) gt)).elim
  exact inj (ne.trans na.symm)

end Lachesis.Backward.Main.Meeting
#print axioms Lachesis.Backward.Main.Meeting.Aligned.same
