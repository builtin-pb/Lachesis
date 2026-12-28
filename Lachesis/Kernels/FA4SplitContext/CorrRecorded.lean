import Kernels.FA4SplitContext.CorrSeen
import Kernels.FA4SplitContext.CorrIsolate

/-! # Exhausting the possible non-initial events at named barrier one -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Prepare Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i : Nat} {e : H.E}

private theorem no_unit (F : Frame H) {w y}
    (he : H.X.ev e = .unit w y) (hl : H.X.In e (loc x)) : False := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
    (some 1,.bar x 1) := inferInstance
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j,r,y,_,hr,hy,hi,hb⟩ := Prog.unit_name hn he
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit he,hb.1] at hl
  have raw := lone.mem.mp hl
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  have mem := List.mem_of_getElem? hj
  have at_ := List.mem_of_getElem? hs
  have ht : u.1.val = 1 := by
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
    exact Option.some.inj (Prod.mk.inj eq).1
  obtain ⟨w,n,_,z,_,_,issue⟩ := H.issuer he
  obtain ⟨n',m,eq,em,_⟩ := Prog.own_name hn issue
  have idx := (Prod.mk.inj eq).2
  subst n'
  cases em.symm.trans hi
  rcases isolate F ht issue hr with clear | ⟨_,_,_,rfl⟩
  · exact clear.2 st at_ _ mem _ _ raw
  contradiction

private theorem atMark (R : Certified H) (ht : t.1.val = 1) (warp : t.2.2.val/128=2)
    {s u k y} (ev : H.X.ev e = .own t (t,i) k y)
    (hr : (H.runs t)[i]? = some (mark (S.prog.env t) s u)) :
    ∃ m, At H t.2.1.val t m i := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with yes|no
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket yes
    obtain ⟨hm,hh,hs,own⟩ := H.contract.ticket_owner hb lo hi
    let B : Block c := ⟨b,_,_,_,hb,hm,hh,hs,(H.contract.count_bounds b).2,H.contract.splits_bounds.2⟩
    have active := R.active ht warp B own
    unfold Block.itinerary at active
    obtain ⟨_,P,ok⟩ := active
    obtain ⟨_,_,hj,_,shape,other⟩ := scan ok ev hr
    obtain ⟨m,hm,rfl,_⟩ := Block.marker_position warp hj other
    exact ⟨m,identify ht warp rfl hm hr shape⟩
  obtain ⟨_,P,ok⟩ := R.idle ht warp no
  obtain ⟨_,_,hj,_,_,other⟩ := scan ok ev hr
  exact (other (standby_free warp (List.mem_of_getElem? hj)).other).elim

private theorem touching (F : Frame H) (R : Certified H)
    (hi : ¬H.X.IsInit e) (hl : H.X.In e (loc x)) :
    (phases H).Arr x e ∨ (phases H).Wait x e := by
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit => exact (no_unit F he hl).elim
  | own t q k y =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    obtain ⟨r,hr,hk⟩ := Option.bind_eq_some_iff.mp hx
    rw [In,fp_own he] at hl
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
        (some 1,.bar x 1) := inferInstance
    have inRaw : (some 1,.bar x 1) ∈ y.fp := lone.mem.mp hl
    have ht : t.1.val = 1 := (Option.some.inj (H.raw_owner hx inRaw)).symm
    rcases isolate F ht he hr with away|⟨warp,s,u,rfl⟩
    · obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hk
      exact (away.1 st (List.mem_of_getElem? hs) y (List.mem_of_getElem? hj) _ _ inRaw).elim
    obtain ⟨m,atM⟩ := atMark R ht warp he hr
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [mark,syncEvs,meetEv,barEvs] at hk
    all_goals subst y
    all_goals try (simp [Ev.fp,History.bar,History.meet] at inRaw; done)
    all_goals
      have eq : (S.prog.env t).bar 1 = loc x := (List.mem_singleton.mp inRaw).symm
      have cta : t.2.1.val = x := by simpa [History.bar,loc,ht] using eq
      subst x
      rw [eq] at he
    · exact .inl ⟨m,_,t,i,_,atM,rfl,he⟩
    have prev : ownAt H.runs t i 2 0 = some (inc t.2.1.val (u.own 2)) := by
      rw [ownAt,hr,mark,eq]
      rfl
    obtain ⟨w,hw⟩ := H.earlier he (.inr ⟨rfl,by decide⟩) prev
    exact .inr ⟨m+1,t,m,i,w,_,_,atM,rfl,hw,he⟩

theorem recordings (F : Frame H) (R : Certified H) : Recordings H where
  touches := touching F R
  once h k := h.once k R
  prior := prior R

end Lachesis.FA4SplitContext.Corr.Fix.Transpose

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.recordings
