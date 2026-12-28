import Kernels.FA4SplitContext.W15Seen
import Kernels.FA4SplitContext.CorrQueryStep
import Kernels.FA4SplitContext.CorrQueryPlain
import Kernels.FA4SplitContext.CorrWriterGraph
import Kernels.FA4SplitContext.CorrLowScope

/-! # The issuing lane of an observed copy or barrier contribution -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Exec Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {z e : H.E} {k x o u : Nat} {r : Record}
  {y : Ev Location} {b : Access Location H.E .unit}

structure Marked (H : History c S p f a) (t : S.Thread) (k : Nat) (z : H.E)
    (y : Ev Location) : Prop where
  ht : t.1.val=1
  warp : t.2.2.val/32=14
  ev : H.X.ev z = .own t (t,k) 0 y
  need : ∃ r, (H.runs t)[k]?=some r ∧ Wanted r

private theorem mark (F : Frame H) (ht : t.1.val=1) (ev : H.X.ev z = .own t (t,k) 0 y)
    (hr : (H.runs t)[k]?=some r) (want : Wanted r) (used : ¬Silent r) :
    Marked H t k z y := by
  refine ⟨ht,?_,ev,_,hr,want⟩
  have noisy : ¬Seed.Quiet r := by
    intro quiet
    apply used
    refine ⟨?_,by simp [quiet.1]⟩
    intro st hs b hb _ _ x j _ hit
    rcases quiet.2 st hs _ hb _ hit with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
      simp [Output.atByte] at eq
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr noisy
  have live := ((route H ht).route ht pc kn run next).resolve_right used
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp live
  exact (atDispatch ht run pc kn).2 (Nat.ble_eq.mp lo) (Nat.blt_eq.mp hi)

theorem from_unit (F : Frame H) (he : H.X.ev e = .unit z b)
    (wr : H.X.Writes e) (hl : H.X.In e (Output.atByte x o)) (gap : o<16 ∨ 2432≤o) :
    ∃ t k y, Marked H t k z y ∧ (2432≤o → t.2.1.val=x) := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) o) := inferInstance
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨u,n,d,j',r,y,_,hr,hy,hi',hb⟩ := Prog.unit_name hn he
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
  obtain ⟨w,n',_,y',_,_,issue⟩ := H.issuer he
  obtain ⟨n'',m,eq,em,_⟩ := Prog.own_name hn issue
  have idx := (Prod.mk.inj eq).2
  subst n''
  cases em.symm.trans hi'
  simp only [Writes,acc?,he,Option.any_some] at wr
  rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at wr
  refine ⟨_,_,_,mark F ht issue hr (.inl (by intro bad; simp [bad] at at_))
    (fun h => h.unit st at_ y mem wr x o gap raw),?_⟩
  intro high
  obtain ⟨_,P,_⟩ := writers F ht issue hr
  exact (P.unit st at_ y mem wr (by unfold Output.used; omega) (x:=x) (j:=o) raw).1

def Pays (H : History c S p f a) (x u : Nat) (e z : H.E) (y : Ev Location) :=
  (e=z ∧ ∃ n tx v, y=.acc ⟨shared x (8*u) 8,
    .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩) ∨
  (∃ n tx v, H.X.ev e=.unit z (.signal (shared x (8*u) 8) (.mb n tx) v))

theorem from_sender (F : Frame H) (hu : u<2) (h : Low.Sender H x (8*u) e) :
    ∃ t k z y, t.2.1.val=x ∧ Marked H t k z y ∧ Pays H x u e z y := by
  have low : 8*u<16 := by omega
  have at_ : Output.atByte x (8*u) ∈ shared x (8*u) 8 := List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨_,wr,fp⟩ := h.reading
  rcases h with ⟨t,i,n,tx,v,ht,hx,_,st⟩|⟨_,t,i,z,n,tx,v,kind,ht,hx,ev,issue,_⟩
  · obtain ⟨r,hr,mem⟩ := W15.Check.occurs st.event
    refine ⟨_,_,_,_,hx,mark F ht st.event hr (.inr ⟨_,_,_,_,_,low,mem⟩) ?_,
      .inl ⟨rfl,n,tx,v,rfl⟩⟩
    intro no
    obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp mem
    exact no.own s hs _ hit rfl rfl x _ low at_
  obtain ⟨s,k,y,m,_⟩ := from_unit F ev wr (by rwa [In,fp]) (.inl low)
  cases m.ev.symm.trans issue
  exact ⟨_,_,_,_,hx,m,.inr ⟨_,_,_,ev⟩⟩

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.from_sender
