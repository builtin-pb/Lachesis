import Kernels.FA4SplitContext.CombineOrigin
import Kernels.FA4SplitContext.CombineChoice
import Kernels.FA4SplitContext.CombineTranspose
import Kernels.FA4SplitContext.PrepareReply

/-! # The 32 participants of a combine meeting

A conflict can be ruled out by the program counters alone for
shuffles. For the block barriers the offered word is always zero.
No common rounding choice is required between lanes.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Exec Prepare

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m pc i : Nat} {values : Nat → Nat}

def thirdIndex (H : History c S p f a) : Fin S.launches.length := ⟨2,by simp [H.launches]⟩

theorem unit_loc (H : History c S p f a) {e : H.E} {q b l}
    [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (some 2,l)]
    (he : H.X.ev e = .unit q b) (hl : H.X.In e (some 2,l)) :
    ∃ u : S.Thread, u.1.val = 2 ∧ ∃ sp al n, (S.prog.env u).locate sp al n = some (some 2,l) := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j,r,x,_,hr,hx,_,hb⟩ := Prog.unit_name hn he
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit he,hb.1] at hl
  have raw := lone.mem.mp hl
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  have mem := List.mem_of_getElem? hj
  have at_ := List.mem_of_getElem? hs
  have ht : u.1.val = 2 := by
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,at_,mem⟩ : x ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
    exact Option.some.inj (Prod.mk.inj eq).1
  exact ⟨u,ht,(record H ht hr).1 st at_ _ mem _ raw⟩

theorem instances (H : History c S p f a) : H.Meetings (thirdIndex H) where
  origin ht hr := (record H ht hr).2
  units {e a b c w μ m} he hl := by
    obtain ⟨u,_,sp,b,n,loc⟩ := unit_loc H (l:=.meet c w μ m) he hl
    rw [History.locate] at loc
    obtain ⟨l,h,e⟩ := Option.map_eq_some_iff.mp loc
    exact (Warp.locate_np (ℓ:=S.launches[u.1].ℓ) (d:=S.launches[u.1].d) u.2 h).1 c w μ m
      (Prod.mk.inj e).2

open AllReduce.Meet (advance through) in
theorem ordered (H : History c S p f a) {m n j k b k' b' x y o ins}
    (left : ownAt H.runs t i k b = some (.meet ((S.prog.env t).meet full m) o ins))
    (right : ownAt H.runs t j k' b' = some (.meet ((S.prog.env t).meet full n) x y)) (lt : i < j) :
    m < n := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨u,hu,hx⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨v,hv,hy⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨_,_,_,step,tail⟩ := issues_at hz hu
  have at_j : ((H.runs t).drop (i+1))[j-(i+1)]? = some v := by
    rw [List.getElem?_drop,Nat.add_sub_of_le lt]
    exact hv
  obtain ⟨_,_,pre,step',_⟩ := issues_at tail at_j
  obtain ⟨_,h₁,eq⟩ := advance step (l:=(S.prog.env t).meet full m) (o:=o) (ins:=ins) ⟨k,b,hx⟩
  obtain ⟨_,h₂,_⟩ := advance step' (l:=(S.prog.env t).meet full n) (o:=x) (ins:=y) ⟨k',b',hy⟩
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at h₁ h₂
  have := through pre
  omega

def Selected (H : History c S p f a) (t : S.Thread) (m pc : Nat) (values : Nat → Nat) : Prop :=
  ∀ ⦃u : S.Thread⦄, u.1.val = t.1.val → u.2.1.val = t.2.1.val →
    u.2.2.val/32 = t.2.2.val/32 → ∀ ⦃i k j o ins⦄,
    ownAt H.runs u i k j = some (.meet ((S.prog.env t).meet full m) o ins) →
    (∃ e : H.E, ∃ s y, H.X.ev e = .own u (u,i) s y) →
    o = ⟨pc,values (S.prog.env u).lane⟩

theorem peer {u : S.Thread} {k j o ins}
    (hit : ownAt H.runs u i k j = some (.meet ((S.prog.env t).meet full m) o ins)) :
    u.1.val = t.1.val ∧ u.2.1.val = t.2.1.val ∧ u.2.2.val/32 = t.2.2.val/32 := by
  obtain ⟨_,hz⟩ := H.issued.1 u
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  obtain ⟨_,eq,_⟩ := AllReduce.Meet.advance step
    (l:=(S.prog.env t).meet full m) (o:=o) (ins:=ins) ⟨k,j,hx⟩
  simp only [History.meet,Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at eq
  exact ⟨eq.1.symm,eq.2.1.symm,eq.2.2.1.symm⟩

theorem reply (F : Frame H) (ht : t.1.val = 2)
    (sel : Selected H t m pc values) {r}
    (at_ : (H.runs t)[i]? = some r) (shape : Report (S.prog.env t) m pc values r)
    (vis : H.Visible t i r) : heard pc values r := by
  obtain ⟨ins,first,rest⟩ := shape
  intro l o got hg
  obtain ⟨_,_,eq⟩ := Ev.meet.inj (Option.some.inj (hg.symm.trans first))
  subst got
  have here : ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m)
      ⟨pc,values (S.prog.env t).lane⟩ ins) := by rw [ownAt,at_]; exact first
  rcases rest with ⟨v,wait⟩ | ⟨fail,bad⟩
  · obtain ⟨e,ev⟩ := vis (k:=1) (j:=0) wait
    rw [(H.combine_peers ht).2] at ev
    intro j
    obtain ⟨u,a,b,sm,y,o,ans,hu,hb,hw,hj,ha,hx⟩ := H.lane_joined (instances H) ht ev j
    have laneEq : (S.prog.env u).lane = j := Fin.ext ((History.combine_lane _).trans hj)
    have got := (H.issued.2.1 _ _ _ _ _ _ _ here j o).mpr ⟨u,b,0,0,ans,hx,laneEq⟩
    rw [sel hu hb hw hx ⟨a,_,_,ha⟩,laneEq] at got
    exact got
  exfalso
  rcases F.mode with all | refused
  · apply bad
    intro j x hx
    obtain ⟨u,b,k,d,ans,hit,laneEq⟩ := (H.issued.2.1 _ _ _ _ _ _ _ here j x).mp hx
    obtain ⟨hu,hb,hw⟩ := peer (H:=H) (t:=t) hit
    obtain ⟨a,h⟩ := all u hit
    rw [sel hu hb hw hit ⟨a,_,_,h⟩,laneEq]
  · exact refused _ _ _ (at_.trans (congrArg some fail)) (vis (k:=0) (j:=0) first)

theorem options_reply (F : Frame H) (ht : t.1.val = 2)
    (sel : Selected H t m pc values) {r test}
    (at_ : (H.runs t)[i]? = some r) (shape : (options (S.prog.env t) pc test values).shape m r)
    (vis : H.Visible t i r) : heard pc values r := by
  obtain ⟨x,_,shape⟩ := shape
  have first : ∃ ins, (r.own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env t).meet full m) ⟨pc,x⟩ ins) := by
    obtain ⟨s,u,hs,hm,h⟩ := shape
    subst pc m
    refine ⟨u.ins,?_⟩
    rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  obtain ⟨ins,first⟩ := first
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) first
  have hit : ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m) ⟨pc,x⟩ ins) := by
    rw [ownAt,at_]; exact first
  have eq := sel (u:=t) rfl rfl rfl hit ⟨e,_,_,ev⟩
  cases eq
  exact reply F ht sel at_ (reported shape) vis

end Lachesis.FA4SplitContext.Combine
