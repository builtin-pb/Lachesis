import Kernels.FA4SplitContext.CorrFeedZone
import Kernels.FA4SplitContext.CorrFeedEnd
import Kernels.FA4SplitContext.SoftPartner

/-! # Inverting arrivals from lanes 256 and above -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i u n k d : Nat} {tx : Int}
  {w : Port} {v : Val} {e : H.E} {es : List (Entry Location)}
  {place : Nat → Nat → Nat} {count : Nat}

private theorem who (F : Frame H) (hu : u<2) (ht : t.1.val=1) (raised : 256≤t.2.2.val)
    (post : Link.Stage H t i 0 (w.fp x u)
      (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v) e) :
    t.2.2.val/128=2 := by
  obtain ⟨r,hr,head⟩ := Option.bind_eq_some_iff.mp post.single
  have noisy : ¬Seed.Quiet r := by
    intro quiet
    have mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (w.base+8*u)) ∈ w.fp x u :=
      List.mem_map.mpr ⟨0,by simp,rfl⟩
    rcases quiet.2 _ (List.mem_of_getElem? head) _ List.mem_cons_self _ mem with
      ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;> cases eq
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht post.event hr noisy
  have zone := (Corr.Fix.Feed.route H ht).route ht pc kn run next
  have low : 96≤w.base+8*u := by cases w <;> simp only [Port.base] <;> omega
  have high : w.base+8*u≤136 := by cases w <;> simp only [Port.base] <;> omega
  have yes := zone.resolve_right (fun h => h _ _ _ _ _ low high head)
  simp only [Corr.Fix.Feed.zone,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at yes
  rcases yes with ⟨lo,hi⟩|⟨lo,hi⟩
  · have := atSoft ht run pc kn lo hi
    omega
  exact atCorrection ht run pc kn lo hi

private theorem lower (hu : u<2) (hx : t.2.1.val=x)
    (post : Link.Stage H t i 0 (w.fp x u)
      (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v) e)
    (yes : Corr.Fix.FitsRun H t es k) (sites : Corr.Fix.Feed.Located place count 0 es) :
    w=.lower ∧ ∃ j, CorrPost H t u j e := by
  obtain ⟨_,P,ok⟩ := yes
  obtain ⟨_,_,_,_,get,_,shape,head⟩ := post.at_record ok
  have high : w.base+8*u≤136 := by cases w <;> simp only [Port.base] <;> omega
  obtain ⟨d,hd,_,_,_,eq,_,_,rfl⟩ := sites get shape (.signal _ _ _ _ _ high head)
  obtain rfl : w=Port.lower := by
    cases w <;> simp only [Port.base] at eq <;> first | rfl | omega
  obtain ⟨_,rfl⟩ := shape
  cases head
  subst x
  exact ⟨rfl,_,_,_,rfl,post⟩

theorem corr_post (F : Frame H) (C : Corr.Fix.Certified H) (hu : u<2)
    (ht : t.1.val=1) (hx : t.2.1.val=x) (raised : 256≤t.2.2.val)
    (post : Link.Stage H t i 0 (w.fp x u)
      (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v) e) :
    w=.lower ∧ t.2.2.val/128=2 ∧ ∃ j, CorrPost H t u j e := by
  have warp := who F hu ht raised post
  suffices h : w=.lower ∧ ∃ j, CorrPost H t u j e from ⟨h.1,warp,h.2⟩
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with active|idle
  · obtain ⟨B,owner⟩ := live_block H active
    exact lower hu hx post (C.active ht warp B owner) (Corr.Fix.Feed.all H B t)
  exact lower hu hx post (C.idle ht warp idle) Corr.Fix.Feed.idle

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.corr_post
