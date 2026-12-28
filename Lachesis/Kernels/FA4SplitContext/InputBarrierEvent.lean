import Kernels.FA4SplitContext.InputBarrierSites
import Kernels.FA4SplitContext.InputUnitOrigin

/-! # Named-barrier owners and phase exclusion

A use of a barrier in the forward launch has a matching CTA and
an in-range ID, even before all lanes or blocks have reached it. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k x : Nat} {w : H.E} {id : BarId}

private theorem Named.different {y : Ev Location} (ev : H.X.ev w=.own t (t,i) k y)
    (h : Effect y) : ¬H.X.mbUpdate w := by
  cases y <;> try contradiction
  case acc a =>
    obtain ⟨fp,op⟩ := a
    cases op <;> try contradiction
    case read => simp [mbUpdate,upd?,acc?,ev]
    case rmw s u bk v =>
      cases u <;> first | contradiction | simp [mbUpdate,upd?,acc?,ev]

theorem Named.actor (F : Frame H) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w (some 1,.bar x id)) :
    ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x ∧ id.val<11 ∧ ¬H.X.mbUpdate w := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.bar x id) := inferInstance
  cases ev : H.X.ev w with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own t q k y =>
    have ht := (Option.some.inj (H.owner ev hit)).symm
    obtain ⟨i,_,rfl,own⟩ := H.own ev
    obtain ⟨r,hr,st⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp st
    rw [In,fp_own ev,lone.mem] at hit
    obtain ⟨eq,small,eff⟩ := (record (id:=id) H ht F ev hr).1
      _ (List.mem_of_getElem? hs) y (List.mem_of_getElem? hj) x hit
    exact ⟨t,ht,eq,small,different ev eff⟩
  | unit z b =>
    obtain ⟨t,i,r,_,hr,_,mark⟩ := H.issuer ev
    obtain ⟨_,us,hu,a,ha,fp,_⟩ := Async.raw ev mark hr
    rw [In,fp_unit ev,fp,lone.mem] at hit
    have ht : t.1.val=1 := by
      obtain ⟨s,rfl⟩ := H.raw_record hr
      obtain ⟨_,_,rfl⟩ := Launches.mem_unit
        (List.mem_flatten.mpr ⟨us,hu,ha⟩ : a ∈ (s.map (fun l => (some t.1.val,l))).unit.flatten)
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
      exact Option.some.inj (Prod.mk.inj eq).1
    exact ((record (id:=id) H ht F mark hr).2 us hu a ha x hit).elim

theorem bar_phase (F : Frame H)
    (hit : H.X.In w (some 1,.bar x id)) (upd : H.X.mbUpdate w) : False := by
  have ni : ¬H.X.IsInit w := by
    rintro ⟨_,_,ev⟩
    simp [mbUpdate,upd?,acc?,ev] at upd
  obtain ⟨_,_,_,_,no⟩ := Named.actor F ni hit
  exact no upd

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.bar_phase
