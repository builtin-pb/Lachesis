import Kernels.TopkMask.LaneAccess
import Kernels.TopkMask.LaneMeet

/-! # Resource values at the seven meetings

The warp word counts arrivals. For barrier zero we use the phase
invariant of the block's barrier history. Both facts hold on an
admitted prefix. A read or an update of either word is defined,
and neither word can hold an allocator or register debt.
-/

namespace Lachesis.TopkMask.Lane.Meeting
open Front Exec
variable {S : Launches} {t : S.Thread} {H : History S} {e : H.E} {q : S.Thread × Nat}
    {m pc k j : Nat} {x : Ev (Option Nat × Loc)} {r : Record} {ι : H.E → Nat}

private theorem access_place (hm : Meeting t m pc r)
    (he : H.X.ev e = .own t q k x) (hr : (r.own[k]?).bind (·[j]?) = some x)
    (hx : ∃ a, x = .acc a) :
    H.X.In e ((S.prog.env t).meet full m) ∨ H.X.In e ((S.prog.env t).bar 0) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨_,rfl|rfl|rfl|rfl⟩ := hm.access hr
  all_goals
    rw [In,In,fp_own he,History.meet,History.bar]
    first | exact .inl (List.mem_singleton.mpr rfl) | exact .inr (List.mem_singleton.mpr rfl)

theorem defined (hm : Meeting t m pc r)
    (he : H.X.ev e = .own t q k x) (hr : (r.own[k]?).bind (·[j]?) = some x)
    (B : H.X.BarWord ((S.prog.env t).bar 0) (t.1.val,t.2.1.val) 0 1024 (fun _ => 1) ι)
    {a : Σ p, Op H.E p} (ha : a ∈ H.X.acc? e) : a.2.defined = true := by
  have hacc : ∃ a, x = .acc a := by
    cases x with
    | acc a => exact ⟨a,rfl⟩
    | _ => simp [acc?,he] at ha
  rcases hm.access_place he hr hacc with hl|hl
  · have C := full_counted H t m
    rw [History.meet] at C hl
    exact C.defined H.graph H.ok hl ha
  rw [History.bar] at B hl
  obtain ⟨u,_,arr|⟨p,wait⟩⟩ := B.acc e hl (not_init_own he)
  · obtain ⟨s,hs,hc⟩ := B.rv_bar H.ok (BarWord.arr_ev arr).1 hl
    obtain ⟨_,_,v,hv⟩ := arr
    simp [rv,acc?,hv,Op.rv?] at hs
    simp [acc?,hv] at ha
    subst a
    subst v
    rcases hc with hc|hc <;> simp [Op.defined,Upd.eval,BarState.arrive,hc]
  · obtain ⟨s,hs,_⟩ := B.rv_bar H.ok (BarWord.wait_ev wait).1 hl
    obtain ⟨_,_,v,hv⟩ := wait
    simp [rv,acc?,hv,Op.rv?] at hs
    simp [acc?,hv] at ha
    subst a
    subst v
    rfl

theorem not_owed (hm : Meeting t m pc r)
    (he : H.X.ev e = .own t q k x) (hr : (r.own[k]?).bind (·[j]?) = some x)
    (B : H.X.BarWord ((S.prog.env t).bar 0) (t.1.val,t.2.1.val) 0 1024 (fun _ => 1) ι)
    (hw : H.X.Writes e) : (H.X.wv e).owed = false := by
  have hacc : ∃ a, x = .acc a := by
    cases x with
    | acc a => exact ⟨a,rfl⟩
    | _ => simp [Writes,acc?,he] at hw
  rcases hm.access_place he hr hacc with hl|hl
  · have C := full_counted H t m
    rw [History.meet] at C hl
    exact C.owed H.graph H.ok hw hl
  rw [History.bar] at B hl
  obtain ⟨_,hs,_⟩ := B.wv_bar H.ok hw hl
  rw [hs]
  rfl

end Lachesis.TopkMask.Lane.Meeting
#print axioms Lachesis.TopkMask.Lane.Meeting.defined
#print axioms Lachesis.TopkMask.Lane.Meeting.not_owed
