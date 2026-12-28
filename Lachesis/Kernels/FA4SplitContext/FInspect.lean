import Kernels.FA4SplitContext.FBoot
import Kernels.FA4SplitContext.CorrRoute

/-! # Actual records past the forward parameter loads -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k : Nat} {r : Record} {y : Ev Location} {s z : State}

private theorem toRoute {rs : List Record}
    (run : Issues (S.prog.env t) s rs z)
    (vis : ∀ j w, rs[j]? = some w → H.Visible t (i+j) w) :
    Corr.Route H t i s rs.length z := by
  induction rs generalizing i s with
  | nil =>
    obtain rfl : z = s := run
    exact .done _ _
  | cons r rs ih =>
    obtain ⟨s',step,rest⟩ := run
    refine .step step (vis 0 r rfl) (ih rest ?_)
    intro j w hw
    rw [show i + 1 + j = i + (j+1) by omega]
    exact vis (j+1) w hw

theorem inspect (F : Frame H) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) (use : ¬ Seed.Quiet r) :
    ∃ b s z, b.pc = 31 ∧ Knows b (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)) ∧
      Corr.Route H t 33 b (i-33) s ∧ Next (S.prog.env t) s r z := by
  obtain ⟨b,v,hs,le,run⟩ := Seed.boot F ht ev (by
    intro w hw
    cases Option.some.inj (hr.symm.trans hw)
    exact use)
  have here : ((H.runs t).drop 33)[i-33]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le le,hr]
  obtain ⟨s,z,pre,step,_⟩ := Dispatch.issues_at run here
  refine ⟨b,s,z,hs.pc,hs.kn,?_,step⟩
  have len : (((H.runs t).drop 33).take (i-33)).length = i-33 :=
    List.length_take_of_le (List.getElem?_eq_some_iff.mp here).1.le
  suffices h : Corr.Route H t 33 b (((H.runs t).drop 33).take (i-33)).length s by
    rwa [len] at h
  refine toRoute pre ?_
  intro j w hw
  have lt := (List.getElem?_eq_some_iff.mp hw).1
  rw [len] at lt
  rw [List.getElem?_take_of_lt lt,List.getElem?_drop] at hw
  exact H.visible_before ev (by omega) hw

end Lachesis.FA4SplitContext.Tile
