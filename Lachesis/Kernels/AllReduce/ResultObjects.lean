import Kernels.AllReduce.ResultOps
import Kernels.AllReduce.Bar.Word
import Kernels.AllReduce.Meet.Counter

/-! # Validity of the two kinds of synchronization word -/

namespace Lachesis.AllReduce.History.Sound
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {e : H.E}
    {A : H.Control} (K : PushPlans A.path) (N : NormPlans A.path)
include K N

open Classical in
theorem cta {o c n} (hit : H.X.In e (o,.bar c n)) (no : ¬H.X.IsInit e) : H.Sound e := by
  obtain ⟨u,hu,d,rfl,rfl,rfl,h⟩ := bar_stage A.path A.aligned K N hit no
  have hw := bar_word A.path A.aligned K N d u hu
  obtain ⟨hr,_,fp⟩ := h.shape
  constructor
  · intro op mem
    obtain ⟨s,val,ok⟩ := hw.rv_bar H.ok hr hit
    rcases h with ev|⟨_,ev⟩
    · simp only [CtaBar.arrive] at ev
      simp [acc?,ev,rv] at mem val
      subst op
      simp [Op.defined,val,Upd.eval,BarState.arrive,ok]
    · simp only [CtaBar.wait] at ev
      simp [acc?,ev,rv] at mem val
      subst op
      simp [Op.defined,val,Cond.eval]
  · rcases h with ev|⟨_,ev⟩ <;>
      simp [mbUpdate,upd?,acc?,ev,CtaBar.arrive,CtaBar.wait]
  · intro write
    obtain ⟨s,val,_⟩ := hw.wv_bar H.ok write hit
    rw [val]; rfl
  · intro o v tag hv
    rw [In,fp,List.mem_singleton] at hv
    cases hv
    contradiction

theorem warp {κ : Fin S.launches.length} {c w n} (hit : H.X.In e (some κ.val,.meet c w full n))
    (no : ¬H.X.IsInit e) : H.Sound e := by
  have hw := counted A.path A.aligned K N κ c w n
  refine ⟨fun _ => hw.defined H.graph H.ok hit,?_,fun write => hw.owed H.graph H.ok write hit,?_⟩
  · rcases hw.acc e hit no with ⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩ <;>
      simp [mbUpdate,upd?,acc?,ev]
  intro o v tag hv
  cases hw.one hit hv
  contradiction

end Lachesis.AllReduce.History.Sound
