import Kernels.SparseAttention.NamedCover
import Kernels.SparseAttention.SecureResource

/-! # A named barrier reads one object, including at the last wait of a prefix -/

namespace Lachesis.SparseAttention.Named
open Front Exec Ring

theorem protect_bar {k : KLaunch} {d : KDecoded} (H : History k d) {done : Prop}
    (c : Nat) (b : Bar) : Secure H (.bar c b.id) done := by
  obtain ⟨_,_,_,_,_,_,_,space,_⟩ := id H.graph
  have R := rules (covered H c b)
  have mode {e : H.E} (hi : ¬H.X.IsInit e) (hl : H.X.In e (.bar c b.id)) :
      H.X.Reads e ∧ H.X.obj e = true ∧ H.X.fp e = [.bar c b.id] := by
    obtain ⟨_,_,_,_,_,ev|ev⟩ := covered H c b e hl hi
    · simp [Exec.Reads,Exec.acc?,Exec.obj,Exec.fp,ev,arrival,Op.reads,Op.obj,Upd.obj,Ev.fp]
    · simp [Exec.Reads,Exec.acc?,Exec.obj,Exec.fp,ev,passage,Op.reads,Op.obj,Cond.obj,Ev.fp]
  refine .resource (by rw [space]; rfl) (fun _ hi hl => ⟨(mode hi hl).1,(mode hi hl).2.1⟩)
    (fun _ _ hi hj hl hl' => .inr ⟨(mode hi hl).2.1,(mode hj hl').2.1,fun l => by
      rw [Exec.In,Exec.In,(mode hi hl).2.2,(mode hj hl').2.2]⟩)
    (fun {e} hi hl => ?_) fun _ a hw hi hl _ => ?_
  · obtain ⟨t,i,u,v,site,ev|ev⟩ := covered H c b e hl hi
    · have arr : (plan H c b).arr () (turn (H.runs t) c b i) (seat t b) e :=
        ⟨t,i,u,v,site,rfl,rfl,ev⟩
      exact ((R.good H.ok e).arr arr).defined
    · have acq : Acquire H.X e (.past u.phase) := ⟨_,_,_,_,_,_,ev⟩
      exact (acq.returns H.ok).defined
  · obtain ⟨t,i,u,v,site,ev|ev⟩ := covered H c b a hl hi
    · have arr : (plan H c b).arr () (turn (H.runs t) c b i) (seat t b) a :=
        ⟨t,i,u,v,site,rfl,rfl,ev⟩
      obtain ⟨_,_,hh⟩ := ((R.good H.ok a).arr arr).history
      rw [hh.value]; rfl
    · simp [Exec.Writes,Exec.acc?,ev,passage,Op.writes] at hw

theorem no_update {k : KLaunch} {d : KDecoded} {H : History k d} {c : Nat} {b : Bar}
    {e : H.E} (hi : ¬H.X.IsInit e) (hl : H.X.In e (.bar c b.id)) : ¬H.X.mbUpdate e := by
  obtain ⟨_,_,_,_,_,ev|ev⟩ := covered H c b e hl hi <;>
    simp [mbUpdate,upd?,acc?,ev,arrival,passage,Op.mapR]

end Lachesis.SparseAttention.Named

namespace Lachesis.SparseAttention.History
open Front Exec

theorem meet_word {k : KLaunch} {d : KDecoded} {H : History k d}
    (hr : (k.prog d).Runs H.runs) (he : (k.prog d).Executes H.runs H.X)
    (c w mask m : Nat) :
    Secure H (.meet c w mask m) ((k.prog d).Complete H.runs) ∧
      ∀ {e}, ¬H.X.IsInit e → H.X.In e (.meet c w mask m) → ¬H.X.mbUpdate e := by
  have unpaired : Warp.Apart k d := .unpaired (by rw [H.setup.program]; rfl)
  have hc := Warp.meet_counted unpaired hr.later he.upTo c w mask m
  refine ⟨.resource (by rw [he.space]; rfl) hc.reads hc.atomic
    (fun _ hl _ h => hc.defined he.upTo H.ok hl h)
    (fun _ _ hw _ hl _ => hc.owed he.upTo H.ok hw hl),?_⟩
  intro e hi hl
  rcases hc.acc e hl hi with
    ⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩ <;>
    simp [mbUpdate,upd?,acc?,ev,Op.mapR]

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.Named.protect_bar
#print axioms Lachesis.SparseAttention.History.meet_word
