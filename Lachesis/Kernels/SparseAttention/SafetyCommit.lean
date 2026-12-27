import Kernels.SparseAttention.SafetyPrior
import Kernels.SparseAttention.HangSeats

/-! # Feeding scalar Tensor Memory loads by commits

An issuer which has signalled the completion of any score or value
batch has already initialized that whole accumulator. The commit
reports all those earlier units to the warp's successful wait. -/

namespace Lachesis.SparseAttention.Safety
open Front Memory Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {c h z i j w p I o m n g phase : Nat} {e a : H.E} {S : Memory.Cursor} {reg : Region}

private theorem committed (O : Order H) (site : H.AtTick s g (.arrive o phase 0))
    (ev : H.X.ev a = .own s (s,g) 0 (.issue .commit)) :
    ∃ r, (H.runs s)[g]? = some r ∧ r.own[0]? = some [.issue .commit] ∧ r.unit ≠ [] := by
  obtain ⟨r,hr,tag,_⟩ := O.clock.tag site
  obtain ⟨_,l,eq,at_⟩ := H.own ev
  cases eq
  rw [own_at hr] at at_
  refine ⟨_,hr,?_⟩
  cases tag with
  | commit => exact ⟨rfl,by simp⟩
  | _ => cases l <;> cases at_

theorem earlier_commit (he : (k.prog d).Executes H.runs H.X)
    (O : Order H) (issuer : Issuer s) (soft : wp t < 4) (same : s.1 = t.1)
    (ready : Region.PriorWrite reg s.1 (Tree.program s (tasks k H.runs s.1)))
    (col : reg.columns z) (lo : h < 128) (hit : H.X.In e (.cell t.1 h z))
    (use : Tensor H e t i w p I h z S .tcLd (some .tmem) false)
    (stamp : Stamp H t S n)
    (give : Pulse s ⟨w,p,I⟩ (Progress.give g o phase 0))
    (wait : Pulse t ⟨w,p,I⟩ (Progress.wait m o (phase+1))) (le : m ≤ n)
    (box : 229416 ≤ o ∧ o < 229488) (done : reg.writer.committed = true)
    (needed : ∀ r : Rec, r.own[0]? = some [.issue .commit] → r.unit ≠ [] →
      reg.uses (some (.arrive o phase 0)) r) : EarlierWrite H t.1 h z e := by
  have cell : Bank.Cell o := by unfold Bank.Cell; omega
  have job := on_route use.visit
  obtain ⟨v,hv,fi⟩ := use.body.head
  obtain ⟨q,b,y,tick,ew,base⟩ := stamp.acquire O.clock use.enter use.site.mark.1 hv
    use.site.tc cell job wait le
  have route : (⟨w,p,I⟩ : Job) ∈ work k H.runs s.1 := by rw [same];exact job
  obtain ⟨l,u,signal,_,tag,ea,es,sync⟩ := O.commit same box route give tick ew
  obtain ⟨r,hr,head,unit⟩ := committed O tag ea
  obtain ⟨_,_,_,_,_,path,hg,node,tick⟩ := tag
  cases hr.symm.trans hg
  have earlier := Region.earlier ready path node (by rw [tick]; exact needed _ head unit)
  obtain ⟨j,lt,f,left,hf⟩ := Region.prior he col lo earlier
  rw [same] at hf
  obtain ⟨d,hd,fd⟩ := left.head
  have iss : H.X.issueOf f ≠ none := by rw [fd]; nofun
  have report := Exec.Issued.reported (x := f) (i := d) (a := reg.writer) (s := signal)
    ⟨fd,by rw [asyncOp,hd]⟩ (not_object O.clock hf iss) done (H.po hd ea (.inl lt))
    (by rw [asyncOp,ea]) (by rw [issueOf,es])
  have path := sync.base (by rintro ⟨_,_,_,_,h⟩; rw [es] at h; cases h)
    (not_restrictedFence_acc ew)
  have given : H.X.ReportedTo f v := ⟨signal,report,path.trans base⟩
  have diff : s ≠ t := by intro eq; have := issuer.1; rw [eq] at this; omega
  exact ⟨f,hf,iss,left.writes.mpr rfl,
    left.cause use.body (.inl diff) hf hit (fun _ => nofun) use.site.noMap
      (given.base (use.plain O.clock hit) fi)⟩

end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.earlier_commit
