import Kernels.FA4Backward.GlobalValid
import Kernels.FA4Backward.Post.Safe
import Kernels.FA4Backward.Pre.Safe

/-! # Ordering through the stream

A start wait protects all actual global accesses, including uncommitted
reduction updates. A private byte always retains its launch tag. -/

namespace Lachesis.Backward
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {D : Setup S} {a b o : H.E}
  {l : Place} {t : S.Thread}

def Started (H : History S) (b : H.E) : Prop :=
  ∃ t : S.Thread, (H.X.ctaOf b).1 = t.1.val ∧ H.X.Plain b ∧
    (H.X.proxy b ≠ .tensormap ∧ H.X.proxy b ≠ .texture) ∧
    (S.launches[t.1].prereqs ≠ [] →
      ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ H.X.Later w b)

theorem HeapEvent.started {inputs outputs} (hb : HeapEvent D H b t inputs outputs) :
    Started H b := by
  obtain ⟨_,_,_,_,_,⟨_,_,ev⟩|⟨_,_,ev⟩⟩ := hb <;>
    refine ⟨t,by rw [H.graph.own_cta ev]; rfl,⟨by rw [tcgen05,ev],?_⟩,
      by simp [proxy,ev],fun hn => H.starts hn ev ?_⟩
  all_goals simp [issueOf,IsStart,ev]

theorem Started.unit {q k y op}
    (own : H.X.ev o = .own t q k (.issue op)) (ev : H.X.ev b = .unit o y)
    (np : H.X.proxy b ≠ .tensormap ∧ H.X.proxy b ≠ .texture)
    (nt : H.X.tcgen05 o = false) (no : H.X.obj b = false) : Started H b := by
  obtain ⟨u,who,ct⟩ := H.issuer (e:=b) (by simp [IsInit,ev])
  simp only [thOf,ev,own,Option.some.injEq] at who
  subst u
  refine ⟨t,ct,⟨by rw [tcgen05,ev],?_⟩,np,fun hn => H.unit_start hn own ev⟩
  intro f iss
  simp only [issueOf,ev,Option.some.injEq] at iss
  subst f
  exact ⟨nt,no⟩

theorem History.started (D : Setup S) (ok : H.Sound) (nb : ¬ H.X.IsInit b)
    (ib : H.X.In b l) (sp : H.X.space l = .global) : Started H b := by
  by_cases hp : (H.X.ctaOf b).1 = 0
  · obtain ⟨_,_,h⟩ := Pre.global_event D ok hp nb ib sp
    exact h.started
  by_cases hm : (H.X.ctaOf b).1 = 1
  · rcases Main.global_event D ok hm nb ib sp with feed|⟨issued,wr⟩
    · obtain ⟨_,_,_,_,_,_,own,read,_⟩ := feed
      refine Started.unit own read ?_ (by rw [tcgen05,own]; rfl) (by rw [obj,acc?,read]; rfl)
      simp [proxy,read,Op.operand?]
      split_ifs <;> decide
    obtain ⟨_,_,_,name,_⟩ := H.graph
    obtain ⟨_,_,_,_,_,_,_,_,_,_,r,own,iss⟩ := issued
    obtain ⟨_,_,_,ev⟩ := Main.Reduction.unit_position name r own iss wr
    refine Started.unit own ev ?_ (by rw [tcgen05,own]; rfl) (by rw [obj,acc?,ev]; rfl)
    simp [proxy,ev,Bulk.update,Op.operand?]
    split_ifs <;> decide
  obtain ⟨g,hg⟩ := H.post_job D nb hp hm
  obtain ⟨_,_,h⟩ := Post.global_event D g ok hg nb ib sp
  exact h.started

theorem Started.after (start : Started H b) (D : Setup S)
    (na : ¬ H.X.IsInit a) (lt : (H.X.ctaOf a).1 < (H.X.ctaOf b).1) : H.X.Cause a b := by
  obtain ⟨t,ct,plain,np,began⟩ := start
  obtain ⟨u,who,cu⟩ := H.issuer na
  rw [ct,cu] at lt
  exact H.visible D.inv D.ls lt who began ct plain np

end Lachesis.Backward
