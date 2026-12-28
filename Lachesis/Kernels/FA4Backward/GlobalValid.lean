import Kernels.FA4Backward.Ownership
import Kernels.FA4Backward.Ring.Induction
import Kernels.FA4Backward.Post.SafeValid
import Kernels.FA4Backward.Pre.SafeValid

/-! # Global writes cannot become object values

Each read-modify-write depends on its old value. Induction on that
dependency rules out object propagation even without knowing which
of two concurrent addends came first. -/

namespace Lachesis.Backward
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {e w : H.E} {l : Place}

theorem History.simple (D : Setup S) (ok : H.Sound) (ni : ¬ H.X.IsInit e)
    (other : (H.X.ctaOf e).1 ≠ 1) : SimpleAccess H e := by
  by_cases hp : (H.X.ctaOf e).1 = 0
  · exact Pre.valid D ok hp ni
  obtain ⟨g,hg⟩ := H.post_job D ni hp other
  exact Post.valid D g ok hg ni

theorem History.heap_place (D : Setup S) (ok : H.Sound) (ni : ¬ H.X.IsInit e)
    (hi : H.X.In e l) (sp : H.X.space l = .global) :
    ∃ b d, l = (none, Loc.heap b d) := by
  by_cases hp : (H.X.ctaOf e).1 = 0
  · obtain ⟨_,_,a⟩ := Pre.global_event D ok hp ni hi sp
    exact a.location hi
  by_cases hm : (H.X.ctaOf e).1 = 1
  · rcases Main.global_event D ok hm ni hi sp with feed|⟨issued,wr⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,loc,rfl⟩ := feed
      obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
      exact ⟨_,_,rfl⟩
    obtain ⟨_,_,_,_,loc,rfl⟩ := issued.physical wr hi
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
    exact ⟨_,_,rfl⟩
  obtain ⟨g,hg⟩ := H.post_job D ni hp hm
  obtain ⟨_,_,a⟩ := Post.global_event D g ok hg ni hi sp
  exact a.location hi

theorem History.heap_init_plain (D : Setup S) (ok : H.Sound) (ni : ¬ H.X.IsInit e)
    (hi : H.X.In e l) (sp : H.X.space l = .global)
    (init : H.X.IsInit w) (hw : H.X.In w l) : (H.X.wv w).obj = false := by
  obtain ⟨b,d,rfl⟩ := History.heap_place D ok ni hi sp
  obtain ⟨l,v,ev⟩ := init
  simp only [In,fp,ev,List.mem_singleton] at hw
  subst l
  rw [wv,ev,H.graph.initial_value ev]
  change (match S.init b d with | some n => Val.num n.val | none => .leftover).obj = false
  split <;> rfl

theorem History.heap_numeric (D : Setup S) (ok : H.Sound)
    (wr : H.X.Writes e) (ni : ¬ H.X.IsInit e) (hi : H.X.In e l) (sp : H.X.space l = .global) :
    ∃ n, H.X.wv e = .num n := by
  refine Ring.Plan.Protocol.induct_before H.ok H.graph.finite_noninitial
    (P:=fun e => H.X.Writes e → ¬ H.X.IsInit e → ∀ l, H.X.In e l →
      H.X.space l = .global → ∃ n, H.X.wv e = .num n) ?_ e wr ni l hi sp
  intro a ih wa na b hb sb
  by_cases m : (H.X.ctaOf a).1 = 1
  · refine ((Main.writer D ok m na hb sb wa).numeric wa ?_).1
    intro u p rf hp
    obtain ⟨wu,_,hit,here⟩ := H.ok.wf.rf_wf _ _ _ rf
    by_cases init : H.X.IsInit u
    · exact History.heap_init_plain D ok na here hp init hit
    have prior : H.X.Before u a := .single (.inr (.inr ⟨p,rf⟩))
    obtain ⟨n,eq⟩ := ih u prior init wu init p hit hp
    rw [eq]; rfl
  exact (History.simple D ok na m).numeric wa b hb (.inl sb)

theorem History.global_plain (D : Setup S) (ok : H.Sound) (ni : ¬ H.X.IsInit e)
    (w l) (rf : H.X.rf w l e) (sp : H.X.space l = .global) : (H.X.wv w).obj = false := by
  obtain ⟨wr,_,hit,here⟩ := H.ok.wf.rf_wf _ _ _ rf
  by_cases init : H.X.IsInit w
  · exact History.heap_init_plain D ok ni here sp init hit
  obtain ⟨n,eq⟩ := History.heap_numeric D ok wr init hit sp
  rw [eq]; rfl

end Lachesis.Backward
#print axioms Lachesis.Backward.History.global_plain
