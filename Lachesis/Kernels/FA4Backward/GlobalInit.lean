import Kernels.FA4Backward.ZeroPrior

/-! # The full global read and write contract

The classification includes every byte touched in incomplete executions,
both the returned values and auxiliary buffers. Only private reads within
the paired kernel are left to its local protocol. -/

namespace Lachesis.Backward
open Front Setup Exec

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {l : Place} {e w : H.E}

theorem History.global_initialized (D : Setup S) (ok : H.Sound)
    (rf : H.X.rf w l e) (sp : H.X.space l = .global) : H.X.wv w ≠ .leftover := by
  obtain ⟨wr,rd,hit,hi⟩ := H.ok.wf.rf_wf _ _ _ rf
  by_cases init : H.X.IsInit w
  case neg =>
    obtain ⟨_,num⟩ := History.heap_numeric D ok wr init hit sp
    simp [num]
  have ni := rd.not_init
  by_cases hp : (H.X.ctaOf e).1 = 0
  · obtain ⟨_,_,x,a,n,i,access,⟨hx,_,ev⟩|⟨_,_,ev⟩⟩ := Pre.global_event D ok hp ni hi sp
    · obtain ⟨b,bound,z,loc,rfl⟩ := access.location ev hi
      have one : D.Access x (D.c.base x+b) 1 := ⟨by omega,by omega,Nat.mod_one _,by decide⟩
      exact Main.Load.input_not_leftover hx one loc rf init
    simp [Reads,acc?,ev,Op.reads] at rd
  have start := History.started D ok ni hi sp
  by_cases hm : (H.X.ctaOf e).1 = 1
  · rcases Main.global_event D ok hm ni hi sp with feed|⟨issued,write⟩
    · exact feed.initialized ok rf init
    obtain ⟨_,_,bound,_,loc,rfl⟩ := issued.physical write hi
    exact start.accum D ok hp bound loc rf init
  obtain ⟨g,hg⟩ := H.post_job D ni hp hm
  obtain ⟨_,_,_,_,_,_,access,⟨eq,_,ev⟩|⟨_,_,ev⟩⟩ := Post.global_event D g ok hg ni hi sp
  · subst_vars
    obtain ⟨_,bound,_,loc,rfl⟩ := access.location ev hi
    exact start.accum D ok hp bound loc rf init
  simp [Reads,acc?,ev,Op.reads] at rd

theorem History.confined (D : Setup S) (ok : H.Sound)
    (reads : ∀ w l e, H.X.rf w l e → H.X.obj e = false → (H.X.ctaOf e).1 = 1 →
      H.X.space l ≠ .global → H.X.wv w ≠ .leftover) : Confined D.c D.A.ℓ H.X := by
  constructor
  · intro w l e rf obj
    by_cases sp : H.X.space l = .global
    · exact History.global_initialized D ok rf sp
    by_cases hp : (H.X.ctaOf e).1 = 0
    · exact Pre.non_global D ok hp rf obj sp
    by_cases hm : (H.X.ctaOf e).1 = 1
    · exact reads w l e rf obj hm sp
    obtain ⟨g,hg⟩ := H.post_job D (H.ok.wf.rf_wf _ _ _ rf).2.1.not_init hp hm
    exact Post.non_global D g ok hg rf obj sp
  intro e l wr ni hi sp
  obtain ⟨x,h,loc⟩ := Written.locate D ok wr ni hi sp
  exact ⟨x,h.fresh,loc⟩

end Lachesis.Backward
#print axioms Lachesis.Backward.History.global_initialized
#print axioms Lachesis.Backward.History.confined
