import Kernels.GatedDelta.OutputTask
import Kernels.GatedDelta.OutputFair

/-! # Warp 11, from its first line to its exit

After the last task the warp waits until every stage of its two rings
is free. -/

namespace Lachesis.GatedDelta.Output
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {q : Tree}

/-- The waits for the five stages of one ring. -/
theorem swept (h : Setup k d) (c : Fin 2) {i z : Nat}
    (cont : ∀ m, Walk (env k d t) n (7556+40*c.val) m (rings 4 z ++ [(95,1024)]) q) (m : Nat) :
    Walk (env k d t) (n+70) (7516+40*c.val) m (rings 4 z ++ [(95,1024)])
      ((List.range 5).foldr (fun a => Tree.await t.1 (if c = 0 then .gate else .beta) true i (z+a) 0) q) := by
  fin_cases c
  all_goals
    refine Go.mono (n := n+40) (Loader.await h _ z ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_) (by omega)
    refine Loader.advance h _ z ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
    refine Loader.await h _ (z+1) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
    refine Loader.advance h _ (z+1) ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
    refine Loader.await h _ (z+2) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
    refine Loader.advance h _ (z+2) ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
    refine Loader.await h _ (z+3) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
    refine Loader.advance h _ (z+3) ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
    refine Loader.await h _ (z+4) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
    exact Go.sel (by keep) (cont _)

theorem path (h : Setup k d) (hr : role (wp t) = .output) : Role.Path d t .output (tree d t) := by
  have hw : wp t = 11 := by have := h.wp_lt t; unfold role at hr; split_ifs at hr <;> first | omega | cases hr
  refine ⟨fun m => ?_,project hw⟩
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos : 0 < tasks k t.1 := Nat.succ_pos _
  have hn := (h.task_iff hc).mpr pos
  rw [budget_left,show Role.output.pc = 6426 from rfl]
  refine Go.sel (b' := GatedDelta.held t) (h.held (by decide) t).2
    (Go.mono (n := left k t.1 0 + 200 + 60 + 16) ?_ (by rw [show Site.length = 7598 from rfl]; omega))
  refine Walk.tiles h rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (w := task k t.1 0) ((a_mov _).trans (first_task _)) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (first_task (k := k) t.1 ▸ h.firstTask hc) ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.past ht rfl rfl rfl rfl (Walk.seedMap h 3 rfl rfl rfl (Walk.fence h rfl rfl (Walk.tiles h rfl rfl ?_)))
  refine Go.alu ht rfl rfl rfl rfl rfl (first_task (k := k) t.1 ▸ h.firstTask hc) ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  iterate 6 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.stepWork t (j := 3) (by decide)) ?_
  iterate 8 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Walk.tiles h rfl rfl ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.mono (Go.sel (b' := before t 0) ?_ (Walk.loop (F := fun i => left k t.1 i + 200) (head := 6480) (stop := 7516)
    (fun i hi q cont m => Go.mono (rounded h hi (cont := cont)) ?_) pos (fun m => ?_) _)) (by omega)
  · unfold before
    rw [ite_eq_left pos,show prior k t.1 0 = 0 from rfl]
    refine ⟨rfl,congrArg some (h.seqValue hc pos (.inr rfl) (.inl rfl)),congrArg some ((congrArg (fun q => AluOp.apply (.sub 32)
      [task k t.1 0,AluOp.apply (.mulLo 32) [q,(k.arg 25).field 0 4]]) (h.div32 hn (.inr rfl))).trans (h.mod32 hn)),?_⟩
    keep
  · rw [left_step k t.1 hi]; omega
  · refine Go.mono (n := 2+70+70) (Go.sel ?_ (swept h 0 (swept h 1 fun m => Walk.quit h rfl rfl) _)) (by omega)
    unfold before; rw [ite_eq_right (lt_irrefl _)]; keep

end Lachesis.GatedDelta.Output
#print axioms Lachesis.GatedDelta.Output.path
#print axioms Lachesis.GatedDelta.Output.fair
