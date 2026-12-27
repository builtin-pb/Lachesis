import Kernels.GatedDelta.LoaderLoop
import Kernels.GatedDelta.LoaderPublish

/-! # Warp 9 loads the rows

It sets up three maps once and moves their end at each task. Then each
chunk's key, query and value tiles go into the next stage of their
rings, two copies each. At the end it waits until every stage is free. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Loader

def tree (d : KDecoded) (t : Thread k) : Tree :=
  Tree.tiles k <| Tree.seedMap t 0 <| Tree.seedMap t 1 <| Tree.seedMap t 2 <|
  Tree.fence (.thread .acqRel .cta) <| Tree.tiles k <| Tree.tiles k <|
  (List.range (tasks k t.1)).foldr (fun i q =>
    let s := seqNo k t.1 i
    Tree.bounds k s <| Tree.renew d t i [0,1,2] 5411 5476 <|
    (List.range (chunks k t.1 i)).foldr (fun j =>
      chunk t (pieceOf ((rows k s + 63)/64) j) (start k s) (rowEnd k t.1 i) (headNo k t.1 i) j
        (prior k t.1 i + j)) q) <|
  drain t.1 (prior k t.1 (tasks k t.1))

theorem fair (h : Setup k d) : (tree d t).Fair t 0 := by
  have hc := t.1.isLt
  refine .tiles (.seedMap (.seedMap (.seedMap (.fence (.tiles (.tiles ?_))))))
  refine Tree.Fair.loop (I := fun i => i) (fun i hi q sub => .bounds (h.seq_lt hc hi) ?_) ?_
  · refine .renew h hi (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl ?_
    refine Tree.Fair.loop (I := fun _ => i+1) (fun j _ q sub => ?_) sub
    have fill {p : Piece} {l : Port} {a v z : Nat} {q : Tree} (sub : Tree.Fair t (i+1) q) :
        Tree.Fair t (i+1) (fill t p l a (rowEnd k t.1 i) v j z q) := by
      have copy {u : Nat} {q : Tree} (hu : u < 2) (sub : Tree.Fair t (i+1) q) :
          Tree.Fair t (i+1) (copy t p l a (rowEnd k t.1 i) v j z u q) :=
        .whenElected (by interval_cases u <;> cases p <;> cases l <;> decide +kernel) (.load (by cases l <;> decide) hi sub) sub
      have sub := copy (u := 0) (by decide) (copy (u := 1) (by decide) sub)
      have acquire {q : Tree} (sub : Tree.Fair t (i+1) q) : Tree.Fair t (i+1) (acquire t l j q) := by
        unfold Loader.acquire; split <;> [exact .fence sub; exact sub]
      have sub := acquire sub
      exact .wait (.whenElected (by cases p <;> cases l <;> decide +kernel) (.arrive sub) sub)
    exact fill (fill (fill sub))
  · iterate 9 refine .wait ?_
    exact .quit

theorem project (hw : wp t = 9) :
    Tree.Projects (tree d t) (Protocol.trace k t.1 (wp t) (ln t) (decide (elected t))) := by
  rw [hw]
  refine .silent rfl (.seedMap _ _ (.seedMap _ _ (.seedMap _ _ (.silent rfl (.silent rfl (.silent rfl ?_))))))
  refine Tree.Projects.loop (fun i q ops sub => .bounds (.renew ?_)) (projected ..)
  change Tree.Projects _ (List.map _ (List.flatMap _ _) ++ ops)
  rw [List.map_flatMap]
  exact Tree.Projects.loop (fun j q ops sub => chunkProjects _ _ _ _ _ _ _ sub) sub

/-- The registers before task `i`. -/
def before (t : Thread k) (i : Nat) : Regs :=
  (103,task k t.1 i) :: (if i < tasks k t.1 then [(6479,seqNo k t.1 i),(6481,headNo k t.1 i)] else []) ++
    rings (prior k t.1 i) ++ kept t

/-- One task, from its bounds to the test for another. -/
theorem round (h : Setup k d) {i m n : Nat} (hi : i < tasks k t.1) {q : Tree}
    (cont : ∀ m, Walk (env k d t) n (if i+1 < tasks k t.1 then 5393 else 6358) m (before t (i+1)) q) :
    Walk (env k d t) (n + (1 + chunks k t.1 i) * Site.length) 5393 m (before t i)
      (Tree.bounds k (seqNo k t.1 i) <| Tree.renew d t i [0,1,2] 5411 5476 <|
        (List.range (chunks k t.1 i)).foldr (fun j =>
          chunk t (pieceOf ((rows k (seqNo k t.1 i) + 63)/64) j) (start k (seqNo k t.1 i)) (rowEnd k t.1 i) (headNo k t.1 i) j
            (prior k t.1 i + j)) q) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have hs := h.seq_lt hc hi
  have pos := h.rows_pos hs
  have small : (rows k (seqNo k t.1 i)+127)/128 < 2^30 := by
    have := h.rows_le hs; have := h.total_le; omega
  rw [show before t i = (103,task k t.1 i)::(6479,seqNo k t.1 i)::(6481,headNo k t.1 i)::(rings (prior k t.1 i) ++ kept t) by
    unfold before; rw [ite_eq_left hi]; rfl]
  refine Go.mono (n := n + 30 + chunks k t.1 i * 200 + 40 + 100) ?_ (by rw [show Site.length = 7598 from rfl]; omega)
  refine Go.mono (Walk.bounds h (n := n + 30 + chunks k t.1 i * 200 + 40 + 80) .loader (by decide) hs rfl rfl rfl ?_) (by omega)
  rw [show Role.loader.boundPc + 15 = 5408 from rfl]
  simp only [Role.boundValues,Role.boundReg,Role.width,reduceCtorEq,↓reduceIte,Nat.add_one_sub_one,List.cons_append,List.nil_append]
  refine Go.alu ht rfl rfl rfl rfl rfl (w := 2*((rows k (seqNo k t.1 i)+127)/128)) (by rw [a_shl (P := 2) rfl]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (w := 0)
    (by rw [a_lts,signed_nat (by omega),signed_nat (by decide),ind_eq]; omega) (Go.past ht rfl rfl rfl rfl ?_)
  refine Go.mono (Walk.renew h (n := n + 30 + chunks k t.1 i * 200 + 40 + 2 + 21 + 19 + 19) (r := 6501) (by decide +kernel) rfl rfl rfl rfl rfl fun m => ?_) (by omega)
  refine Walk.change h 0 rfl (by keep) (fun m => ?_) _
  refine Walk.change h 1 rfl (by keep) (fun m => ?_) _
  refine Walk.change h 2 rfl (by keep) (fun m => ?_) _
  refine Walk.barWarp h rfl rfl (Walk.fence h rfl rfl ?_)
  refine Go.sel ?_ (chunked h hi _ (fun m => ?_) _)
  · keep
  · have cont := cont m
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (h.nextTask hc hi) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (h.hasNext hc hi) ?_
    iterate 14 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    unfold before at cont
    split at cont
    · have hn := (h.task_iff hc).mpr ‹i+1 < _›
      refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ (Go.mono cont (by omega)))
      refine ⟨rfl,congrArg some (h.seqValue hc ‹_› (.inl rfl) (.inl rfl)),congrArg some ((congrArg (fun q => AluOp.apply (.sub 32)
        [task k t.1 (i+1),AluOp.apply (.mulLo 32) [q,(k.arg 25).field 0 4]]) (h.div32 hn (.inl rfl))).trans (h.mod32 hn)),?_⟩
      keep
    · exact Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel (by keep) (Go.mono cont (by omega)))

theorem path (h : Setup k d) (hr : role (wp t) = .loader) : Role.Path d t .loader (tree d t) := by
  have hw : wp t = 9 := by have := h.wp_lt t; unfold role at hr; split_ifs at hr <;> first | assumption | cases hr
  refine ⟨fun m => ?_,project hw⟩
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos : 0 < tasks k t.1 := Nat.succ_pos _
  have hn := (h.task_iff hc).mpr pos
  rw [budget_left,show Role.loader.pc = 5306 from rfl]
  refine Go.sel (b' := (103,task k t.1 0) :: held t) (by rw [← first_task]; exact h.held (by decide) t)
    (Go.mono (n := left k t.1 0 + 100 + 50 + 16 + 16 + 16 + 4) ?_ (by rw [show Site.length = 7598 from rfl]; omega))
  refine Walk.tiles h rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (first_task (k := k) t.1 ▸ h.firstTask hc) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.past ht rfl rfl rfl rfl ?_)
  refine Walk.seedMap h 0 rfl rfl rfl (Walk.seedMap h 1 rfl rfl rfl (Walk.seedMap h 2 rfl rfl rfl ?_))
  refine Walk.fence h rfl rfl (Walk.tiles h rfl rfl ?_)
  refine Go.alu ht rfl rfl rfl rfl rfl (first_task (k := k) t.1 ▸ h.firstTask hc) ?_
  iterate 6 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  iterate 17 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.stepWork t (j := 1) (by decide)) ?_
  refine Walk.tiles h rfl rfl ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.mono (Go.sel (b' := before t 0) ?_ (Walk.loop (F := fun i => left k t.1 i + 100) (head := 5393) (stop := 6358)
    (fun i hi q cont m => Go.mono (round h hi (cont := cont)) ?_) pos (fun m => ?_) _)) (by omega)
  · unfold before
    rw [ite_eq_left pos,show prior k t.1 0 = 0 from rfl]
    refine ⟨rfl,congrArg some (h.seqValue hc pos (.inr rfl) (.inl rfl)),congrArg some ((congrArg (fun q => AluOp.apply (.sub 32)
      [task k t.1 0,AluOp.apply (.mulLo 32) [q,(k.arg 25).field 0 4]]) (h.div32 hn (.inr rfl))).trans (h.mod32 hn)),?_⟩
    keep
  · rw [left_step k t.1 hi]; omega
  · refine Go.mono (n := 30+70) (Go.sel ?_ (drained h hw _)) (by omega)
    unfold before; rw [ite_eq_right (lt_irrefl _)]; keep

end Loader
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Loader.path
#print axioms Lachesis.GatedDelta.Loader.fair
