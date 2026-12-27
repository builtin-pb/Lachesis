import Kernels.GatedDelta.ProductGroups
import Kernels.GatedDelta.ProductFair
import Kernels.GatedDelta.ProductTask

/-! # Warp 8 issues K·Kᵀ and Q·Kᵀ

Its chunks come in pairs. The text is checked against `pair` once for
each stage and parity of the four rings, which repeat every 8 chunks. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}
namespace First

/-- Two chunks from the even `n` on, KK of both and then QK of both, in slots 0 and 1. -/
def pair : List Step :=
  [⟨none,.await .kk true 0⟩, ⟨none,.await .key false 0⟩, ⟨none,.fence .tcAfter⟩] ++ Contraction.kk.steps 0 ++
  [⟨some 4059,.commit .kk false 0⟩,
   ⟨none,.await .kk true 1⟩, ⟨none,.await .key false 1⟩, ⟨none,.fence .tcAfter⟩] ++ Contraction.kkNext.steps 1 ++
  [⟨some 4195,.commit .kk false 1⟩,
   ⟨none,.await .query false 0⟩, ⟨none,.await .kk true 0 1⟩, ⟨none,.fence .tcAfter⟩] ++ Contraction.qk.steps 0 ++
  [⟨some 4369,.commit .kk false 0 1⟩,
   ⟨none,.await .query false 1⟩, ⟨none,.await .kk true 1 1⟩, ⟨none,.fence .tcAfter⟩] ++ Contraction.qkNext.steps 1 ++
  [⟨some 4546,.commit .kk false 1 1⟩, ⟨some 4550,.fence (.restricted (.sharedCta false))⟩,
   ⟨some 4554,.commit .query true 0⟩, ⟨some 4558,.commit .query true 1⟩,
   ⟨some 4562,.commit .key true 0⟩, ⟨some 4566,.commit .key true 1⟩]

def tree (t : Thread k) : Tree :=
  Tree.tiles k <| Tree.bar t 3895 .alloc <| Tree.handleRead t.1 <| Tree.tiles k <|
  (List.range (tasks k t.1)).foldr (fun i q => Tree.bounds k (seqNo k t.1 i) <|
    (List.range (chunks k t.1 i / 2)).foldr (fun a q =>
      pair.foldr (Step.tree t i (prior k t.1 i + 2*a)) q) q) <|
  Tree.shfl t 4593 0 0 <|
  Tree.await t.1 .kk true (tasks k t.1) (prior k t.1 (tasks k t.1) + 1) 0 Tree.quit

def turning (n : Nat) : Regs := [(4940,n%4), (4939,n/4%2), (4937,n/2%2)]
def fixed : Regs := [(95,1024),(12,0),(13,0),(37,0),(41,0),(4918,256),(4919,320)]

set_option maxRecDepth 8192 in
theorem ok : ∀ i < 2, ∀ a < 4, Step.ok 8 i (2*a) 4958 3939 4570 (turning (2*a) ++ fixed) (turning (2*a+2)) pair = true := by
  decide +kernel

theorem fair (h : Setup k d) : (tree t).Fair t 0 := by
  have hc := t.1.isLt
  refine .tiles (.bar rfl rfl (.handle (.tiles ?_)))
  refine Tree.Fair.loop (I := fun _ => 0) (fun i hi q sub => .bounds (h.seq_lt hc hi) ?_) ?_
  · exact Tree.Fair.loop (I := fun _ => 0) (fun a _ q sub => Step.fair (by decide +kernel) sub) sub
  · exact .shfl rfl rfl (.wait .quit)

theorem project (hw : wp t = 8) :
    Tree.Projects (tree t) (Protocol.trace k t.1 (wp t) (ln t) (decide (elected t))) := by
  rw [hw]
  refine .silent rfl (.silent rfl (.silent rfl (.silent rfl ?_)))
  refine Tree.Projects.loop (fun i q ops sub => .bounds ?_) (.silent rfl (.ask fun _ _ _ => .silent rfl .done))
  change Tree.Projects _ (List.map _ (List.flatMap _ _) ++ ops)
  rw [List.map_flatMap]
  refine Tree.Projects.loop (fun a q ops sub => ?_) sub
  convert Step.project (t := t) sub using 2
  cases decide (elected t) <;> rfl

def kept (t : Thread k) : Regs :=
  [(4918,256),(4919,320),(4938,B k*32),(4923,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]),
   (4926,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),(4930,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]),
   (4933,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1])] ++ held t

/-- The registers before task `i`. -/
def before (t : Thread k) (i : Nat) : Regs :=
  (103,task k t.1 i) :: (if i < tasks k t.1 then [(4936,seqNo k t.1 i)] else []) ++ turning (prior k t.1 i) ++ kept t

theorem turned {n m : Nat} (h : n%8 = m%8) : turning n = turning m := by
  simp only [turning,show n%4 = m%4 by omega,show n/4%2 = m/4%2 by omega,show n/2%2 = m/2%2 by omega]

/-- One task, from its bounds to the test for another. -/
theorem round (h : Setup k d) {i m n : Nat} (hi : i < tasks k t.1) {q : Tree}
    (cont : ∀ m, Walk (env k d t) n (if i+1 < tasks k t.1 then 3921 else 4592) m (before t (i+1)) q) :
    Walk (env k d t) (n + (1 + chunks k t.1 i) * Site.length) 3921 m (before t i)
      (Tree.bounds k (seqNo k t.1 i) ((List.range (chunks k t.1 i / 2)).foldr (fun a q =>
        pair.foldr (Step.tree t i (prior k t.1 i + 2*a)) q) q)) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos := h.chunks_pos hc hi
  have hn : (rows k (seqNo k t.1 i) + 127)/128 = chunks k t.1 i / 2 := by unfold chunks; omega
  have small : chunks k t.1 i / 2 < 2^31 := by
    have := h.rows_le (h.seq_lt hc hi); have := h.total_le; omega
  have he := prior_even k t.1 i
  have he' := chunks_even k t.1 i
  rw [show before t i = (103,task k t.1 i)::(4936,seqNo k t.1 i)::(turning (prior k t.1 i) ++ kept t) by
    unfold before; rw [ite_eq_left hi]; rfl]
  refine Go.mono (n := n + 100 + (chunks k t.1 i / 2)*Site.length + 18) ?_ (by
    rw [show Site.length = 7598 from rfl]; omega)
  refine Walk.bounds h .first (by decide) (h.seq_lt hc hi) rfl rfl rfl ?_
  rw [show Role.first.boundPc + 15 = 3936 from rfl]
  simp only [Role.boundValues,Role.boundReg,Role.width,reduceCtorEq,↓reduceIte,Nat.add_one_sub_one,hn,List.cons_append,List.nil_append]
  have lt : AluOp.apply (.setp .lt 32 true) [chunks k t.1 i / 2,1] = 0 := by
    rw [a_lts,signed_nat small,signed_nat (by decide),ind_eq]; omega
  refine Go.alu ht rfl rfl rfl rfl rfl lt ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  generalize hp : prior k t.1 i = p at *
  generalize hN : chunks k t.1 i / 2 = N at *
  let R (a : Nat) : Regs := (4957,a)::(turning (p+2*a) ++ ((4955,N)::(103,GatedDelta.task k t.1 i)::kept t))
  refine Go.mono (n := n+100+(N-0)*Site.length) (Go.sel (b' := R 0) ?_ ?_) (by rw [Nat.sub_zero])
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine Walk.loop (F := fun a => n+100+(N-a)*Site.length) (R := R) (stop := 4573) ?_ (by omega) ?_ _
  · intro a ha q cont m
    refine Go.mono (Step.run (P := 8) (lim := 4958) (stop := 4570) (fuel := n+100+(N-(a+1))*Site.length+3) (keep := turning (p+2*(a+1))) h ?_ (n := p+2*a) (i := i) (n' := 2*((p+2*a)/2%4)) (i' := i%2)
      (by omega) (by omega) rfl (vars := turning (p+2*a) ++ fixed) ?_ (fun m => ?_) m) ?_
    · rw [turned (n := p+2*a) (m := 2*((p+2*a)/2%4)) (by omega),
        turned (n := p+2*(a+1)) (m := 2*((p+2*a)/2%4)+2) (by omega)]
      exact ok (i%2) (Nat.mod_lt _ (by decide)) ((p+2*a)/2%4) (Nat.mod_lt _ (by decide))
    · repeat' first | exact True.intro | refine And.intro rfl ?_
    · have e1 : AluOp.apply (.add 32) [a,1] = a+1 := by rw [a_add]; omega
      have e2 : AluOp.apply (.setp .ne 32 false) [a+1,N] = ind (a+1 < N) := by
        rw [a_ne,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]; unfold ind; split <;> split <;> omega
      refine Go.alu ht rfl rfl rfl rfl rfl e1 ?_
      refine Go.alu ht rfl rfl rfl rfl rfl e2 ?_
      have cont := cont m
      split at cont
      · refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ cont)
        repeat' first | exact True.intro | refine And.intro rfl ?_
      · refine Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel ?_ cont)
        repeat' first | exact True.intro | refine And.intro rfl ?_
    · rw [show N-a = N-(a+1)+1 by omega,Nat.add_mul,show Site.length = 7598 from rfl]; omega
  · intro m
    refine Go.mono (n := n+19) ?_ (by omega)
    have next := h.nextTask hc hi
    have more := h.hasNext hc hi
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl next ?_
    iterate 12 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl more ?_
    have cont := cont m
    have hq : prior k t.1 (i+1) = p+2*N := by simp only [prior,hp]; omega
    unfold before at cont
    rw [hq] at cont
    split at cont
    · refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ cont)
      refine ⟨rfl,congrArg some (h.seqValue hc ‹_› (.inl rfl) (.inl rfl)),?_⟩
      repeat' first | exact True.intro | refine And.intro rfl ?_
    · refine Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel ?_ cont)
      repeat' first | exact True.intro | refine And.intro rfl ?_

theorem path (h : Setup k d) (hr : role (wp t) = .first) : Role.Path d t .first (tree t) := by
  have hw : wp t = 8 := by have := h.wp_lt t; unfold role at hr; split_ifs at hr <;> first | assumption | cases hr
  refine ⟨fun m => ?_,project hw⟩
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos : 0 < tasks k t.1 := Nat.succ_pos _
  rw [budget_left,show Role.first.pc = 3894 from rfl]
  refine Go.sel (b' := (103,task k t.1 0) :: held t) (by rw [← first_task]; exact h.held (by decide) t) (Go.mono (n := left k t.1 0 + 100 + 50) ?_ (by rw [show Site.length = 7598 from rfl]; omega))
  refine Walk.tiles h rfl rfl (Walk.bar h rfl rfl (Walk.handleRead h rfl rfl rfl ?_))
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (first_task (k := k) t.1 ▸ h.firstTask hc) ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  iterate 17 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.tiles h rfl rfl ?_
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.mono (Go.sel (b' := before t 0) ?_ (Walk.loop (F := fun i => left k t.1 i + 100) (head := 3921) (stop := 4592)
    (fun i hi q cont m => Go.mono (round h hi (cont := cont)) ?_) pos (fun m => ?_) _)) (by omega)
  · unfold before
    rw [ite_eq_left pos,show prior k t.1 0 = 0 from rfl]
    refine ⟨rfl,congrArg some (h.seqValue hc pos (.inr rfl) (.inl rfl)),?_⟩
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [left_step k t.1 hi]; omega
  · have hp := prior_even k t.1 (tasks k t.1)
    generalize prior k t.1 (tasks k t.1) = p at *
    refine Go.mono (n := 20) (Go.sel (b' := [(95,1024),(101,wp t),(7,0)]) ?_ ?_) (by omega)
    · unfold before; rw [ite_eq_right (lt_irrefl _)]; exact ⟨rfl,rfl,rfl,trivial⟩
    refine Go.alu ht rfl rfl rfl rfl rfl rfl (Walk.shfl h (v := 0) rfl rfl rfl ?_)
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.past ht rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
    refine Walk.wait h (v := 1) rfl rfl ?_ rfl rfl (Nat.mod_lt _ (by decide)) ?_ ?_
    · simp only [Channel.word,MbWord.off,Channel.depth,show (p+1)%2 = 1 by omega]; rfl
    · simp only [Channel.turn,Channel.depth]; simp [Phase.odd]
    · exact Go.jump ht rfl rfl (Walk.leave h (by omega) rfl)

end First
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.First.path
#print axioms Lachesis.GatedDelta.First.fair
