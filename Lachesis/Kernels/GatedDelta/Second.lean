import Kernels.GatedDelta.ProductGroups
import Kernels.GatedDelta.ProductFair
import Kernels.GatedDelta.ProductTask

/-! # Warp 10 issues the products with the state

For each chunk `outputs` makes the residual's products, the solved
correction and the output, and `update` the next state. The rings of
`outputs` repeat every 24 chunks. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}
namespace Second

/-- KS and QS from the rounded state, the correction, and the output from both. -/
def outputs : List Step :=
  [⟨none,.await .key false 0⟩, ⟨none,.await .query false 0⟩, ⟨none,.await .ks true 0⟩,
   ⟨none,.await .rounded false 0⟩, ⟨none,.fence .tcAfter⟩] ++ Contraction.ks.steps 0 ++
  [⟨some 4856,.commit .ks false 0⟩, ⟨none,.await .qs true 0⟩] ++ Contraction.qs.steps 0 ++
  [⟨some 4995,.commit .qs false 0⟩, ⟨some 4999,.commit .query true 0 0 1⟩,
   ⟨none,.await .ks true 0 1⟩, ⟨none,.await .residual false 0⟩, ⟨none,.await .inverse false 0⟩,
   ⟨none,.fence .tcAfter⟩] ++ Contraction.solve.steps 0 ++
  [⟨some 5087,.commit .ks false 0 1⟩, ⟨some 5091,.commit .inverse true 0⟩,
   ⟨none,.await .qs true 0 1⟩, ⟨none,.await .weights false 0⟩, ⟨none,.await .correction false 0⟩,
   ⟨none,.fence .tcAfter⟩] ++ Contraction.output.steps 0 ++
  [⟨some 5179,.commit .weights true 0⟩, ⟨some 5183,.commit .qs false 0 1⟩]

/-- The state's update from the decayed correction. -/
def update : List Step :=
  [⟨none,.await .state true 0 1⟩, ⟨none,.await .decayed false 0⟩] ++ Contraction.state.steps 0 ++
  [⟨some 5260,.commit .state false 0 1⟩, ⟨some 5264,.commit .key true 0 0 1⟩]

def tree (t : Thread k) : Tree :=
  let last := prior k t.1 (tasks k t.1)
  Tree.tiles k <| Tree.bar t 4607 .alloc <| Tree.handleRead t.1 <| Tree.tiles k <|
  (List.range (tasks k t.1)).foldr (fun i q => Tree.bounds k (seqNo k t.1 i) <|
    (List.range (chunks k t.1 i)).foldr (fun j q =>
      (outputs ++ update).foldr (Step.tree t i (prior k t.1 i + j)) q) q) <|
  Tree.shfl t 5295 0 0 <|
  Tree.await t.1 .ks true (tasks k t.1) last 0 <| Tree.await t.1 .qs true (tasks k t.1) last 0 <|
  Tree.await t.1 .state true (tasks k t.1) last 0 Tree.quit

def fixed : Regs :=
  [(95,1024),(5681,0),(16,0),(20,0),(23,0),(27,0),(30,0),(34,0),(46,0),(47,0),(52,0),(53,0),(58,0),(59,0)]
def stages (n : Nat) : Regs := [(5734,n%4),(5733,n%2),(5732,n%3),(5731,n%2)]
def parities (n : Nat) : Regs :=
  [(5711,n/4%2),(5709,n/2%2),(5707,n/3%2),(5706,n/2%2),(5705,n%2),(5704,n%2),(5703,n%2)]
def moved (n : Nat) : Regs :=
  [(5712,(n+1)%4),(5710,(n+1)%2),(5708,(n+1)%3),(5700,(n+1)%2),(5752,n%4*1024),(5736,adr (8*(n%4)))] ++ parities (n+1)

set_option maxRecDepth 8192 in
theorem ok : ∀ n < 24, Step.ok 24 0 n 5735 4665 5187 (stages n ++ parities n ++ fixed) (moved n) outputs = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem ok' : ∀ i < 2, ∀ n < 8, Step.ok 8 i n 6287 5190 5268
    ([(5752,n%4*1024),(5736,adr (8*(n%4))),(6286,(i+n)%2),(5702,n%2)] ++ fixed)
    [(5683,(i+n+1)%2),(5702,(n+1)%2)] update = true := by
  decide +kernel

theorem fair (h : Setup k d) : (tree t).Fair t 0 := by
  have hc := t.1.isLt
  refine .tiles (.bar rfl rfl (.handle (.tiles ?_)))
  refine Tree.Fair.loop (I := fun _ => 0) (fun i hi q sub => .bounds (h.seq_lt hc hi) ?_) ?_
  · exact Tree.Fair.loop (I := fun _ => 0) (fun a _ q sub => Step.fair (by decide +kernel) sub) sub
  · exact .shfl rfl rfl (.wait (.wait (.wait .quit)))

theorem project (hw : wp t = 10) :
    Tree.Projects (tree t) (Protocol.trace k t.1 (wp t) (ln t) (decide (elected t))) := by
  rw [hw]
  refine .silent rfl (.silent rfl (.silent rfl (.silent rfl ?_)))
  refine Tree.Projects.loop (fun i q ops sub => .bounds ?_)
    (.silent rfl (.ask fun _ _ _ => .ask fun _ _ _ => .ask fun _ _ _ => .silent rfl .done))
  change Tree.Projects _ (List.map _ (List.flatMap _ _) ++ ops)
  rw [List.map_flatMap]
  refine Tree.Projects.loop (fun a q ops sub => ?_) sub
  convert Step.project (t := t) sub using 2
  cases decide (elected t) <;> rfl

def kept (t : Thread k) : Regs :=
  [(5681,0),(5701,B k*32),(5686,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]),
   (5689,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),(5693,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]),
   (5696,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1])] ++ held t

/-- The rings' registers before chunk `n`. -/
def turning (n : Nat) : Regs :=
  [(5712,n%4),(5710,n%2),(5708,n%3),(5700,n%2),(5702,n%2)] ++ parities n

/-- The registers before task `i`. -/
def before (t : Thread k) (i : Nat) : Regs :=
  let n := prior k t.1 i
  (103,task k t.1 i) :: (if i < tasks k t.1 then [(5699,seqNo k t.1 i)] else []) ++
    (5683,(i+n+1)%2) :: turning n ++ kept t

theorem parities_mod {n m : Nat} (h : n%24 = m%24) : parities n = parities m := by
  simp only [parities,show n%2 = m%2 by omega,show n/4%2 = m/4%2 by omega,show n/2%2 = m/2%2 by omega,
    show n/3%2 = m/3%2 by omega]

/-- No turn in `outputs` counts tasks. -/
theorem outputs_task {i n : Nat} {q : Tree} :
    outputs.foldr (Step.tree t i n) q = outputs.foldr (Step.tree t 0 n) q := rfl

set_option maxHeartbeats 800000 in
/-- One task, from its bounds to the test for another. -/
theorem round (h : Setup k d) {i m n : Nat} (hi : i < tasks k t.1) {q : Tree}
    (cont : ∀ m, Walk (env k d t) n (if i+1 < tasks k t.1 then 4642 else 5294) m (before t (i+1)) q) :
    Walk (env k d t) (n + (1 + chunks k t.1 i) * Site.length) 4642 m (before t i)
      (Tree.bounds k (seqNo k t.1 i) ((List.range (chunks k t.1 i)).foldr (fun j q =>
        (outputs ++ update).foldr (Step.tree t i (prior k t.1 i + j)) q) q)) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos := h.chunks_pos hc hi
  have hn : (rows k (seqNo k t.1 i) + 127)/128 = chunks k t.1 i / 2 := by unfold chunks; omega
  have small : chunks k t.1 i < 2^31 := by
    have := h.rows_le (h.seq_lt hc hi); have := h.total_le; omega
  have he := chunks_even k t.1 i
  unfold before
  rw [ite_eq_left hi]
  refine Go.mono (n := n + 100 + chunks k t.1 i*Site.length + 24) ?_ (by
    rw [show Site.length = 7598 from rfl]; omega)
  refine Walk.bounds h .second (by decide) (h.seq_lt hc hi) rfl rfl rfl ?_
  rw [show Role.second.boundPc + 15 = 4657 from rfl]
  simp only [Role.boundValues,Role.boundReg,Role.width,reduceCtorEq,↓reduceIte,Nat.add_one_sub_one,hn,List.cons_append,List.nil_append]
  have lt : AluOp.apply (.setp .lt 32 true) [chunks k t.1 i / 2,1] = 0 := by
    rw [a_lts,signed_nat (by omega),signed_nat (by decide),ind_eq]; omega
  have twice : AluOp.apply (.shl 32) [chunks k t.1 i / 2,1] = chunks k t.1 i := by
    rw [a_shl (P := 2) rfl]; omega
  refine Go.alu ht rfl rfl rfl rfl rfl lt ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl twice ?_
  iterate 5 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  generalize hp : prior k t.1 i = p at *
  generalize hN : chunks k t.1 i = N at *
  let R (j : Nat) : Regs := (5730,j)::(5683,if j = 0 then (i+p+1)%2 else (i+(p+j))%2)::(stages (p+j) ++ (turning (p+j) ++ ((5729,N)::(103,GatedDelta.task k t.1 i)::kept t)))
  refine Go.mono (n := n+100+(N-0)*Site.length) (Go.sel (b' := R 0) ?_ ?_) (by rw [Nat.sub_zero]; omega)
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine Walk.loop (F := fun a => n+100+(N-a)*Site.length) (R := R) (stop := 5275) ?_ pos ?_ _
  · intro j hj q cont m
    rw [List.foldr_append,outputs_task]
    generalize hz : p+j = z at *
    rw [show R j = (5730,j)::(5683,if j = 0 then (i+p+1)%2 else (i+z)%2)::(stages z ++ (turning z ++ ((5729,N)::(103,GatedDelta.task k t.1 i)::kept t))) by
      subst hz; rfl]
    refine Go.mono (Step.run (P := 24) (lim := 5735) (stop := 5187) (fuel := n+100+(N-(j+1))*Site.length+90) (keep := moved z) (vars := stages z ++ parities z ++ fixed)
      h ?_ (n := z) (i := 0) (n' := z%24) (i' := 0) (by omega) rfl rfl ?_ (fun m => ?_) m) ?_
    · rw [show moved z = moved (z%24) by
        simp only [moved,parities_mod (show (z+1)%24 = (z%24+1)%24 by omega),show z%24%4 = z%4 by omega,show (z%24+1)%4 = (z+1)%4 by omega,
          show (z%24+1)%3 = (z+1)%3 by omega,show (z%24+1)%2 = (z+1)%2 by omega],
        show stages z = stages (z%24) by
        simp only [stages,show z%24%4 = z%4 by omega,show z%24%3 = z%3 by omega,show z%24%2 = z%2 by omega],
        parities_mod (m := z%24) (by omega)]
      exact ok _ (Nat.mod_lt _ (by decide))
    · repeat' first | exact True.intro | refine And.intro rfl ?_
    · refine Go.alu ht rfl rfl rfl rfl rfl (w := ind (j = 0)) (by rw [a_eq,Nat.mod_eq_of_lt (by omega)]; rfl) ?_
      refine Go.alu ht rfl rfl rfl rfl rfl (a_sel_ind _ _) ?_
      refine Go.alu ht rfl rfl rfl rfl rfl (w := (i+z)%2) ?_ ?_
      · by_cases h0 : j = 0
        · obtain rfl : p = z := by omega
          rcases Nat.mod_two_eq_zero_or_one (i+p) with e | e
          · rw [ite_eq_left h0,ite_eq_left h0,e,show (i+p+1)%2 = 1 by omega]; rfl
          · rw [ite_eq_left h0,ite_eq_left h0,e,show (i+p+1)%2 = 0 by omega]; rfl
        · rw [ite_eq_right h0,ite_eq_right h0,a_xor_zero (by omega)]
      refine Go.mono (Step.run (P := 8) (lim := 6287) (stop := 5268) (fuel := n+100+(N-(j+1))*Site.length+7)
        (keep := [(5683,(i+z+1)%2),(5702,(z+1)%2)])
        (vars := [(5752,z%4*1024),(5736,adr (8*(z%4))),(6286,(i+z)%2),(5702,z%2)] ++ fixed)
        h ?_ (n := z) (i := i) (n' := z%8) (i' := i%2) (by omega) (by omega) rfl ?_ (fun m => ?_) _) (by omega)
      · have := ok' (i%2) (Nat.mod_lt _ (by decide)) (z%8) (Nat.mod_lt _ (by decide))
        rwa [show z%8%4 = z%4 by omega,show z%8%2 = z%2 by omega,show (i%2+z%8)%2 = (i+z)%2 by omega,
          show (i%2+z%8+1)%2 = (i+z+1)%2 by omega,show (z%8+1)%2 = (z+1)%2 by omega] at this
      · repeat' first | exact True.intro | refine And.intro rfl ?_
      have e1 : AluOp.apply (.add 32) [j,1] = j+1 := by rw [a_add]; omega
      have e2 : AluOp.apply (.setp .ne 32 false) [j+1,N] = ind (j+1 < N) := by
        rw [a_ne,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]; unfold ind; split <;> split <;> omega
      refine Go.alu ht rfl rfl rfl rfl rfl e1 ?_
      refine Go.alu ht rfl rfl rfl rfl rfl e2 ?_
      iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
      have cont := cont m
      have hR : R (j+1) = (5730,j+1)::(5683,(i+z+1)%2)::(stages (z+1) ++ (turning (z+1) ++ ((5729,N)::(103,GatedDelta.task k t.1 i)::kept t))) := by
        subst hz; rfl
      rw [hR] at cont
      split at cont
      · refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ cont)
        repeat' first | exact True.intro | refine And.intro rfl ?_
      · refine Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel ?_ cont)
        repeat' first | exact True.intro | refine And.intro rfl ?_
    · rw [show N-j = N-(j+1)+1 by omega,Nat.add_mul,show Site.length = 7598 from rfl]; omega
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
    have hq : prior k t.1 (i+1) = p+N := by simp only [prior,hp,hN]
    unfold before at cont
    rw [hq] at cont
    have turn : (5683,if N = 0 then (i+p+1)%2 else (i+(p+N))%2) = (5683,(i+1+(p+N)+1)%2) := by
      rw [ite_eq_right (by omega)]; congr 1; omega
    split at cont
    · refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ cont)
      refine ⟨rfl,congrArg some (h.seqValue hc ‹_› (.inl rfl) (.inl rfl)),congrArg (some ∘ Prod.snd) turn,?_⟩
      repeat' first | exact True.intro | refine And.intro rfl ?_
    · refine Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel ?_ cont)
      refine ⟨rfl,congrArg (some ∘ Prod.snd) turn,?_⟩
      repeat' first | exact True.intro | refine And.intro rfl ?_

theorem path (h : Setup k d) (hr : role (wp t) = .second) : Role.Path d t .second (tree t) := by
  have hw : wp t = 10 := by have := h.wp_lt t; unfold role at hr; split_ifs at hr <;> first | assumption | cases hr
  refine ⟨fun m => ?_,project hw⟩
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos : 0 < tasks k t.1 := Nat.succ_pos _
  rw [budget_left,show Role.second.pc = 4606 from rfl]
  refine Go.sel (b' := (103,task k t.1 0) :: held t) (by rw [← first_task]; exact h.held (by decide) t)
    (Go.mono (n := left k t.1 0 + 100 + 50) ?_ (by rw [show Site.length = 7598 from rfl]; omega))
  refine Walk.tiles h rfl rfl (Walk.bar h rfl rfl (Walk.handleRead h rfl rfl rfl ?_))
  refine Go.alu ht rfl rfl rfl rfl rfl (first_task (k := k) t.1 ▸ h.firstTask hc) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  iterate 16 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Walk.tiles h rfl rfl ?_
  iterate 11 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.mono (Go.sel (b' := before t 0) ?_ (Walk.loop (F := fun i => left k t.1 i + 100) (head := 4642) (stop := 5294)
    (fun i hi q cont m => Go.mono (round h hi (cont := cont)) ?_) pos (fun m => ?_) _)) (by omega)
  · unfold before
    rw [ite_eq_left pos,show prior k t.1 0 = 0 from rfl]
    refine ⟨rfl,congrArg some (h.seqValue hc pos (.inr rfl) (.inl rfl)),?_⟩
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [left_step k t.1 hi]; omega
  · generalize hp : prior k t.1 (tasks k t.1) = p
    refine Go.mono (n := 20) (Go.sel (b' := [(95,1024),(101,wp t),(7,0),(5683,(tasks k t.1+p+1)%2)]) ?_ ?_) (by omega)
    · unfold before; rw [ite_eq_right (lt_irrefl _),hp]; exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    refine Go.alu ht rfl rfl rfl rfl rfl rfl (Walk.shfl h (v := 0) rfl rfl rfl ?_)
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.past ht rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
    refine Walk.wait h (v := 1) rfl rfl ?_ rfl rfl (Nat.mod_lt _ (by decide)) ?_ (Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
    · simp only [Channel.word,MbWord.off,Channel.depth,Nat.mod_one]; rfl
    · simp only [Channel.turn,Channel.depth]; simp [Phase.odd]
    refine Walk.wait h (v := 1) rfl rfl ?_ rfl rfl (Nat.mod_lt _ (by decide)) ?_ (Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
    · simp only [Channel.word,MbWord.off,Channel.depth,Nat.mod_one]; rfl
    · simp only [Channel.turn,Channel.depth]; simp [Phase.odd]
    refine Walk.wait h (v := (tasks k t.1+p+1)%2) rfl rfl ?_ rfl rfl (Nat.mod_lt _ (by decide)) ?_ (Go.jump ht rfl rfl (Walk.leave h (by omega) rfl))
    · simp only [Channel.word,MbWord.off,Channel.depth,Nat.mod_one]; rfl
    · simp only [Channel.turn,Phase.odd,↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (tasks k t.1+p) with e | e
      · rw [show (tasks k t.1+p+1)%2 = 1 by omega,show (p+tasks k t.1+0+0)%2 = 0 by omega]; rfl
      · rw [show (tasks k t.1+p+1)%2 = 0 by omega,show (p+tasks k t.1+0+0)%2 = 1 by omega]; rfl

end Second
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Second.path
#print axioms Lachesis.GatedDelta.Second.fair
