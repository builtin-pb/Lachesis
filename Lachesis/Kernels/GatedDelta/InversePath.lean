import Kernels.GatedDelta.InversePair
import Kernels.GatedDelta.InverseSetup
import Kernels.GatedDelta.ProductLoop
import Kernels.GatedDelta.Roles

/-! # Warps 0 to 3: the whole walk -/

namespace Lachesis.GatedDelta.Inverse
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {p i n s m : Nat} {q : Tree}

/-- The factor of the products: argument 21, in both halves. -/
def factor (k : KLaunch) : Nat := AluOp.apply (.pack 32) [(k.arg 21).field 0 4, (k.arg 21).field 0 4]

/-- What does not change from task to task beside the lane's fixed numbers. -/
def steady (t : Thread k) : Regs :=
  [(5,0), (6,0), (66,Arr.cu.addr k), (82,(k.arg 24).field 4 4), (83,B k), (86,(k.arg 25).field 4 4), (93,Arr.work.addr k), (101,wp t), (103,t.1), (104,k.nctas), (105,1),
   (298,k.nctas), (299,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]), (300,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (306,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]), (307,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1]),
   (415,factor k), (457,B k*32)]

/-- What a pair leaves alone, at pair `a` of `N` of task `i`. -/
def around (t : Thread k) (i a N : Nat) : Regs :=
  [(5,0), (6,0), (66,Arr.cu.addr k), (82,(k.arg 24).field 4 4), (83,B k), (86,(k.arg 25).field 4 4), (93,Arr.work.addr k), (101,wp t), (103,t.1), (104,k.nctas), (105,1),
   (298,k.nctas), (299,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]), (300,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (306,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]), (307,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1]),
   (314,seqNo k t.1 i), (415,factor k), (457,B k*32), (458,task k t.1 i), (475,N), (477,a)]

example {a N} : keys (around t i a N) = others := rfl

/-- The registers at the head of a pair. -/
def at_ (t : Thread k) (i a N : Nat) : Regs := head t.2 (prior k t.1 i + 2*a) ++ around t i a N

/-- The pairs of a task. -/
def pairs (d : KDecoded) (t : Thread k) (i N : Nat) (q : Tree) : Tree :=
  (List.range N).foldr (fun a q => Tree.acts (env k d t) t (pair t.2 i (prior k t.1 i + 2*a)) (fileOf (at_ t i a N)) fun _ => q) q

/-- What the lines after the last bar still read. -/
def leaving (t : Thread k) : Regs := [(5,0), (6,0), (93,Arr.work.addr k), (101,wp t), (103,t.1), (104,k.nctas), (105,1)]

/-- The registers before task `i`. -/
def before (t : Thread k) (i : Nat) : Regs :=
  (458,task k t.1 i) :: (if i < tasks k t.1 then [(314,seqNo k t.1 i)] else []) ++
    fives (prior k t.1 i) (prior k t.1 i) ++ [(387,prior k t.1 i%3), (386,1-prior k t.1 i/3%2)] ++ twos (prior k t.1 i) ++ fixed t.2 ++ steady t

/-- From the first line to the bounds of the first task. -/
def setup (d : KDecoded) (t : Thread k) (q : Tree) : Tree :=
  let e := env k d t
  let p := t.2.val
  Tree.tiles k <| Tree.regs t 365 <| Tree.bar t 366 .alloc <| Tree.handleRead t.1 <|
  Tree.acts e t setup1 (fileOf (((296,0) :: names p) ++ (295,B k*32) :: aside t)) fun _ => Tree.parameter k 21 0 4 1 <|
  Tree.acts e t setup2 (fileOf ((names p ++ partly p ++ early p) ++ (389,(k.arg 21).field 0 4) :: aside t)) fun _ =>
  Tree.acts e t setup3 (fileOf ((names p ++ partly p ++ nearly p ++ later p) ++ (415,factor k) :: aside t)) fun _ => Tree.tiles k q

/-- From the last task to the exit. -/
def finish (d : KDecoded) (t : Thread k) : Tree :=
  let last := prior k t.1 (tasks k t.1)
  Tree.acts (env k d t) t (drain (tasks k t.1) last) (fileOf (ended last ++ leaving t)) fun _ => Tree.quit

def tree (d : KDecoded) (t : Thread k) : Tree :=
  setup d t <| (List.range (tasks k t.1)).foldr (fun i q => Tree.bounds k (seqNo k t.1 i) (pairs d t i (chunks k t.1 i / 2) q)) (finish d t)

set_option maxHeartbeats 1000000 in
theorem setup_walk (h : Setup k d) (hw : wp t < 4) (m : Nat) {q : Tree}
    (cont : ∀ m, Walk (env k d t) s 539 m (before t 0) q) :
    Walk (env k d t) (s + 300) 364 m (Role.inverse.regs t) (setup d t q) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos : 0 < tasks k t.1 := Nat.succ_pos _
  have hp : t.2.val < 128 := by unfold wp at hw; omega
  have small : k.nctas < 2^32 := by have := h.nctas; omega
  unfold setup
  refine Walk.tiles h rfl rfl (Walk.regs h rfl rfl (Walk.bar h rfl rfl (Walk.handleRead h rfl rfl rfl ?_)))
  have e1 : AluOp.apply (.mulLo 32) [k.nctas,1] = k.nctas := by rw [a_mul,Nat.mul_one,Nat.mod_eq_of_lt small]
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl e1 ?_
  iterate 16 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((296,0) :: names t.2) ++ (295,B k*32) :: aside t) ?_ ?_
  · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
    have q := h.seqValue (i := 0) (m := AluOp.apply (.mulHi 32 false) [(k.arg 25).field 4 4,t.1]) hc pos (.inr (by rw [← first_task])) (.inl rfl)
    rw [← first_task] at q
    exact congrArg some q
  have ok {f : Nat → Bool} (a : ((List.range 128).all f) = true) : f t.2 = true := List.all_eq_true.1 a _ (List.mem_range.2 hp)
  have o1 := ok okSetup1
  have o2 := ok okSetup2
  have o3 := ok okSetup3
  unfold checkSetup1 at o1
  unfold checkSetup2 at o2
  unfold checkSetup3 at o3
  refine Go.mono (Walk.block (n := s + 280 - 25 - cost setup1) (free := (295,B k*32) :: aside t) h o1 ?_) (by rw [show cost setup1 = 70 from rfl]; omega)
  have first : AluOp.apply (.setp .le 32 true) [B k*32,t.1] = 0 := h.firstTask hc
  rw [show s + 280 - 25 - cost setup1 = s + 185 by rw [show cost setup1 = 70 from rfl]; omega]
  refine Go.alu ht rfl rfl rfl rfl rfl first ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 22) (o := 0) (ds := [389]) (w := 4) (a := 5767168) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := (names t.2 ++ partly t.2 ++ early t.2) ++ (389,(k.arg 21).field 0 4) :: aside t) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine Go.mono (Walk.block (n := s + 150) (free := (389,(k.arg 21).field 0 4) :: aside t) h o2 ?_) (by rw [show cost setup2 = 25 from rfl]; omega)
  refine Go.alu ht rfl rfl rfl rfl rfl (rfl : _ = factor k) ?_
  refine Go.sel (b' := (names t.2 ++ partly t.2 ++ nearly t.2 ++ later t.2) ++ (415,factor k) :: aside t) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine Go.mono (Walk.block (n := s + 106) (free := (415,factor k) :: aside t) h o3 ?_) (by rw [show cost setup3 = 43 from rfl])
  refine Walk.tiles h rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  iterate 5 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.mono (Go.sel (b' := before t 0) ?_ (cont _)) (by omega)
  unfold before
  rw [ite_eq_left pos,show prior k t.1 0 = 0 from rfl]
  refine ⟨congrArg some (first_task t.1),?_⟩
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem leave (h : Setup k d) (hw : wp t < 4) {m : Nat} :
    Walk (env k d t) 24 2131 m ((95,1024) :: leaving t) Tree.quit := by
  have ht := h.ofText t
  have mask : AluOp.apply (.and 32) [wp t,4294967292] = wp t / 4 * 4 :=
    mask_down (p := 2) (by omega) (by decide)
  iterate 7 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl mask ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken ht rfl rfl rfl (by rw [a_ne,ind_ne]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken ht rfl rfl rfl (by rw [a_ne,ind_ne]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.past ht rfl rfl rfl (by rw [a_eq,ind_eq]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.past ht rfl rfl rfl (by rw [a_eq,ind_eq]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken ht rfl rfl rfl (by rw [a_ne,ind_ne]; omega) ?_
  exact Walk.quit h rfl rfl

set_option maxHeartbeats 1000000 in
theorem finish_walk (h : Setup k d) (hw : wp t < 4) (m : Nat) :
    Walk (env k d t) 49 2106 m (before t (tasks k t.1)) (finish d t) := by
  have hp : t.2.val < 128 := by unfold wp at hw; omega
  unfold finish
  dsimp only
  have he := prior_even k t.1 (tasks k t.1)
  unfold before
  rw [ite_eq_right (lt_irrefl _)]
  generalize prior k t.1 (tasks k t.1) = n at *
  have o4 := checkDrain_mod (p := t.2) (i := tasks k t.1) (n := n) (n' := 2*(n/2%6)) (by omega)
  rw [List.all_eq_true.1 (List.all_eq_true.1 okDrain _ (List.mem_range.2 hp)) _ (List.mem_range.2 (Nat.mod_lt _ (by decide)))] at o4
  unfold checkDrain at o4
  refine Go.mono (n := 24 + cost (drain (tasks k t.1) n)) (Go.sel (b' := ended n ++ leaving t) ?_ ?_) (by rw [show cost (drain (tasks k t.1) n) = 25 from rfl])
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  have nodup : (keys (ended n ++ leaving t)).Nodup := by
    rw [show keys (ended n ++ leaving t) = [95,234,384,387,386,388,5,6,93,101,103,104,105] from rfl]; decide
  have h0 : Holds (fileOf (ended n ++ leaving t)) (ended n ++ leaving t) := fun x hx => by
    rw [fileOf, lookup_nodup nodup hx]; rfl
  refine Walk.toFile ?_
  generalize fileOf (ended n ++ leaving t) = F0 at *
  have h0 := Holds.append.1 h0
  refine Walk.masked ?_ (Walk.piece h o4 h0.1 fun F1 g1 k1 => ?_)
  · rw [show keys (ended n) = [95,234,384,387,386,388] from rfl, show keys (ended n ++ leaving t) = [95,234,384,387,386,388,5,6,93,101,103,104,105] from rfl]
    decide +kernel
  have g2 := h0.2.keep k1 fun r hr => hr
  have all : Holds F1 ((95,1024) :: leaving t) := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact g1 _ (.head _)
    · exact g2 _ hx
  refine Walk.ofFile (fun r hr => ?_) (fun r v hv => all _ (lookup_mem hv)) (leave h hw)
  exact bits1_bit.2 (by simpa [keys, leaving, bits1_bit, or_comm, or_assoc, or_left_comm] using hr)
set_option maxHeartbeats 1000000 in
/-- One task, from its bounds to the test for another. -/
theorem round (h : Setup k d) (hw : wp t < 4) {i m n : Nat} (hi : i < tasks k t.1) {q : Tree}
    (cont : ∀ m, Walk (env k d t) n (if i+1 < tasks k t.1 then 539 else 2106) m (before t (i+1)) q) :
    Walk (env k d t) (n + (1 + chunks k t.1 i) * Site.length) 539 m (before t i)
      (Tree.bounds k (seqNo k t.1 i) (pairs d t i (chunks k t.1 i / 2) q)) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos := h.chunks_pos hc hi
  have hn : (rows k (seqNo k t.1 i) + 127)/128 = chunks k t.1 i / 2 := by unfold chunks; omega
  have small : chunks k t.1 i / 2 < 2^31 := by
    have := h.rows_le (h.seq_lt hc hi); have := h.total_le; omega
  have he := prior_even k t.1 i
  have he' := chunks_even k t.1 i
  rw [show before t i = (458,task k t.1 i)::(314,seqNo k t.1 i)::(fives (prior k t.1 i) (prior k t.1 i) ++ [(387,prior k t.1 i%3), (386,1-prior k t.1 i/3%2)] ++ twos (prior k t.1 i) ++ fixed t.2 ++ steady t) by
    unfold before; rw [ite_eq_left hi]; rfl]
  refine Go.mono (n := n + 100 + (chunks k t.1 i / 2)*Site.length + 19) ?_ (by
    rw [show Site.length = 7598 from rfl]; omega)
  refine Walk.bounds h .inverse (by decide) (h.seq_lt hc hi) rfl rfl rfl ?_
  rw [show Role.inverse.boundPc + 15 = 554 from rfl]
  simp only [Role.boundValues,Role.boundReg,Role.width,reduceCtorEq,↓reduceIte,Nat.add_one_sub_one,hn,List.cons_append,List.nil_append]
  have lt : AluOp.apply (.setp .lt 32 true) [chunks k t.1 i / 2,1] = 0 := by
    rw [a_lts,signed_nat small,signed_nat (by decide),ind_eq]; omega
  refine Go.alu ht rfl rfl rfl rfl rfl lt ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  unfold pairs
  generalize hN : chunks k t.1 i / 2 = N at *
  refine Go.mono (n := n+100+(N-0)*Site.length) (Go.sel (b' := at_ t i 0 N) ?_ ?_) (by rw [Nat.sub_zero])
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine Walk.loop (F := fun a => n+100+(N-a)*Site.length) (R := fun a => at_ t i a N) (stop := 2091) ?_ (by omega) ?_ _
  · intro a ha q cont m
    refine Go.mono (Walk.pair (i := i) (s := n+100+(N-(a+1))*Site.length+4) h hw (n := prior k t.1 i + 2*a) (by omega) (free := around t i a N) rfl (fun m => ?_)) ?_
    · have e1 : AluOp.apply (.add 32) [a,1] = a+1 := by rw [a_add]; omega
      have e2 : AluOp.apply (.setp .ne 32 false) [a+1,N] = ind (a+1 < N) := by
        rw [a_ne,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]; unfold ind; split <;> split <;> omega
      refine Go.alu ht rfl rfl rfl rfl rfl e1 ?_
      refine Go.alu ht rfl rfl rfl rfl rfl e2 ?_
      refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
      have cont := cont m
      split at cont
      · refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ cont)
        repeat' first | exact True.intro | refine And.intro rfl ?_
      · refine Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel ?_ cont)
        repeat' first | exact True.intro | refine And.intro rfl ?_
    · rw [show N-a = N-(a+1)+1 by omega,Nat.add_mul,show Site.length = 7598 from rfl]; omega
  · intro m
    refine Go.mono (n := n+15) ?_ (by omega)
    have next : AluOp.apply (.add 32) [task k t.1 i,k.nctas] = task k t.1 (i+1) := by
      have := h.task_next_lt hc hi
      rw [task_next] at this ⊢
      rw [a_add,Nat.mod_eq_of_lt (by omega)]
    have more := h.hasNext hc hi
    refine Go.alu ht rfl rfl rfl rfl rfl next ?_
    iterate 12 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl more ?_
    have cont := cont m
    have hq : prior k t.1 (i+1) = prior k t.1 i+2*N := by simp only [prior]; omega
    unfold before at cont
    rw [hq] at cont
    split at cont
    · refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ cont)
      refine ⟨rfl,congrArg some (h.seqValue hc ‹_› (.inl rfl) (.inl rfl)),?_⟩
      repeat' first | exact True.intro | refine And.intro rfl ?_
    · refine Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel ?_ cont)
      repeat' first | exact True.intro | refine And.intro rfl ?_

theorem path (h : Setup k d) (hw : wp t < 4) (m : Nat) :
    Walk (env k d t) (budget k t.1) Role.inverse.pc m (Role.inverse.regs t) (tree d t) := by
  have pos : 0 < tasks k t.1 := Nat.succ_pos _
  have loop : ∀ m, Walk (env k d t) (left k t.1 0 + 100) 539 m (before t 0)
      ((List.range (tasks k t.1)).foldr (fun i q => Tree.bounds k (seqNo k t.1 i) (pairs d t i (chunks k t.1 i / 2) q)) (finish d t)) :=
    Walk.loop (F := fun i => left k t.1 i + 100) (R := before t) (head := 539) (stop := 2106)
      (fun i hi q cont m => Go.mono (round h hw hi (cont := cont)) (by rw [left_step k t.1 hi]; exact Nat.le_of_eq (by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])))
      pos (fun m => Go.mono (finish_walk h hw m) (Nat.le_trans (by decide) (Nat.le_add_left 100 _)))
  have all := setup_walk h hw m loop
  refine Go.mono all ?_
  rw [budget_left]
  have : 400 ≤ Site.length := by decide
  omega
end Lachesis.GatedDelta.Inverse
#print axioms Lachesis.GatedDelta.Inverse.path
