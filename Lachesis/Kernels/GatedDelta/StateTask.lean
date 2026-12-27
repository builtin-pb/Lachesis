import Kernels.GatedDelta.StateSetup
import Kernels.GatedDelta.TruthStateAt
import Kernels.GatedDelta.ProductSteps

/-! # A task in the state's warps: the row comes, the chunks pass, the row goes -/

namespace Lachesis.GatedDelta

theorem Holds.moved {F F' : Nat → Nat} {l : Flow.Regs} {R ks : List Nat} (h : Holds F l) (hs : ∀ r ∈ R, F' r = F r)
    (e : keys l = ks) (sub : (ks.all fun r => R.contains r) = true) : Holds F' l := fun x hx =>
  (hs _ (by
    have : x.1 ∈ keys l := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [e] at this
    simpa using List.all_eq_true.1 sub _ this)).trans (h x hx)

namespace State
open Front Flow
open Inverse (keys_append lookup_nodup)
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m i s a N : Nat} {q : Tree}

/-- The registers that the chunks leave alone, but the two of their count; in the order of `others`. -/
def around (t : Thread k) (i : Nat) : Regs :=
  [(66,Arr.cu.addr k), (67,stride k), (68,32768), (69,16384), (71,slots k), (72,Arr.pool.addr k), (73,stride k), (74,32768), (75,16384),
   (77,Arr.pool.addr k), (78,Arr.rd.addr k), (79,Arr.wr.addr k), (82,(k.arg 24).field 4 4), (83,B k), (86,(k.arg 25).field 4 4), (87,(k.arg 25).field 0 4), (101,wp t),
   (103,task k t.1 i), (2309,B k*32), (2310,0), (2311,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]), (2312,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (2313,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]), (2314,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1]),
   (2325,seat t), (2332,128*seat t), (2354,factor k), (2356,128*seat t), (2373,seqNo k t.1 i), (2375,task k t.1 i%32), (2378,k.nctas),
   (2383,1-(prior k t.1 i+i)%2), (2407,task k t.1 i%32%2), (2408,task k t.1 i%32/2)]
def counted (t : Thread k) (i a N : Nat) : Regs := around t i ++ [(2631,N), (2632,a)]
/-- The stages at chunk `n` of task `i`. -/
def stages (i n : Nat) : Regs := gates n ++ turns i n ++ vals n ++ outs n

def fresh (k : KLaunch) (s : Nat) : Bool := readSlot k s == 2^32-1

/-- The address of a row, in numbers. -/
def low (k : KLaunch) (slot hd p : Nat) : Nat := AluOp.apply (.add 64) [AluOp.apply (.madLo 64) [stride k, slot, AluOp.apply (.madLo 64) [16384, hd % 2, AluOp.apply (.mulLo 64) [32768, hd / 2]]], 128 * p]
def shifted (k : KLaunch) (slot hd p : Nat) : Nat := AluOp.apply (.shl 64) [low k slot hd p, 2]
/-- Before the load of the row. -/
def opened (t : Thread k) (i : Nat) : Regs :=
  let s := seqNo k t.1 i
  [(2412,if fresh k s then 1 else 0), (2417,AluOp.apply (.add 64) [Arr.pool.addr k, shifted k (AluOp.apply (.cvt 64 32 true) [readSlot k s]) (task k t.1 i%32) (seat t)]), (2401,readSlot k s), (2388,rows k s), (2389,0)] ++
    stages i (prior k t.1 i) ++ start (seat t) ++ around t i
def ready (t : Thread k) (i : Nat) : Regs :=
  [(2585,1344), (2388,rows k (seqNo k t.1 i)), (2389,0)] ++ stages i (prior k t.1 i) ++ start (seat t) ++ around t i

def closed (t : Thread k) (i n : Nat) : Regs :=
  let s := seqNo k t.1 i
  [(4684,1), (4689,low k (writeSlot k s) (task k t.1 i%32) (seat t))] ++ stages i n ++ fixed (seat t) ++ around t i

/-! ## Up to the load -/

theorem slotBytes (h : Setup k d) {x : Arr} (hx : x = .rd ∨ x = .wr) (hs : s < B k) :
    ofInt 64 ((↑(x.addr k + 4*s) : Int) + 0) = x.addr k + 4*s ∧
    (env k d t).elems (.sp .global) 4 1 (x.addr k + 4*s) = some [gl k (x.addr k + 4*s) 4] := by
  have b := h.below x
  have ha := h.host.aligned x
  have size : x.size k = 4 * B k := by rcases hx with rfl | rfl <;> rw [Arr.size, Nat.mul_comm]
  rw [size] at b
  have al : 4 ∣ x.addr k := by rcases hx with rfl | rfl <;> exact ha
  refine ⟨by rw [Int.add_zero]; exact ofInt_nat (by omega), ?_⟩
  rw [Env.elems_one,h.glBytes t (h.buffer x) (w := 4) (al := 4) (by omega) (by omega) (by decide) (by decide) (by omega)]
  rfl

theorem fresh_test (h : Setup k d) (hs : s < B k) : AluOp.apply (.setp .lt 32 true) [readSlot k s,0] = if fresh k s then 1 else 0 := by
  obtain ⟨-, lt, e⟩ := h.host.indices s hs
  unfold fresh
  rcases e with e | e
  · rw [e]; rfl
  · rw [e, show (writeSlot k s == 2^32-1) = false from beq_false_of_ne (by omega), a_lts, signed_nat lt, signed_nat (by decide), ind_eq.2 (by omega)]; rfl

theorem fresh_slot (h : Setup k d) (hs : s < B k) (f : fresh k s = false) : readSlot k s = writeSlot k s := by
  rcases (h.host.indices s hs).2.2 with e | e
  · unfold fresh at f; rw [e] at f; cases f
  · exact e

theorem row_address (h : Setup k d) {slot hd p : Nat} (hh : hd < 32) (hp : p < 128) (hs : slot < slots k) :
    AluOp.apply (.add 64) [Arr.pool.addr k, shifted k slot hd p] = stateAt k slot hd p 0 := History.state_address h hh hp hs

/-- The whole of a task, before the next. -/
def body (d : KDecoded) (t : Thread k) (i : Nat) (q : Tree) : Tree :=
  let s := seqNo k t.1 i
  let hd := task k t.1 i % 32
  let n := prior k t.1 i
  let N := chunks k t.1 i
  Tree.bounds k s <| Tree.fixed 4 [gl k (Arr.rd.addr k + 4*s) 4] (fun _ => readSlot k s) <| Tree.await t.1 .state true i n 0 <| Tree.fence .tcAfter <|
  Tree.loadRow d t (readSlot k s) hd (fresh k s) i n (fileOf (opened t i)) fun _ =>
  (List.range N).foldr (fun a q => Tree.acts (env k d t) t (chunk (seat t) i (n+a)) (fileOf (head (seat t) i (n+a) ++ counted t i a N)) fun _ => q) <|
  Tree.fixed 4 [gl k (Arr.wr.addr k + 4*s) 4] (fun _ => writeSlot k s) <| Tree.await t.1 .state false i (n+N) 0 <| Tree.fence .tcAfter <|
  Tree.saveRow d t (writeSlot k s) hd (shifted k (writeSlot k s) hd (seat t)) i (n+N) (fileOf (closed t i (n+N))) fun _ => q

theorem holds_file {b : Regs} {ks : List Nat} (e : keys b = ks) (nodup : ks.Nodup) : Holds (fileOf b) b := fun x hx => by
  rw [fileOf, lookup_nodup (e ▸ nodup) hx]; rfl

def aroundKeys : List Nat := others.filter fun r => r != 2631 && r != 2632
set_option maxRecDepth 100000

def openedKeys : List Nat := [2412,2417,2401,2388,2389] ++ keys (stages 0 0) ++ keys (start 0) ++ aroundKeys
def closedKeys : List Nat := [4684,4689] ++ keys (stages 0 0) ++ keys (fixed 0) ++ aroundKeys
example : keys (counted t i a N) = others := rfl
theorem opened_keys : keys (opened t i) = openedKeys := rfl
theorem closed_keys : keys (closed t i n) = closedKeys := rfl
theorem opened_nodup : openedKeys.Nodup := by decide +kernel
theorem closed_nodup : closedKeys.Nodup := by decide +kernel

theorem parity (z : Nat) : Phase.odd .parity (1-z%2) = (z % 2 == 0) := by
  rcases Nat.mod_two_eq_zero_or_one z with e | e <;> rw [e] <;> rfl
theorem parity' (z : Nat) : Phase.odd .parity (z%2) = ((z+1) % 2 == 0) := by
  rcases Nat.mod_two_eq_zero_or_one z with e | e <;> rw [Nat.add_mod, e] <;> rfl

theorem word_at (n : Nat) : some 1352 = some (adr (Channel.state.word true n).off) := by
  simp only [Channel.word,MbWord.off,Channel.depth,Nat.mod_one]; rfl
theorem word_at' (n : Nat) : some 1344 = some (adr (Channel.state.word false n).off) := by
  simp only [Channel.word,MbWord.off,Channel.depth,Nat.mod_one]; rfl

set_option maxHeartbeats 2000000 in
/-- From a task's bounds to the row's load. -/
theorem open_walk (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1)
    (cont : ∀ m, Walk (env k d t) n 2261 m (bank (loadMask 0) (fileOf (opened t i))) q) :
    Walk (env k d t) (n+40) 2225 m (before t i)
      (Tree.bounds k (seqNo k t.1 i) <| Tree.fixed 4 [gl k (Arr.rd.addr k + 4*seqNo k t.1 i) 4] (fun _ => readSlot k (seqNo k t.1 i)) <|
        Tree.await t.1 .state true i (prior k t.1 i) 0 <| Tree.fence .tcAfter q) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have hs := h.seq_lt hc hi
  have pos := h.chunks_pos hc hi
  obtain ⟨hp, -⟩ := seat_warp hw
  have hh : task k t.1 i % 32 < 32 := Nat.mod_lt _ (by decide)
  have count : (rows k (seqNo k t.1 i) + 63)/64 ≤ rows k (seqNo k t.1 i) + 1 := by omega
  have more : 0 < (rows k (seqNo k t.1 i) + 63)/64 := by have := h.rows_pos hs; omega
  have small : (rows k (seqNo k t.1 i) + 63)/64 < 2^31 := by
    have := h.rows_le hs; have := h.total_le; omega
  rw [show before t i = (103,task k t.1 i)::(2373,seqNo k t.1 i)::(2375,task k t.1 i%32)::(gates (prior k t.1 i) ++ flips (prior k t.1 i+i) ++ vals (prior k t.1 i) ++ outs (prior k t.1 i) ++ start (seat t) ++ steady t) by
    unfold before; rw [ite_eq_left hi]; rfl]
  refine Go.mono (n := n + 21 + 15) ?_ (by omega)
  refine Walk.bounds h .state (by decide) hs rfl rfl rfl ?_
  rw [show Role.state.boundPc + 15 = 2240 from rfl]
  simp only [Role.boundValues,Role.boundReg,Role.width,reduceCtorEq,↓reduceIte,Nat.add_one_sub_one,List.cons_append,List.nil_append]
  have lt : AluOp.apply (.setp .lt 32 true) [(rows k (seqNo k t.1 i) + 63)/64,1] = 0 := by
    rw [a_lts,signed_nat small,signed_nat (by decide),ind_eq]; omega
  refine Go.alu ht rfl rfl rfl rfl rfl lt ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  have hb := h.below .rd
  rw [Arr.size] at hb
  obtain ⟨b1, b2⟩ := slotBytes (t := t) h (.inl rfl) hs
  refine Go.alu ht rfl rfl rfl rfl rfl (show _ = Arr.rd.addr k + 4*seqNo k t.1 i by rw [a_add]; exact Nat.mod_eq_of_lt (by omega)) ?_
  refine Walk.fixed h (xs := fun _ => readSlot k (seqNo k t.1 i)) rfl rfl (congrArg some b1) b2 ?_
  obtain ⟨e1, e2⟩ := History.head_parts ⟨task k t.1 i % 32, hh⟩
  iterate 5 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl e1 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl e2 ?_
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.wait h (v := 1-(prior k t.1 i+i)%2) rfl rfl (word_at _) rfl rfl (Nat.mod_lt _ (by decide)) (parity _) ?_
  refine Walk.fence h rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (fresh_test h hs) ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.mono (n := n) (Go.sel (b' := opened t i) ?_ (Walk.toFile (Walk.sub ?_ (cont _)))) (by omega)
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [opened_keys]; decide +kernel

def readyKeys : List Nat := [2585,2388,2389] ++ keys (stages 0 0) ++ keys (start 0) ++ aroundKeys
theorem ready_keys : keys (ready t i) = readyKeys := rfl

/-- What the row's load leaves. -/
theorem ready_holds {F : Nat → Nat} (hF : ∀ r ∈ carried, F r = fileOf (opened t i) r) (h5 : F 2585 = 1344) : Holds F (ready t i) := by
  have h0 := holds_file (b := opened t i) opened_keys opened_nodup
  have h1 := (Holds.append (a := [(2412,_),(2417,_),(2401,_)]) (b := (ready t i).tail)).1 h0
  have h2 := h1.2.moved (R := carried) hF (rfl : _ = readyKeys.tail) (by decide +kernel)
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h5
  · exact h2 x hx

/-- The registers around chunk `a` of `N`. -/
def running (t : Thread k) (i a N : Nat) : Regs := head (seat t) i (prior k t.1 i+a) ++ counted t i a N

set_option maxHeartbeats 2000000 in
/-- The chunks. -/
theorem chunks_walk (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1)
    (cont : ∀ m, Walk (env k d t) n 3745 m (running t i (chunks k t.1 i) (chunks k t.1 i)) q) :
    Walk (env k d t) (n + chunks k t.1 i * 1400 + 40) 2427 m (ready t i)
      ((List.range (chunks k t.1 i)).foldr (fun a q => Tree.acts (env k d t) t (chunk (seat t) i (prior k t.1 i+a)) (fileOf (running t i a (chunks k t.1 i))) fun _ => q) q) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have hs := h.seq_lt hc hi
  have pos := h.chunks_pos hc hi
  have hr : rows k (seqNo k t.1 i) < 2^31 := by have := h.rows_le hs; have := h.total_le; omega
  have hN : 2 * ((rows k (seqNo k t.1 i) + 127)/128) = chunks k t.1 i := by unfold chunks; omega
  have small : (rows k (seqNo k t.1 i) + 127)/128 < 2^30 := by
    have := h.rows_le hs; have := h.total_le; omega
  have ceil := ceil_count (p := 7) hr (.inr rfl) (show 0 = _ by rw [sar_nat hr (by decide), Nat.div_eq_of_lt hr]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine Go.mono (n := n + chunks k t.1 i * 1400 + 16) ?_ (by omega)
  iterate 8 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl ceil.2.2.2 ?_
  have lt : AluOp.apply (.setp .lt 32 true) [(rows k (seqNo k t.1 i) + (2^7-1))/2^7,1] = 0 := by
    rw [a_lts,signed_nat (by omega),signed_nat (by decide),ind_eq]; omega
  refine Go.alu ht rfl rfl rfl rfl rfl lt ?_
  refine Go.past ht rfl rfl rfl rfl ?_
  have two : AluOp.apply (.shl 32) [(rows k (seqNo k t.1 i) + (2^7-1))/2^7,1] = chunks k t.1 i := by
    rw [a_shl (P := 2) rfl]; omega
  refine Go.alu ht rfl rfl rfl rfl rfl two ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  have lim : chunks k t.1 i < 2^32 := by omega
  refine Go.mono (n := n + (chunks k t.1 i - 0) * 1400) (Go.sel (b' := running t i 0 (chunks k t.1 i)) ?_ ?_) (by rw [Nat.sub_zero])
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  generalize chunks k t.1 i = N at *
  refine Walk.loop (F := fun a => n + (N-a)*1400) (R := fun a => running t i a N) (head := 2443) (stop := 3745) ?_ pos (fun m => Go.mono (cont m) (by omega)) _
  intro a ha q cont m
  refine Go.mono (Walk.chunk (s := n + (N-(a+1))*1400 + 6) (free := counted t i a N) h hw rfl (fun m => ?_) m) ?_
  · have e1 : AluOp.apply (.add 32) [a,1] = a+1 := by rw [a_add]; omega
    have e2 : AluOp.apply (.setp .ne 32 false) [a+1,N] = ind (a+1 < N) := by
      rw [a_ne,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt lim]; unfold ind; split <;> split <;> omega
    refine Go.alu ht rfl rfl rfl rfl rfl e1 ?_
    refine Go.alu ht rfl rfl rfl rfl rfl e2 ?_
    iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    have cont := cont m
    split at cont
    · refine Go.taken ht rfl rfl rfl (ind_ne.mpr ‹_›) (Go.sel ?_ cont)
      repeat' first | exact True.intro | refine And.intro rfl ?_
    · refine Go.past ht rfl rfl rfl (ind_eq.mpr ‹_›) (Go.sel ?_ cont)
      repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [show N-a = N-(a+1)+1 by omega]; omega

theorem slot_test (h : Setup k d) (hs : s < B k) :
    AluOp.apply (.and 1) [AluOp.apply (.setp .gt 32 true) [writeSlot k s,4294967295], AluOp.apply (.setp .lt 32 false) [writeSlot k s,slots k]] = 1 := by
  obtain ⟨lt, lt', -⟩ := h.host.indices s hs
  have hs : slots k < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rw [a_ltu, a_gts, ind_and, signed_nat lt', show toInt 32 4294967295 = -1 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hs]
  exact ind_one ⟨by omega, lt⟩

set_option maxHeartbeats 2000000 in
/-- After the chunks, to the row's store. -/
theorem close_walk (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1)
    (cont : ∀ m, Walk (env k d t) n 3758 m (bank (bits1 (4684 :: 4689 :: kept) 0) (fileOf (closed t i (prior k t.1 i+chunks k t.1 i)))) q) :
    Walk (env k d t) (n + 14) 3745 m (running t i (chunks k t.1 i) (chunks k t.1 i))
      (Tree.fixed 4 [gl k (Arr.wr.addr k + 4*seqNo k t.1 i) 4] (fun _ => writeSlot k (seqNo k t.1 i)) <|
        Tree.await t.1 .state false i (prior k t.1 i+chunks k t.1 i) 0 <| Tree.fence .tcAfter q) := by
  have ht := h.ofText t
  have hs := h.seq_lt t.1.isLt hi
  have hb := h.below .wr
  have hbs := h.batch_le
  have htot := h.total_le
  rw [Arr.size] at hb
  obtain ⟨b1, b2⟩ := slotBytes (t := t) h (.inr rfl) hs
  obtain ⟨-, lt, -⟩ := h.host.indices _ hs
  have w : AluOp.apply (.mulWide 32 true) [seqNo k t.1 i,4] = 4 * seqNo k t.1 i := by
    rw [mulWide32 true (by omega) (by decide), Nat.mul_comm]
  refine Go.alu ht rfl rfl rfl rfl rfl w ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (show _ = Arr.wr.addr k + 4*seqNo k t.1 i by rw [a_add]; exact Nat.mod_eq_of_lt (by omega)) ?_
  refine Walk.fixed h (xs := fun _ => writeSlot k (seqNo k t.1 i)) rfl rfl (congrArg some b1) b2 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.wait h (v := (prior k t.1 i+chunks k t.1 i+i)%2) rfl rfl (word_at' _) rfl rfl (Nat.mod_lt _ (by decide)) (parity' _) ?_
  refine Walk.fence h rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (slot_test h hs) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (show _ = writeSlot k (seqNo k t.1 i) by rw [a_cvt]; dsimp only; omega) ?_
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.mono (n := n) (Go.sel (b' := closed t i (prior k t.1 i+chunks k t.1 i)) ?_ (Walk.toFile (Walk.sub ?_ (cont _)))) (by omega)
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [closed_keys]; decide +kernel

/-- What the row's store leaves. -/
def settled (t : Thread k) (i n : Nat) : Regs := flips (n+i+1) ++ gates n ++ vals n ++ outs n ++ fixed (seat t) ++ (around t i).filter fun x => x.1 != 2383
def settledKeys : List Nat := [2383,2380] ++ keys (gates 0) ++ keys (vals 0) ++ keys (outs 0) ++ keys (fixed 0) ++ aroundKeys.filter fun r => r != 2383
theorem settled_holds {F : Nat → Nat} (hF : ∀ r ∈ kept.filter fun r => r != 2383 && r != 2380, F r = fileOf (closed t i n) r) (hf : Holds F (flips (n+i+1))) :
    Holds F (settled t i n) := by
  have h0 := holds_file (b := closed t i n) closed_keys closed_nodup
  have h1 : Holds (fileOf (closed t i n)) ((settled t i n).drop 2) := fun x hx => h0 x (by
    simp only [settled, flips, closed, stages, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.mem_append, List.mem_cons, List.mem_filter] at hx ⊢
    tauto)
  have h2 := h1.moved hF (rfl : _ = settledKeys.drop 2) (by decide +kernel)
  intro x hx
  rcases List.mem_append.1 (show x ∈ flips (n+i+1) ++ (settled t i n).drop 2 from hx) with hx | hx
  · exact hf x hx
  · exact h2 x hx

set_option maxHeartbeats 2000000 in
/-- The next task, if there is one. -/
theorem next_walk (h : Setup k d) (hi : i < tasks k t.1)
    (cont : ∀ m, Walk (env k d t) n (if i+1 < tasks k t.1 then 2225 else 3872) m (before t (i+1)) q) :
    Walk (env k d t) (n + 18) 3855 m (settled t i (prior k t.1 i+chunks k t.1 i)) q := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have next : AluOp.apply (.add 32) [task k t.1 i,k.nctas] = task k t.1 (i+1) := by
    have := h.task_next_lt hc hi
    rw [task_next] at this ⊢
    rw [a_add,Nat.mod_eq_of_lt (by omega)]
  have more := h.hasNext hc hi
  have cont := cont m
  have hq : prior k t.1 (i+1) = prior k t.1 i+chunks k t.1 i := rfl
  unfold before at cont
  dsimp only at cont
  rw [hq, show prior k t.1 i+chunks k t.1 i+(i+1) = prior k t.1 i+chunks k t.1 i+i+1 from rfl] at cont
  refine Go.alu ht rfl rfl rfl rfl rfl next ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  by_cases hn : i+1 < tasks k t.1
  · rw [ite_eq_left hn, ite_eq_left hn] at cont
    have hb : task k t.1 (i+1) < B k * 32 := (h.task_iff hc).2 hn
    refine Go.alu ht rfl rfl rfl rfl rfl (h.div32 hb (.inl rfl)) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (h.mod32 hb) ?_
    iterate 6 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (h.modB (h.seq_lt hc hn) (.inl rfl)) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl more ?_
    refine Go.mono (Go.taken ht rfl rfl rfl (ind_ne.mpr hn) (Go.sel ?_ cont)) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right hn, ite_eq_right hn] at cont
    iterate 10 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl more ?_
    refine Go.mono (Go.past ht rfl rfl rfl (ind_eq.mpr hn) (Go.sel ?_ cont)) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_

theorem body_walk (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1)
    (cont : ∀ m, Walk (env k d t) n (if i+1 < tasks k t.1 then 2225 else 3872) m (before t (i+1)) q) (m : Nat) :
    Walk (env k d t) (n + (1 + chunks k t.1 i) * Site.length) 2225 m (before t i) (body d t i q) := by
  have hs := h.seq_lt t.1.isLt hi
  obtain ⟨hp, -⟩ := seat_warp hw
  have hh : task k t.1 i % 32 < 32 := Nat.mod_lt _ (by decide)
  have lt := (h.host.indices _ hs).1
  have o := holds_file (b := opened t i) opened_keys opened_nodup
  have c := holds_file (b := closed t i (prior k t.1 i+chunks k t.1 i)) closed_keys closed_nodup
  have f0 : Holds (fileOf (opened t i)) (start (seat t)) := fun x hx => o x (by simp only [opened, List.mem_append]; exact .inl (.inr hx))
  have a0 : Holds (fileOf (opened t i)) (around t i) := fun x hx => o x (by simp only [opened, List.mem_append]; exact .inr hx)
  have f1 : Holds (fileOf (closed t i (prior k t.1 i+chunks k t.1 i))) (fixed (seat t)) := fun x hx => c x (by simp only [closed, List.mem_append]; exact .inl (.inr hx))
  have a1 : Holds (fileOf (closed t i (prior k t.1 i+chunks k t.1 i))) (around t i) := fun x hx => c x (by simp only [closed, List.mem_append]; exact .inr hx)
  refine Go.mono (n := n + 18 + 100 + 14 + chunks k t.1 i * 1400 + 40 + 170 + 40) ?_ (by
    have := h.chunks_pos t.1.isLt hi
    rw [show Site.length = 7598 from rfl]; omega)
  unfold body
  refine open_walk h hw hi fun m => Walk.loadRow h hw hh (fresh_test h hs) rfl f0 (a0 (2325,seat t) (List.mem_of_getElem? (i := 24) rfl)) rfl (fun hf => ?_) fun F m hF h5 => ?_
  · have e := fresh_slot h hs hf
    refine ⟨?_, e ▸ lt⟩
    have lt' := (h.host.indices _ hs).2.1
    rw [← row_address h hh hp (e ▸ lt)]
    show AluOp.apply (.add 64) [Arr.pool.addr k, shifted k (AluOp.apply (.cvt 64 32 true) [readSlot k _]) _ _] = _
    rw [e, show AluOp.apply (.cvt 64 32 true) [writeSlot k (seqNo k t.1 i)] = writeSlot k (seqNo k t.1 i) from by
      simp only [AluOp.apply, ↓reduceIte, signed_nat lt']; exact ofInt_nat (by omega)]
  refine Walk.ofFile (b := ready t i) (fun r hr => ?_) (fun r v hv => ready_holds hF h5 _ (lookup_mem hv)) ?_
  · rw [ready_keys] at hr
    exact List.all_eq_true.1 (show (readyKeys.all fun r => (bits1 (2585 :: carried) 0).testBit r) = true by decide +kernel) r hr
  refine chunks_walk h hw hi fun m => close_walk h hw hi fun m => Walk.saveRow h hw hh lt f1 (Holds.append (a := [(2383,_)]) (b := [(2380,_)]) |>.2 ⟨?_, ?_⟩) rfl rfl (row_address h hh hp lt) fun F m hF hf => ?_
  · intro x hx
    obtain rfl := List.mem_singleton.1 hx
    refine (a1 (2383,1-(prior k t.1 i+i)%2) (List.mem_of_getElem? (i := 31) rfl)).trans ?_
    have := chunks_even k t.1 i
    omega
  · intro x hx
    obtain rfl := List.mem_singleton.1 hx
    exact c (2380,_) (by simp [closed, stages, turns])
  refine Walk.ofFile (b := settled t i (prior k t.1 i+chunks k t.1 i)) (fun r hr => ?_) (fun r v hv => settled_holds hF hf _ (lookup_mem hv)) (next_walk h hi cont)
  rw [show keys (settled t i (prior k t.1 i+chunks k t.1 i)) = settledKeys from rfl] at hr
  exact List.all_eq_true.1 (show (settledKeys.all fun r => (bits1 kept 0).testBit r) = true by decide +kernel) r hr
end State
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.body_walk
