import Kernels.GatedDelta.HeapSaved
import Kernels.GatedDelta.NumRows

/-! # The state that a task begins with is the host's

A thread loads its row from the slot, a pair of numbers at a time, and stores it to Tensor Memory. The kernel writes
the row's slot only where the same thread saves it, after the task's chunks: the load finds what the host has put there. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {i j m : Nat} {F G : Nat → Nat}

/-- The meetings before an item are no fewer than those before an earlier one. -/
theorem Tree.Trace.rising {n : Nat} {q q' : Tree} {xs : List Tree.Item} (p : Tree.Trace m q xs n q') : (∀ x ∈ xs, m ≤ x.m) ∧ xs.Pairwise fun x y => x.m ≤ y.m := by
  induction p with
  | nil => exact ⟨by simp,.nil⟩
  | cons _ _ _ _ ih => exact ⟨by simpa using fun x hx => (Nat.le_add_right _ _).trans (ih.1 x hx),.cons (fun x hx => (Nat.le_add_right _ _).trans (ih.1 x hx)) ih.2⟩

theorem Ran.count {e : Env Nat Loc} {m m' : Nat} {as : List Code} {xs : List Tree.Item} (h : Ran e t m F as xs m' G) : m' = m + GatedDelta.meets as := by
  induction h with
  | nil => rfl
  | run _ _ _ ih => rw [ih]; simp [GatedDelta.meets,Code.meets]
  | op _ _ _ _ ih => rw [ih,Op.action_meets]; simp [GatedDelta.meets,Code.meets,Nat.add_assoc]

/-- An own load, with its event and its register. -/
theorem Scene.Does.gld_event {a pc w : Nat} {ls : List (List Loc)} {ds : List Nat} {x : Tree.Item} (S : σ.Does t a pc (.gld w ls ds) G x) (nd : ds.Nodup) (hi : i < ds.length) {fp : List Loc} (hl : ls[i]? = some fp) :
    ∃ e v, H.X.ev e = .own t (t,a) 0 (.acc ⟨fp,.read .weak .ret v⟩) ∧ ∀ N < 2^(8*w), H.X.rv e = .num N → G (ds.getD i 0) = N := by
  obtain ⟨F,-,hF⟩ := S.outs
  have e : x.recd = _ := S.eff
  obtain ⟨e',he,-⟩ := σ.own_access S.tag (p := 0) (j := i) (A := ⟨fp,.read .weak .ret (x.told.own i)⟩) (by rw [e]; simp [List.getElem?_zipIdx,hl]) (.inr rfl)
  refine ⟨e',_,he,fun N lt hN => ?_⟩
  have hv : x.told.own i = .num N := by rw [← hN]; simp [Exec.rv,Exec.acc?,he]
  rw [← hF (ds.getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]
  refine (over_zipIdx nd hi).trans ?_
  unfold values
  rw [hv,loaded_num lt]

namespace State

/-- The registers of a quarter, as pairs of numbers and as numbers; the lines that take the pairs apart, and the store. -/
def word (j : Nat) : Nat := 2419 + 50*j
def number (j : Nat) : Nat := if j = 3 then 2587 else 2436 + 50*j
def parts (j : Nat) : Nat := if j = 3 then 2405 else 2284 + 40*j
def puts (j : Nat) : Nat := if j = 3 then 2421 else 2300 + 40*j

theorem zero_lines : ∀ j < 4, (line (2261+40*j)).2 = .alu .mov (word j-1) [.imm 0] ∧ (line (2261+40*j+1)).2 = .alu (.pack 32) (word j) [.reg (word j-1),.reg (word j-1)] ∧
    ∀ x < 16, 0 < x → (line (2261+40*j+1+x)).2 = .alu .mov (word j+x) [.reg (word j)] := by
  intro j hj; refine ⟨by interval_cases j <;> rfl,by interval_cases j <;> rfl,fun x hx h0 => ?_⟩
  interval_cases j <;> interval_cases x <;> rfl
theorem part_lines : ∀ j < 4, ∀ x < 16, (line (parts j+x)).2 = .unpack 32 [number j+2*x,number j+2*x+1] (.reg (word j+x)) := by
  intro j hj x hx; interval_cases j <;> interval_cases x <;> rfl

theorem zeros_ok : ∀ j < 4, (settle [] ((zeros j).map Code.shape)).1 = true := by intro j hj; interval_cases j <;> decide +kernel
theorem reads_ok {slot h p : Nat} : ∀ j < 4, (settle (List.range' (2261+40*j) 17) ((zeros j ++ reads k slot h p j).map Code.shape)).1 = true := by
  intro j hj
  have : (zeros j ++ reads k slot h p j).map Code.shape = (zeros j).map Code.shape ++ (List.range 4).map fun i => { outs := List.range' (2419+50*j+4*i) 4 } := by simp [reads,Code.shape,Op.reads,Op.outs]
  rw [this]; interval_cases j <;> decide +kernel
/-- What the list `as` that stores a quarter does: it keeps the pairs, takes them apart and stores the numbers. -/
structure Puts (j : Nat) (as : List Code) : Prop where
  ok : (settle [] (as.map Code.shape)).1 = true
  keep : ∀ x < 16, word j+x ∉ as.flatMap Code.outs
  has : ∀ x < 16, parts j+x ∈ (as.map Code.shape).flatMap Stretch.ps
  store : as[1]? = some (.op (puts j) (.tcSt .s32x32b 0 0 (32*j) (List.range' (number j) 32)))

theorem fill_puts : ∀ j < 3, Puts j (fill j) := by
  intro j hj; interval_cases j <;> exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,rfl⟩
theorem filled_puts {p i n : Nat} : Puts 3 (filled p i n) := by
  have e : (filled p i n).map Code.shape = (filled (if p = 0 then 0 else 1) 0 0).map Code.shape ∧ (filled p i n).flatMap Code.outs = (filled (if p = 0 then 0 else 1) 0 0).flatMap Code.outs := by
    by_cases h : p = 0
    · subst h; exact ⟨rfl,rfl⟩
    · unfold filled; rw [ite_eq_right h,ite_eq_right h,ite_eq_right (by decide)]; exact ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,by unfold filled; rfl⟩ <;> simp only [e.1,e.2] <;> split <;> decide +kernel

theorem opening_ok : ∀ j < 4, (spots .state .state (some .tcSt) ((0,32),32*j,32*j+32) 2230 2447 0 (puts j) (puts j) && quiet .state ((0,32),32*j,32*j+32) (puts j+1) 2440) = true := by
  intro j hj; interval_cases j <;> decide +kernel

/-- **A quarter of the row** goes from its pairs to Tensor Memory. -/
theorem quarter_put (hσ : σ.lines = scriptOf) {S : Nat → Nat} (hw : 4 ≤ wp t ∧ wp t < 8) (hj : j < 4) {n a : Nat} {x : Tree.Item} (W : σ.During t a n 2230 2447)
    (words : ∀ x < 16, ∀ h < 2, bits (G (word j+x)) (32*h) 32 = S (2*(16*j+x)+h)) (eqs : ∀ x < 16, eqAt G (parts j+x)) (D : σ.Does t a (puts j) (.tcSt .s32x32b 0 0 (32*j) (List.range' (number j) 32)) G x)
    {u : Nat} (hu : u < 32) : σ.Kept [.cell t.1 (seat t) (32*j+u)] (10000*n+2440) (S (32*j+u)) := by
  obtain ⟨hp,-,-,ht⟩ := seat_warp hw
  have ok := opening_ok j hj
  rw [Bool.and_eq_true] at ok
  have cell : tcCell t .s32x32b 0 0 (32*j) u = .cell t.1 (seat t) (32*j+u) := by rw [cell_of rfl ht hp (by decide),cell32]
  have T := D.tcSt (i := u) (by simpa using hu)
  rw [cell,show (List.range' (number j) 32).getD u 0 = number j+u by simp [List.getD_eq_getElem?_getD,hu]] at T
  have val : G (number j+u) = S (32*j+u) := by
    have eq := eqs (u/2) (by omega)
    unfold eqAt at eq
    rw [part_lines j hj (u/2) (by omega)] at eq
    have w0 := words (u/2) (by omega) 0 (by decide)
    have w1 := words (u/2) (by omega) 1 (by decide)
    have eq : G (number j+2*(u/2)) = bits (G (word j+u/2)) 0 32 ∧ G (number j+2*(u/2)+1) = bits (G (word j+u/2)) 32 32 := eq
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · rw [show number j+u = number j+2*(u/2) by omega,eq.1,show 32*j+u = 2*(16*j+u/2)+0 by omega]; exact w0
    · rw [show number j+u = number j+2*(u/2)+1 by omega,eq.2,show 32*j+u = 2*(16*j+u/2)+1 by omega]; exact w1
  have small : S (32*j+u) < 2^32 := by
    rw [show 32*j+u = 2*(16*j+u/2)+u%2 by omega,← words (u/2) (by omega) (u%2) (by omega)]; exact Nat.mod_lt _ (by decide)
  rw [val,Nat.mod_eq_of_lt small] at T
  have at_ : puts j < 2440 := by unfold puts; split <;> omega
  exact T.kept hσ W (role_of ht hp) (j := 0) ok.1 (lies_at ⟨rfl,rfl⟩ hp (q := 32*j+u) (by change _ = 0 + _; omega) (by change _ < 128; omega) (by unfold Within; dsimp only; omega)) ok.2 (by decide) (by omega) le_rfl

theorem put_ran {f : Nat → Nat} (hf : ∀ {q : Nat} {x : Tree.Item}, ((σ.tags t).filterMap id)[q]? = some x → (σ.tags t)[f q]? = some (some x)) (hσ : σ.lines = scriptOf) {S : Nat → Nat} (hw : 4 ≤ wp t ∧ wp t < 8) (hj : j < 4)
    {n M M₁ : Nat} {as : List Code} (P : Puts j as) {xs ys rest : List Tree.Item} (e : (σ.tags t).filterMap id = xs ++ (ys ++ rest)) (R : Ran (env k d t) t M F as ys M₁ G) (W : σ.During t (f (xs.length+1)) n 2230 2447)
    (words : ∀ x < 16, ∀ h < 2, bits (F (word j+x)) (32*h) 32 = S (2*(16*j+x)+h)) {u : Nat} (hu : u < 32) : σ.Kept [.cell t.1 (seat t) (32*j+u)] (10000*n+2440) (S (32*j+u)) := by
  obtain ⟨x,D⟩ := R.does hf e P.ok P.store
  exact quarter_put hσ hw hj W (fun x hx h hh => by rw [R.keeps (P.keep x hx)]; exact words x hx h hh) (fun x hx => R.steady P.ok _ (P.has x hx) (by simp)) D hu

/-- **A pair of the row that is loaded** before the task closes is the host's. -/
theorem pair_loaded (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1) (old : readSlot k (seqNo k t.1 i) ≠ 0xffffffff)
    {q a r₁ n : Nat} (hq : q < 64) {e : H.E} {v : Val} (ev : H.X.ev e = .own t (t,a) 0 (.acc ⟨gl k (stateAt k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) (2*q)) 8,.read .weak .ret v⟩))
    {c₁ : Cue} (g₁ : (σ.lines t)[r₁]? = some (i,n,c₁)) (first : n < prior k t.1 i + chunks k t.1 i) (le : σ.spot t a ≤ r₁) :
    ∃ N, H.X.rv e = .num N ∧ N < 2^64 ∧ ∀ h < 2, bits N (32*h) 32 = incoming k (seqNo k t.1 i) (headNo k t.1 i) (seat t) (2*q+h) := by
  have s := H.setup
  have hb := s.seq_lt t.1.isLt hi
  have hp := (seat_warp hw).1
  have fp : H.X.fp e = gl k (stateAt k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) (2*q)) 8 := by rw [Exec.fp,ev]; rfl
  have same := (s.host.indices _ hb).2.2.resolve_left old
  have rd : H.X.Reads e := by simp [Exec.Reads,Exec.acc?,ev,Lachesis.Op.reads]
  have pool {l : Loc} (hl : l ∈ H.X.fp e) : Belongs k .pool l := by rw [fp,same] at hl; exact s.pool_byte hb (head_lt ..) hp hq hl
  obtain ⟨N,rv,lt,sl⟩ := init_read he rd (fun l hl => by obtain ⟨_,_,al⟩ := pool hl; obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte al; exact ⟨_,_,rfl⟩) (fun {w l} rf => by
    by_contra ni
    obtain ⟨wr,-,lw,lr⟩ := H.ok.wf.rf_wf _ _ _ rf
    obtain ⟨t',i',q',v',D⟩ := K.saver he (pool lr) ni wr lw
    obtain ⟨a',p,ew⟩ := D.ev
    have lw' : l ∈ word2 t' i' q' := by rw [Exec.In,Exec.fp,ew] at lw; exact lw
    have hp' := (seat_warp D.warp)
    obtain ⟨e1,e2,e3,e4⟩ := s.resume_overlap hb (head_lt ..) hp hq old (s.seq_lt t'.1.isLt D.task) (head_lt ..) (e' := seat t') hp'.1 D.pair (by rw [← fp]; exact lr) lw'
    obtain ⟨e5,e6⟩ := s.task_inj t.1.isLt t'.1.isLt (i := i) (i' := i') (by unfold seqNo at e1; unfold headNo at e2; omega)
    obtain rfl : t = t' := Prod.ext (Fin.ext e5) (Fin.ext (by rw [(seat_warp hw).2.2.2,hp'.2.2.2,e3]))
    subst e6 e4
    obtain ⟨b,w',v'',⟨r₀,c₀,g₀,le₀⟩,ew',-⟩ := row_saved hσ (K.flow hσ) (K.all_over c) hw hi hq
    obtain ⟨rfl,-⟩ := D.one K ⟨hw,hi,hq,b,0,ew'⟩
    have lt : a < b := by
      by_contra ge
      have r := (le₀.trans ((σ.placed t).mono (Nat.le_of_not_lt ge))).trans le
      have := σ.index_lt g₁ g₀ (.inl first)
      omega
    exact H.ok.not_cause_rf rf (History.global_cause ev ew' lt (by simp [Exec.proxy,ev]) (by simp [Exec.proxy,ew'])))
  obtain ⟨-,len,get⟩ := s.gl_get (s.state_buffer (s.host.indices _ hb).1) (pair_bounds (k := k) (slot := writeSlot k (seqNo k t.1 i)) (head_lt k t.1 i) hp hq).1 (pair_bounds (head_lt k t.1 i) hp hq).2
  rw [← same] at len
  have b8 : ∀ l ∈ H.X.fp e, (H.X.space l).bits = 8 := fun l hl => by obtain ⟨_,_,al⟩ := pool hl; obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte al; rw [H.graph.space]; rfl
  rw [span_eq b8,fp,len] at lt
  refine ⟨N,rv,lt,fun h hh => ?_⟩
  have byte (y : Nat) (hy : y < 4) : bits N (8*(4*h+y)) 8 = incoming k (seqNo k t.1 i) (headNo k t.1 i) (seat t) (2*q+h) / 256^y % 256 := by
    have hl := List.getElem?_eq_getElem (l := gl k (stateAt k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) (2*q)) 8) (i := 4*h+y) (by rw [len]; omega)
    exact sl _ _ _ (by rw [fp]; exact hl) (s.pair_input hb (head_lt ..) hp hq old hh hy hl) (Nat.mod_lt _ (by decide))
  have small : incoming k (seqNo k t.1 i) (headNo k t.1 i) (seat t) (2*q+h) < 2^32 := by unfold incoming; split; exacts [by decide,word_lt ..]
  refine bits_ext (b := 8) (m := 4) (by decide) (Nat.mod_lt _ (by decide)) small fun y hy => ?_
  have := byte y hy
  rw [show bits (bits N (32*h) 32) (8*y) 8 = bits N (8*(4*h+y)) 8 by unfold bits; interval_cases h <;> interval_cases y <;> omega,this]
  unfold bits
  rw [Nat.pow_mul]; rfl

/-- **The pairs of a quarter**, zeros where the slot is fresh. -/
theorem quarter_words (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1) (hj : j < 4)
    {f : Nat → Nat} (mf : Monotone f) (hf : ∀ {q : Nat} {x : Tree.Item}, ((σ.tags t).filterMap id)[q]? = some x → (σ.tags t)[f q]? = some (some x)) {M M₁ r₁ n b : Nat} {xs ys rest : List Tree.Item} (e : (σ.tags t).filterMap id = xs ++ (ys ++ rest))
    (R : Ran (env k d t) t M F (zeros j ++ if fresh k (seqNo k t.1 i) then [] else reads k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j) ys M₁ G)
    {c₁ : Cue} (g₁ : (σ.lines t)[r₁]? = some (i,n,c₁)) (first : n < prior k t.1 i + chunks k t.1 i) (hb : xs.length + ys.length ≤ b) (le : σ.spot t (f b) ≤ r₁) :
    ∀ x < 16, ∀ h < 2, bits (G (word j+x)) (32*h) 32 = incoming k (seqNo k t.1 i) (headNo k t.1 i) (seat t) (2*(16*j+x)+h) := by
  intro x hx h hh
  by_cases old : readSlot k (seqNo k t.1 i) = 2^32-1
  · have fr : fresh k (seqNo k t.1 i) = true := by unfold fresh; rw [old]; rfl
    rw [fr,ite_eq_left rfl,List.append_nil] at R
    obtain ⟨l0,l1,l2⟩ := zero_lines j hj
    have eqs {q : Nat} (h : 2261+40*j ≤ q ∧ q < 2261+40*j+17) : eqAt G q := R.steady (zeros_ok j hj) q (by simp only [zeros,List.map_cons,List.map_nil,Code.shape,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_range'_1]; exact h) (by simp)
    have z0 := eqs (q := 2261+40*j) (by omega)
    have z1 := eqs (q := 2261+40*j+1) (by omega)
    unfold eqAt at z0 z1
    rw [l0] at z0
    rw [l1] at z1
    have z0 : G (word j-1) = 0 := gives_apply (o := .mov) rfl |>.mp z0
    have z1 : G (word j) = AluOp.apply (.pack 32) [G (word j-1),G (word j-1)] := gives_apply (o := .pack _) rfl |>.mp z1
    rw [z0] at z1
    have z1 : G (word j) = 0 := z1.trans (by decide +kernel)
    have z : G (word j+x) = 0 := by
      rcases Nat.eq_zero_or_pos x with rfl | pos
      · exact z1
      · have z2 := eqs (q := 2261+40*j+1+x) (by omega)
        unfold eqAt at z2
        rw [l2 x hx pos] at z2
        have z2 : G (word j+x) = G (word j) := gives_apply (o := .mov) rfl |>.mp z2
        rw [z2,z1]
    rw [z]
    unfold incoming
    rw [ite_eq_left old]; simp [bits]
  · have fr : fresh k (seqNo k t.1 i) = false := by unfold fresh; simpa using old
    rw [fr,ite_eq_right (by decide)] at R
    have at_ : (zeros j ++ reads k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j)[1+x/4]? = some (.op (2279+40*j+x/4) (.gld 8 (pairs k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j (x/4)) (List.range' (2419+50*j+4*(x/4)) 4))) := by
      rw [List.getElem?_append_right (by simp [zeros])]
      simp only [zeros,List.length_singleton,Nat.add_sub_cancel_left]
      unfold reads; rw [List.getElem?_map,List.getElem?_range (by omega)]; rfl
    have len := R.length
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨y,D⟩ := R.does hf e (reads_ok j hj) at_
    obtain ⟨ev,v,he',val⟩ := D.gld_event List.nodup_range' (i := x%4) (by simp; omega) (fp := gl k (stateAt k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) (2*(16*j+x))) 8) (by
      unfold pairs; rw [List.getElem?_map,List.getElem?_range (Nat.mod_lt _ (by decide)),Option.map_some,show 4*(4*j+x/4)+x%4 = 16*j+x by omega])
    obtain ⟨N,rv,small,parts⟩ := pair_loaded K hσ he c hw hi old (by omega) he' g₁ first (((σ.placed t).mono (mf (by omega))).trans le)
    have val := val N small rv
    rw [show (List.range' (2419+50*j+4*(x/4)) 4).getD (x%4) 0 = word j+x by simp [List.getD_eq_getElem?_getD,Nat.mod_lt,word]; omega] at val
    rw [val]; exact parts h hh

/-- **The row that a task begins with** is in Tensor Memory before its first chunk. -/
theorem row_loaded (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1) :
    ∀ m < 128, σ.Kept [.cell t.1 (seat t) m] (10000*prior k t.1 i + 2440) (incoming k (seqNo k t.1 i) (headNo k t.1 i) (seat t) m) := by
  have hr : GatedDelta.role (wp t) = .state := role_of (seat_warp hw).2.2.2 (seat_warp hw).1
  have pos := H.setup.chunks_pos t.1.isLt hi
  obtain ⟨n',xs₁,xs₂,e₀,p⟩ := (K.all_over c).body t
  unfold bodyOf at p
  rw [hr] at p
  dsimp only at p
  obtain ⟨ys₁,ys₂,r,e₁,p₁⟩ := (passes p hi).1
  obtain ⟨zs₁,zs₂,r',e₂,p₂⟩ := (passes p hi).2.1 0 pos
  have rise := p.rising.2
  obtain ⟨f,mf,hf,-,-⟩ := places (σ.tags t)
  generalize hM : Thru.first (wp t) + (if wp t = 4 then 3 else 2) + ((List.range i).map fun i => 53*chunks k t.1 i + 11).sum = M at p₁ p₂
  -- the first wait of the first chunk
  obtain ⟨o,c₁,ho,hc₁,hp₁,⟨b₁,s₁⟩,t₁⟩ := edges (d := d) t i (prior k t.1 i) hw (ln t == 0) 2447 (by decide)
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp ho
  obtain ⟨us,_,_,_,rfl,R₀,-⟩ := p₂.ran
  obtain ⟨x₁,_,hx₁,m₁,a₁,-⟩ := R₀.acted (holds _ _ _) hu
  have i₁ : xs₂[zs₁.length+u]? = some x₁ := by
    rw [e₂,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx₁).1]; exact hx₁
  have tag₁ : (σ.tags t)[f (xs₁.length+(zs₁.length+u))]? = some (some x₁) := hf (by rw [e₀,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact i₁)
  obtain ⟨r₁,g₁⟩ := List.mem_iff_getElem?.mp (show (i,prior k t.1 i + 0,c₁) ∈ σ.lines t by rw [hσ]; exact (Piece.state hr hi pos).lines hc₁)
  have s₁' := σ.anchor tag₁ (by rw [a₁]; exact (t₁ _).trans s₁) g₁ s₁
  -- the wait for the row
  have g₀ : ∃ r₀, (σ.lines t)[r₀]? = some (i,prior k t.1 i,Cue.w 2230 .state true 0 0) := List.mem_iff_getElem?.mp (by rw [hσ]; exact (Piece.opening hr hi).lines (by cases seat t == 0 <;> decide))
  obtain ⟨r₀,g₀⟩ := g₀
  obtain ⟨M₀,hM₀,p₀⟩ : ∃ M', M' = M ∧ Tree.Trace M' _ _ _ _ := ⟨_,rfl,p₁⟩
  clear p₁
  cases p₀ with | @cons _ _ x₀ _ _ _ h₀ _ _ p =>
  obtain ⟨M',hM',p'⟩ : ∃ M', M' = M ∧ Tree.Trace M' _ _ _ _ := ⟨_,hM₀,p⟩
  clear p
  cases p' with | @cons _ _ y₀ _ _ _ _ _ _ p =>
  unfold Tree.loadRow at p
  dsimp only at p
  obtain ⟨z₁,_,_,_,rfl,R₁,p⟩ := p.ran
  obtain ⟨z₂,_,_,_,rfl,R₂,p⟩ := p.ran
  obtain ⟨z₃,_,_,_,rfl,R₃,p⟩ := p.ran
  obtain ⟨z₄,_,_,_,rfl,R₄,p⟩ := p.ran
  obtain ⟨z₅,_,_,_,rfl,R₅,p⟩ := p.ran
  obtain ⟨z₆,_,_,_,rfl,R₆,p⟩ := p.ran
  obtain ⟨z₇,_,_,_,rfl,R₇,p⟩ := p.ran
  obtain ⟨z₈,_,_,_,rfl,R₈,-⟩ := p.ran
  have e := e₀
  rw [e₁] at e
  -- the last store of the row comes before that wait
  have last : ys₁.length + 2 + z₁.length + z₂.length + z₃.length + z₄.length + z₅.length + z₆.length + z₇.length + 1 < zs₁.length+u := by
    obtain ⟨x,_,hx,m₈,-⟩ := R₈.acted filled_puts.ok filled_puts.store
    have i₈ : xs₂[ys₁.length + 2 + z₁.length + z₂.length + z₃.length + z₄.length + z₅.length + z₆.length + z₇.length + 1]? = some x := by
      obtain ⟨rest,this⟩ : ∃ rest, xs₂ = (ys₁++[x₀,y₀]++z₁++z₂++z₃++z₄++z₅++z₆++z₇) ++ (z₈ ++ rest) := ⟨_,by rw [e₁]; simp; rfl⟩
      rw [this,List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hx).1; simp; omega)]
      convert hx using 2; simp; omega
    have low : x.m ≤ M+3 := by
      rw [m₈,R₇.count,R₆.count,R₅.count,R₄.count,R₃.count,R₂.count,R₁.count,meets_get,meets_get,meets_get,meets_get]
      have h : ∀ j, GatedDelta.meets (fill j) = 1 := fun _ => rfl
      have h' : GatedDelta.meets ((filled (seat t) i (prior k t.1 i)).take 1) = 0 := rfl
      rw [h,h,h,h']; omega
    have high : M+6 ≤ x₁.m := by rw [m₁]; omega
    by_contra ge
    have : x₁.m ≤ x.m := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt ge) with lt | eq
      · obtain ⟨h1,e1⟩ := List.getElem?_eq_some_iff.mp i₁
        obtain ⟨h2,e2⟩ := List.getElem?_eq_some_iff.mp i₈
        have := List.pairwise_iff_getElem.mp rise _ _ h1 h2 lt
        rwa [e1,e2] at this
      · rw [← eq,i₁] at i₈; cases i₈; exact le_rfl
    omega
  have a₀ := σ.anchor (hf (q := xs₁.length+ys₁.length) (x := x₀) (by rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl)) (by rw [h₀]; rfl) g₀ rfl
  have W {a : Nat} (l₀ : xs₁.length+ys₁.length ≤ a) (l₁ : a ≤ xs₁.length+(zs₁.length+u)) : σ.During t (f a) (prior k t.1 i) 2230 2447 := by
    have := Scene.during (a := f a) (by rw [a₀]; exact g₀) (by rw [s₁']; exact g₁) (mf l₀) (mf l₁)
    rwa [hp₁] at this
  have le₁ : σ.spot t (f (xs₁.length+(zs₁.length+u))) ≤ r₁ := s₁'.le
  have over_ {j v : Nat} {F : Nat → Nat} : ∀ x < 16, over F [(guard (j+1),v)] (word j+x) = F (word j+x) := fun x hx => over_not (by unfold guard word; simp; omega)
  intro m hm
  obtain ⟨j,v,hv,rfl⟩ : ∃ j v, v < 32 ∧ m = 32*j+v := ⟨m/32,m%32,Nat.mod_lt _ (by decide),by omega⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · refine put_ran hf hσ hw (by decide) (fill_puts 0 (by decide)) (xs := xs₁++ys₁++[x₀,y₀]++z₁) (by rw [e]; simp; rfl) R₂ (W (by simp; omega) (by simp; omega)) (fun x hx h hh => ?_) hv
    rw [over_ x hx]
    exact quarter_words K hσ he c hw hi (by decide) mf hf (xs := xs₁++ys₁++[x₀,y₀]) (by rw [e]; simp; rfl) R₁ g₁ (by omega) (by simp; omega) le₁ x hx h hh
  · refine put_ran hf hσ hw (by decide) (fill_puts 1 (by decide)) (xs := xs₁++ys₁++[x₀,y₀]++z₁++z₂++z₃) (by rw [e]; simp; rfl) R₄ (W (by simp; omega) (by simp; omega)) (fun x hx h hh => ?_) hv
    rw [over_ x hx]
    exact quarter_words K hσ he c hw hi (by decide) mf hf (xs := xs₁++ys₁++[x₀,y₀]++z₁++z₂) (by rw [e]; simp; rfl) R₃ g₁ (by omega) (by simp; omega) le₁ x hx h hh
  · refine put_ran hf hσ hw (by decide) (fill_puts 2 (by decide)) (xs := xs₁++ys₁++[x₀,y₀]++z₁++z₂++z₃++z₄++z₅) (by rw [e]; simp; rfl) R₆ (W (by simp; omega) (by simp; omega)) (fun x hx h hh => ?_) hv
    rw [over_ x hx]
    exact quarter_words K hσ he c hw hi (by decide) mf hf (xs := xs₁++ys₁++[x₀,y₀]++z₁++z₂++z₃++z₄) (by rw [e]; simp; rfl) R₅ g₁ (by omega) (by simp; omega) le₁ x hx h hh
  · refine put_ran hf hσ hw (by decide) filled_puts (xs := xs₁++ys₁++[x₀,y₀]++z₁++z₂++z₃++z₄++z₅++z₆++z₇) (by rw [e]; simp; rfl) R₈ (W (by simp; omega) (by simp; omega)) (fun x hx h hh => ?_) hv
    exact quarter_words K hσ he c hw hi (by decide) mf hf (xs := xs₁++ys₁++[x₀,y₀]++z₁++z₂++z₃++z₄++z₅++z₆) (by rw [e]; simp; rfl) R₇ g₁ (by omega) (by simp; omega) le₁ x hx h hh

end State

/-- **The state that a task begins with** is the host's, or zero where its slot is fresh. -/
theorem Scene.Books.loaded_value (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) {b : Fin k.nctas} (hi : i < tasks k b) :
    ∀ e < 128, ∀ j < 128, σ.Kept [.cell b e j] (10000*prior k b i + 2440) (incoming k (seqNo k b i) (headNo k b i) e j) := by
  intro e he' j hj
  have hw : 4 ≤ wp (σ.at_ b (128+e) (by omega)) ∧ wp (σ.at_ b (128+e) (by omega)) < 8 := by unfold wp Scene.at_; dsimp only; omega
  have := State.row_loaded (t := σ.at_ b (128+e) (by omega)) K hσ he c hw hi j hj
  rwa [show State.seat (σ.at_ b (128+e) (by omega)) = e by unfold State.seat Scene.at_; dsimp only; omega] at this

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.loaded_value
