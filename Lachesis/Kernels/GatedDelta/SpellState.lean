import Kernels.GatedDelta.ScriptState
import Kernels.GatedDelta.SpellInverse

/-! # Warps 4 to 7 spell their script -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n : Nat} {M : List Label} {S : List Line}

namespace Tree.Spells
variable {q : Tree} {pc m : Nat}

/-- One touch of the buffers among others that are none. -/
theorem _root_.Lachesis.GatedDelta.Uses.single {u : Use} {r : Rec} {τ : Touch} {A B : List Touch} (e : r.touches = A ++ τ :: B) (offA : ∀ τ ∈ A, τ.Off) (offB : ∀ τ ∈ B, τ.Off)
    (name : u.Names t n τ) (w : τ.write = true) (cells : ∀ l, u.Cells t n l → l ∈ τ.fp) (one : r.unit.length ≤ 1) : Uses t n [u] r where
  named σ h := by
    rw [e] at h
    rcases List.mem_append.mp h with h | h
    · exact .inl (offA σ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨u,.head _,name⟩
      · exact .inl (offB σ h)
  whole v hv _ l hl := by
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨τ,by rw [e]; simp,w,cells l hl⟩
  apart := by
    rw [e]
    refine List.pairwise_append.mpr ⟨List.pairwise_of_forall_mem_list fun a ha _ _ => (offA a ha).apart,List.pairwise_cons.mpr ⟨fun b hb => (offB b hb).apart',List.pairwise_of_forall_mem_list fun a ha _ _ => (offB a ha).apart⟩,fun a ha _ _ => (offA a ha).apart⟩
  one := one

/-- What the allocator does to all columns, by the warp's first lane. -/
def _root_.Lachesis.GatedDelta.region (t : Thread k) (pos : Nat) : Cue := ⟨pos,.none,if ln t = 0 then [{ zone := .state, part := .region, write := true, alloc := true }] else []⟩

theorem region_cells {l : Loc} : l ∈ rectangle t.1 0 128 512 ↔ ({ zone := .state, part := .region, write := true, alloc := true } : Use).Cells t n l := by
  refine mem_rectangle.trans ?_
  simp only [Nat.zero_add]
  exact Iff.rfl

theorem alloc {pos : Nat} (no : ∀ x ∈ M.head?, x = none) (sub : Spells t M.tail S q) : Spells t M ((i,n,region t pos) :: S) (Tree.alloc t pc q) := by
  refine .cue ?_ (fun m u p r e g _ _ => ⟨⟨rfl,trivial⟩,?_⟩) fun _ _ _ => sub
  · refine ⟨.plain (no_mark no) (by rintro _ _ _ _ ⟨⟩ ⟨⟩),?_⟩
    cases M with
    | nil => exact .inl ⟨.inr rfl,rfl⟩
    | cons x M => exact .inr ⟨rfl,x,rfl,fun {_ _ _ _} e => ⟨by rw [e.1]; exact ⟨_,_,meetRecord_sent⟩,fun {_ _ _} _ => says_none no x rfl⟩⟩
  · have e : r = _ := e.1
    subst e
    refine (congrArg (Uses t n (region t pos).uses · Seen) (meetRecord_good g).2).mpr ?_
    unfold region allocTail
    generalize hR : rectangle t.1 0 128 512 = R
    split
    · refine .single (A := Rec.touches ⟨Tree.met t m pc (Nat.pair 512 (adr 560)) false u,[]⟩ ++ [_]) (B := [_,_,_]) (τ := ⟨none,R,none,true,false⟩) (by rw [Rec.touches_append,List.append_assoc]; rfl) ?_ ?_
        ⟨rfl,rfl,rfl,fun _ => rfl,fun l hl => region_cells.mp (by rw [hR]; exact hl)⟩ rfl (fun l hl => by show l ∈ R; rw [← hR]; exact region_cells.mpr hl) (Nat.zero_le _)
      · intro τ hτ
        rcases List.mem_append.mp hτ with hτ | hτ
        · exact met_off τ hτ
        · obtain rfl := List.mem_singleton.mp hτ
          exact fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id
      · intro τ hτ
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · intro l hl
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show l ∈ Lachesis.GatedDelta.handle t.1 from hl)
          rw [List.mem_range] at hj
          rintro ⟨-,h⟩; omega
        · exact fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id
        · exact fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id
    · refine .none ?_ (Nat.zero_le _)
      rw [Rec.touches_append]
      intro τ hτ
      rcases List.mem_append.mp hτ with hτ | hτ
      · exact met_off τ hτ
      · obtain rfl := List.mem_singleton.mp hτ
        exact fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id

theorem relinquish (no : ∀ x ∈ M.head?, x = none) (sub : Spells t M.tail S q) : Spells t M S (Tree.relinquish t pc q) := by
  refine .meet no (fun u v e he => ?_) fun _ _ => sub
  split at he <;> simp at he
  subst he
  exact ⟨by simp,fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id⟩

theorem dealloc {pos : Nat} (no : ∀ x ∈ M.head?, x = none) (sub : Spells t M.tail S q) : Spells t M ((i,n,region t pos) :: S) (Tree.dealloc t pc q) := by
  refine .cue (.of (.plain (no_mark no) (by rintro _ _ _ _ ⟨⟩ ⟨⟩)) (fun u v l o ins hm => by split at hm <;> simp at hm) fun x hx s => says_none no x hx) (fun m u p r e g _ _ => ⟨⟨rfl,trivial⟩,?_⟩) fun _ _ _ => sub
  have e : r = _ := e
  subst e
  refine (congrArg (Uses t n (region t pos).uses · Seen) (meetRecord_good g).2).mpr ?_
  unfold region
  generalize hR : rectangle t.1 0 128 512 = R
  split
  · refine .single (A := Rec.touches ⟨Tree.met t m pc (Nat.pair 512 0) false u,[]⟩ ++ [_]) (B := []) (τ := ⟨none,R,none,true,false⟩) (by rw [Rec.touches_append,List.append_assoc]; rfl) ?_ (by simp)
      ⟨rfl,rfl,rfl,fun _ => rfl,fun l hl => region_cells.mp (by rw [hR]; exact hl)⟩ rfl (fun l hl => by show l ∈ R; rw [← hR]; exact region_cells.mpr hl) (Nat.zero_le _)
    intro τ hτ
    rcases List.mem_append.mp hτ with hτ | hτ
    · exact met_off τ hτ
    · obtain rfl := List.mem_singleton.mp hτ
      exact fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id
  · refine .none ?_ (Nat.zero_le _)
    rw [List.append_nil]
    exact met_off

theorem regs (no : ∀ x ∈ M.head?, x = none) (sub : Spells t M.tail S q) : Spells t M S (Tree.regs t pc q) := by
  refine .meet no (fun u v e he => ?_) fun _ _ => sub
  obtain rfl : e = _ := by simpa using he
  exact ⟨by simp,fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id⟩
end Tree.Spells

namespace State
open Cue

set_option maxRecDepth 100000 in
theorem seats (hw : 4 ≤ wp t ∧ wp t < 8) : seat t = t.2.val - 128 ∧ seat t = Seat.of t .row ∧ 128 + seat t = Seat.of t .gate ∧ seat t/32 = Seat.of t .warp ∧ seat t < 128 ∧ 128 ≤ t.2.val ∧ t.2.val < 256 := by
  obtain ⟨a,-,-,b⟩ := seat_warp hw
  have e : t.2.val = 32*wp t + ln t := (Nat.div_add_mod _ _).symm
  have l : ln t < 32 := Nat.mod_lt _ (by decide)
  have key : ∀ s v w u : Nat, s < 128 → v = 128+s → v = 32*w+u → u < 32 → 4 ≤ w ∧ w < 8 → s = v-128 ∧ s = 32*w+u-128 ∧ 128+s = 32*w+u ∧ s/32 = w-4 ∧ s < 128 ∧ 128 ≤ v ∧ v < 256 := by
    intros; omega
  exact key (seat t) _ _ _ a b e l hw

theorem prod_in {j z : Nat} {c : Option Cue} {pc : Nat} {ds : List Nat} (hz : 4*j + z*ds.length ≤ 256) (e : c = some (Cue.any pc 0 .prod)) :
    Cued t i n pc c (.ld z (prod n j) ds) :=
  Cued.any (j := 0) e (by simp) (.head _) rfl (by simp only [prod,Zone.base,Zone.size,Zone.depth,Zone.place]; omega) (by simp only [prod,Zone.base,Zone.size,Zone.depth,Zone.place]; omega)

theorem gate_in {j : Nat} {c : Option Cue} {pc : Nat} {ds : List Nat} (hz : 4*j + 4*ds.length ≤ 256) (e : c = some (Cue.any pc 0 .gate)) :
    Cued t i n pc c (.ld 4 (Inverse.gate n j) ds) :=
  Cued.any (j := 0) e (by simp) (.head _) rfl (by simp only [Inverse.gate,Zone.base,Zone.size,Zone.depth,Zone.place]; omega) (by simp only [Inverse.gate,Zone.base,Zone.size,Zone.depth,Zone.place]; omega)

def part1 (p i n : Nat) := enter p i n ++ rounded p i n ++ decays p i n ++ values p i n ++ residual p i n
def part2 (p i n : Nat) := corrected p i n ++ room p i n ++ stored p i n

macro "fine_state" hw:term : tactic => `(tactic| first
  | exact trivial
  | exact Cued.take (j := 0) rfl
  | exact Cued.give (j := 0) rfl (seats $hw).2.1
  | exact Cued.give (j := 0) rfl (seats $hw).2.2.1
  | exact Cued.fence rfl
  | exact Cued.warp rfl
  | exact Cued.join rfl
  | exact Cued.tcLd rfl
  | exact Cued.tcSt rfl (by decide)
  | exact prod_in (by simp only [List.length_cons,List.length_nil]; omega) rfl
  | exact gate_in (by simp only [List.length_cons,List.length_nil]; omega) rfl)

set_option maxRecDepth 100000 in
theorem fines1 (hw : 4 ≤ wp t ∧ wp t < 8) : Cueds t i n (noted blockA) (part1 (seat t) i n) := by
  obtain ⟨e,-,-,-,lt,ge⟩ := seats hw
  have fit := fits (n := n) ge
  refine .append (.append (.append (.append ?_ ?_) ?_) ?_) ?_
  all_goals
    repeat' first
      | exact trivial
      | refine And.intro (by fine_state hw) ?_
      | refine And.intro (Cued.ldm rfl ((own_op ge.1).trans (by rw [← e]; rfl)) (fit _ (by decide))) ?_

set_option maxRecDepth 100000 in
theorem fines2 (hw : 4 ≤ wp t ∧ wp t < 8) : Cueds t i n (noted blockB) (part2 (seat t) i n) := by
  obtain ⟨e,-,-,-,lt,ge⟩ := seats hw
  have fit := fits (n := n) ge
  have clear := clears (n := n) ge
  refine .append (.append ?_ ?_) ?_
  all_goals
    repeat' first
      | exact trivial
      | refine And.intro (by fine_state hw) ?_
      | refine And.intro (Cued.stm rfl ((own_op ge.1).trans (by rw [← e]; rfl)) (fit _ (by decide)) (clear _ (by decide))) ?_

def lab (i n : Nat) : List Label := labels i n (part1 0 0 0) ++ labels i n (part2 0 0 0)

set_option maxRecDepth 100000 in
/-- **A chunk.** -/
theorem spell (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) {K : (Nat → Nat) → Tree} (sub : ∀ F, Tree.Spells t M S (K F)) :
    ∀ F, Tree.Spells t (lab i n ++ M) ((block (ln t == 0)).map (fun c => (i,n,c)) ++ S) (Tree.acts (env k d t) t (chunk (seat t) i n) F K) := by
  intro F
  rw [show chunk (seat t) i n = part1 (seat t) i n ++ (returned (seat t) i n ++ part2 (seat t) i n) by simp only [chunk,part1,part2,List.append_assoc],Tree.acts_append,
    block,List.map_append,List.map_append,List.append_assoc,List.append_assoc,lab,List.append_assoc]
  refine Tree.Spells.list h (fines1 hw) (by rfl) (cues_eq (P := blockA.map Cue.pos) (Q := blockA.map Cue.pos) rfl rfl (by decide +kernel)) (fun F => ?_) F
  rw [Tree.acts_append]
  have rest := fun F => Tree.Spells.list h (fines2 (i := i) (n := n) hw) (by rfl) (cues_eq (P := blockB.map Cue.pos) (Q := blockB.map Cue.pos) rfl rfl (by decide +kernel)) sub F
  have e : seat t % 32 = ln t := by have := seat_warp hw; omega
  refine Tree.Spells.list h (L := []) (note := noted (leads (ln t == 0))) ?_ ?_ ?_ rest F
  all_goals by_cases z : ln t = 0
  · rw [returned,e,z]; exact ⟨Cued.fence rfl,Cued.give (j := 0) rfl (seats hw).2.2.2.1,trivial⟩
  · rw [returned,e,ite_eq_right z]; exact trivial
  · rw [returned,e,z]; rfl
  · rw [returned,e,ite_eq_right z]; rfl
  · rw [returned,e,z]; rfl
  · rw [returned,e,ite_eq_right z,show (ln t == 0) = false from beq_false_of_ne z]; rfl

theorem ticks {start j : Nat} (hw : 4 ≤ wp t ∧ wp t < 8) : ((block (ln t == 0)).map fun c => (i,start+j,c)).filterMap (Line.tick t) = (Protocol.state (32*wp t + ln t - 128) j).map fun x => x.op i start := by
  have l : ln t < 32 := Nat.mod_lt _ (by decide)
  have e : (32*wp t + ln t - 128) % 32 = ln t := by omega
  have g : 128 + (32*wp t + ln t - 128) = 32*wp t + ln t := by omega
  have w : (32*wp t + ln t - 128) / 32 = wp t - 4 := by omega
  rw [Protocol.state,e,g,w]
  dsimp only
  by_cases z : ln t = 0
  · rw [ite_eq_left z,show (ln t == 0) = true from beq_iff_eq.mpr z]; rfl
  · rw [ite_eq_right z,show (ln t == 0) = false from beq_false_of_ne z]; rfl

/-! ## The tasks -/

variable {hd slot a : Nat} {K : (Nat → Nat) → Tree}

theorem pairs_off {p j x : Nat} : ∀ l ∈ (pairs k slot hd p j x).flatten, ¬Seen l := fun l hl => by
  obtain ⟨_,h,hl⟩ := List.mem_flatten.mp hl
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  exact Tree.Spells.data_gl l (by simpa using hl)

theorem loads (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) {fresh : Bool} (sub : ∀ F, Tree.Spells t M S (K F)) :
    ∀ F, Tree.Spells t (List.replicate 6 none ++ M) (((opening (seat t == 0)).drop 2).map (fun c => (i,n,c)) ++ S) (Tree.loadRow d t slot hd fresh i n F K) := by
  intro F
  unfold Tree.loadRow
  have get (j : Nat) {M : List Label} {S : List Line} {K : (Nat → Nat) → Tree} (sub : ∀ F, Tree.Spells t M S (K F)) (F : Nat → Nat) :
      Tree.Spells t M S (Tree.acts (env k d t) t (zeros j ++ if fresh then [] else reads k slot hd (seat t) j) F K) := by
    have fine : Cueds t i n (fun _ => none) (zeros j ++ if fresh then [] else reads k slot hd (seat t) j) := by
      cases fresh
      · exact ⟨pairs_off,pairs_off,pairs_off,pairs_off,trivial⟩
      · exact trivial
    exact Tree.Spells.list h (L := []) (B := []) fine (by cases fresh <;> rfl) (by cases fresh <;> rfl) sub F
  have put (j : Nat) (hj : j < 3) {M : List Label} {S : List Line} {K : (Nat → Nat) → Tree} (sub : ∀ F, Tree.Spells t M S (K F)) (F : Nat → Nat) :
      Tree.Spells t (none :: M) ((i,n,Cue.ts (2300+40*j) 0 .state .s32x32b 32 0 0 (32*j)) :: S) (Tree.acts (env k d t) t (fill j) F K) :=
    Tree.Spells.list h (t := t) (i := i) (n := n) (as := fill j) (note := fun _ => some (Cue.ts (2300+40*j) 0 .state .s32x32b 32 0 0 (32*j))) (L := [none]) (B := [Cue.ts (2300+40*j) 0 .state .s32x32b 32 0 0 (32*j)])
      ⟨Cued.tcSt rfl (by decide),trivial⟩ rfl rfl sub F
  refine get 0 (fun F => put 0 (by decide) (fun F => get 1 (fun F => put 1 (by decide) (fun F => get 2 (fun F => put 2 (by decide) (fun F => get 3 (fun F => ?_) F) _) F) _) F) _) F
  refine Tree.Spells.list h (note := noted (opening (seat t == 0))) (L := [none,none,none]) (B := (opening (seat t == 0)).drop 5) ?_ ?_ ?_ sub F
  all_goals by_cases z : seat t = 0
  · rw [filled,ite_eq_left z,z]; exact ⟨Cued.tcSt rfl (by decide),Cued.join rfl,Cued.bar rfl,Cued.give (j := 0) rfl rfl,trivial⟩
  · rw [filled,ite_eq_right z,show (seat t == 0) = false from beq_false_of_ne z]; exact ⟨Cued.tcSt rfl (by decide),Cued.join rfl,Cued.bar rfl,trivial⟩
  · rw [filled,ite_eq_left z]; rfl
  · rw [filled,ite_eq_right z]; rfl
  · rw [filled,ite_eq_left z,z]; rfl
  · rw [filled,ite_eq_right z,show (seat t == 0) = false from beq_false_of_ne z]; rfl

theorem saves (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) {x : Nat} (sub : ∀ F, Tree.Spells t M S (K F)) :
    ∀ F, Tree.Spells t (List.replicate 5 none ++ M) ((closing.drop 2).map (fun c => (i,n,c)) ++ S) (Tree.saveRow d t slot hd x i n F K) := by
  intro F
  unfold Tree.saveRow
  have put (j : Nat) {M : List Label} {S : List Line} {K : (Nat → Nat) → Tree} (sub : ∀ F, Tree.Spells t M S (K F)) (F : Nat → Nat) :
      Tree.Spells t M S (Tree.acts (env k d t) t (writes k slot hd (seat t) j) F K) :=
    Tree.Spells.list h (t := t) (i := i) (n := n) (as := writes k slot hd (seat t) j) (note := fun _ => none) (L := []) (B := []) ⟨pairs_off,pairs_off,pairs_off,pairs_off,trivial⟩ rfl rfl sub F
  have get (j : Nat) {pos : Nat} {M : List Label} {S : List Line} {K : (Nat → Nat) → Tree} (sub : ∀ F, Tree.Spells t M S (K F)) (F : Nat → Nat) :
      Tree.Spells t (none :: M) ((i,n,Cue.tl pos 0 .state .s32x32b 32 0 0 (32*j)) :: S) (Tree.acts (env k d t) t (empty j) F K) :=
    Tree.Spells.list h (t := t) (i := i) (n := n) (as := empty j) (note := fun _ => some (Cue.tl pos 0 .state .s32x32b 32 0 0 (32*j))) (L := [none]) (B := [Cue.tl pos 0 .state .s32x32b 32 0 0 (32*j)]) ⟨Cued.tcLd rfl,trivial⟩ rfl rfl sub F
  refine get 0 (fun F => put 0 (fun F => get 1 (fun F => put 1 (fun F => get 2 (fun F => put 2 (fun F => get 3 (fun F => put 3 (fun F => ?_) F) F) F) F) F) F) _) F
  exact Tree.Spells.list h (t := t) (i := i) (n := n) (as := emptied (seat t) i n) (note := fun pc => noted closing (pc-3700)) (L := [none]) (B := closing.drop 6)
    ⟨Cued.join rfl,Cued.fence rfl,Cued.give (j := 0) rfl (seats hw).2.1,trivial⟩ rfl rfl sub F

/-- The lines of a task. -/
def taskLines (t : Thread k) (i : Nat) : List Line :=
  (opening (seat t == 0)).map (fun c => (i,prior k t.1 i,c)) ++ (List.range (chunks k t.1 i)).flatMap (fun a => (block (ln t == 0)).map fun c => (i,prior k t.1 i + a,c)) ++
    closing.map fun c => (i,prior k t.1 i + chunks k t.1 i,c)
def taskSaid (k : KLaunch) (c i : Nat) : List Label := List.replicate 6 none ++ (List.range (chunks k c i)).flatMap (fun a => lab i (prior k c i + a)) ++ List.replicate 5 none

/-- The first warp obtains the Tensor Memory before all wait for it, and gives it back when all are done. -/
def front (t : Thread k) : List Line := (if wp t = 4 then [(0,0,region t 0)] else []) ++ [(0,0,⟨1,.bar .alloc,[]⟩)]
def ending (t : Thread k) : List Cue := ⟨3700,.bar .finish,[]⟩ :: (if wp t = 4 then [region t 3701] else []) ++ [w 3880 .output true 0 0, w 3890 .output true 1 0]

def script (t : Thread k) : List Line := front t ++ ((List.range (tasks k t.1)).flatMap (taskLines t) ++ (ending t).map fun c => (tasks k t.1,prior k t.1 (tasks k t.1),c))
/-- What is named at the meetings. The block's first warp has one more before the first task, for the allocator. -/
def said (k : KLaunch) (c w : Nat) : List Label :=
  (if w = 4 then [none,none,none] else [none,none]) ++ ((List.range (tasks k c)).flatMap (taskSaid k c) ++ if w = 4 then [none,none,none] else [none])

theorem spell_task (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) {q : Tree} (sub : Tree.Spells t M S q) :
    Tree.Spells t (taskSaid k t.1 i ++ M) (taskLines t i ++ S) (body d t i q) := by
  unfold body taskSaid taskLines
  simp only [List.append_assoc]
  refine .bounds (.fixed Tree.Spells.data_gl (.wait (pos := 2230) (j := 0) (.fence (pos := 2231) ?_)))
  refine loads h hw (fun F => ?_) _
  refine .loop (fun a _ q M S sub => spell h hw (fun _ => sub) _) ?_
  refine .fixed Tree.Spells.data_gl (.wait (pos := 50) (j := 0) (.fence (pos := 51) ?_))
  exact saves h hw (fun _ => sub) _

theorem spells (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) : Tree.Spells t (said k t.1 (wp t)) (script t) (tree d t) := by
  have no {M : List Label} : ∀ x ∈ (none :: M : List Label).head?, x = none := by rintro _ ⟨⟩; rfl
  have silent {as : List Code} {M : List Label} {S : List Line} {F : Nat → Nat} {K : (Nat → Nat) → Tree} (e : Cueds t 0 0 (fun _ => none) as) (e1 : labels 0 0 as = []) (e2 : cues (fun _ => none) as = [])
      (sub : ∀ F, Tree.Spells t M S (K F)) : Tree.Spells t M S (Tree.acts (env k d t) t as F K) := Tree.Spells.list h (L := []) (B := []) e e1 e2 sub F
  have quit : Tree.Spells t [] (([w 3880 .output true 0 0, w 3890 .output true 1 0] : List Cue).map fun c => (tasks k t.1,prior k t.1 (tasks k t.1),c)) (Loader.returned t.1 .output (prior k t.1 (tasks k t.1)) <| Loader.returned t.1 .output (prior k t.1 (tasks k t.1) + 1) Tree.quit) :=
    .wait (pos := 3880) (j := 0) (.wait (pos := 3890) (j := 1) .quit)
  have fin : Tree.Spells t (if wp t = 4 then [none,none,none] else [none]) ((ending t).map fun c => (tasks k t.1,prior k t.1 (tasks k t.1),c)) (finish t) := by
    unfold finish ending
    split
    · exact .bars no (.relinquish no (.dealloc no quit))
    · exact .bars no quit
  have all := Tree.Spells.loop (t := t) (N := tasks k t.1) (f := body d t) (lab := taskSaid k t.1) (ln := taskLines t) (fun i _ q M S sub => spell_task h hw sub) fin
  unfold tree setup said script front
  dsimp only
  split
  · next e => rw [e] at all; exact .regs no (.alloc no (.parameter (.bars no (.handle (.parameter (silent trivial rfl rfl fun _ => silent trivial rfl rfl fun _ => all))))))
  · next e => rw [ite_eq_right e] at all; exact .regs no (.parameter (.bars no (.handle (.parameter (silent trivial rfl rfl fun _ => silent trivial rfl rfl fun _ => all)))))

end State
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.spells
