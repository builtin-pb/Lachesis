import Kernels.GatedDelta.HeapSends
import Kernels.GatedDelta.StatePath
import Kernels.GatedDelta.NumRan
import Kernels.GatedDelta.TruthTame

/-! # The rows that warps 4 to 7 save

Each thread stores the 16 groups of its row in each task of its block, and nothing else of its own is a write of the
host's memory. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The thread itself writes no byte of the host's. -/
def Action.Mute (a : Action) : Prop := ∀ ⦃m u p r⦄, a.effect m u p r → ∀ A, .acc A ∈ r.own.flatten → A.op.writes = true → ∀ l ∈ A.fp, ∀ n o, l ≠ .heap n o

namespace State

/-- The action stores the group `g`, four pairs of numbers, of the thread's row in the task `i`. -/
def Stores (d : KDecoded) (t : Thread k) (i g : Nat) (a : Action) : Prop := i < tasks k t.1 ∧ g < 16 ∧ ∃ pc F rs, rs.length = 4 ∧
  a = (Op.gst 8 (pairs k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) (g/4) (g%4)) rs).action (env k d t) t pc F

/-- The tree stores the groups `S`, in order. -/
inductive Saves (d : KDecoded) (t : Thread k) : List (Nat × Nat) → Tree → Prop
  | done : Saves d t [] .done
  | other {S : List (Nat × Nat)} {a : Action} {next : Told → Pick → Tree} (mute : a.Mute) (sub : ∀ u p, Saves d t S (next u p)) : Saves d t S (.ask a next)
  | store {i g : Nat} {S : List (Nat × Nat)} {a : Action} {next : Told → Pick → Tree} (is : Stores d t i g a) (sub : ∀ u p, Saves d t S (next u p)) : Saves d t ((i,g)::S) (.ask a next)

/-- The items `ts` that store are labelled by their groups, which are those of `S`, one item for each. -/
structure Labels (d : KDecoded) (t : Thread k) (S : List (Nat × Nat)) (ts : List (Option Tree.Item)) (lab : Nat → Option (Nat × Nat)) : Prop where
  every : ∀ s ∈ S, ∃ a, lab a = some s
  one : ∀ {a a' s}, lab a = some s → lab a' = some s → a = a'
  stores : ∀ {a s}, lab a = some s → s ∈ S ∧ ∃ x : Tree.Item, ts[a]? = some (some x) ∧ Stores d t s.1 s.2 x.act
  mute : ∀ {a : Nat} {x : Tree.Item}, ts[a]? = some (some x) → lab a = none → x.act.Mute

theorem Labels.cons {S : List (Nat × Nat)} {ts : List (Option Tree.Item)} {lab : Nat → Option (Nat × Nat)} (h : Labels d t S ts lab) {tg : Option Tree.Item} (z : Option (Nat × Nat)) (new : ∀ s, z = some s → s ∉ S)
    (is : ∀ s, z = some s → ∃ y, tg = some y ∧ Stores d t s.1 s.2 y.act) (no : ∀ y, tg = some y → z = none → y.act.Mute) : Labels d t (z.toList ++ S) (tg::ts) fun a => a.casesOn z lab := by
  constructor
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact ⟨0,by simpa using hs⟩
    · obtain ⟨a,h⟩ := h.every s hs; exact ⟨a+1,h⟩
  · rintro (_|a) (_|a') s e e'
    · rfl
    · exact (new s e (h.stores e').1).elim
    · exact (new s e' (h.stores e).1).elim
    · rw [h.one e e']
  · rintro (_|a) s e
    · obtain ⟨y,rfl,h⟩ := is s e; exact ⟨by simp [show z = some s from e],y,rfl,h⟩
    · exact ⟨List.mem_append_right _ (h.stores e).1,(h.stores e).2⟩
  · rintro (_|a) y e
    · exact no y (Option.some.inj e)
    · exact h.mute e

namespace Saves
variable {S : List (Nat × Nat)} {q q' : Tree}

/-- The groups that a path stores, an item for each. -/
theorem along {e : Env Nat Loc} {m n : Nat} {rs : List Rec} {ts : List (Option Tree.Item)} (p : (Tree.plan e).Path m q rs ts n q') : ∀ {S}, S.Nodup → Saves d t S q →
    ∃ S₁ S₂ lab, S = S₁ ++ S₂ ∧ Saves d t S₂ q' ∧ Labels d t S₁ ts lab := by
  induction p with
  | nil => exact fun _ h => ⟨[],_,fun _ => none,rfl,h,by constructor <;> simp⟩
  | skip h _ _ => exact h.elim
  | @does m q r tg _ _ rs ts _ _ h _ ih =>
    intro S nd sp
    cases tg with
    | none =>
      obtain ⟨-,rfl,rfl⟩ := h
      obtain ⟨S₁,S₂,lab,e,s,h⟩ := ih nd sp
      exact ⟨S₁,S₂,_,e,s,h.cons none nofun nofun nofun⟩
    | some x0 =>
      obtain ⟨a,next,rfl,⟨rfl,rfl,rfl,eff⟩,good,rfl,rfl⟩ := h
      generalize hq : Tree.ask x0.act next = q0 at sp
      cases sp with
      | done => cases hq
      | other mute sub =>
        cases hq
        obtain ⟨S₁,S₂,lab,e,s,h⟩ := ih nd (sub _ _)
        exact ⟨S₁,S₂,_,e,s,h.cons none nofun nofun fun y h _ => by cases h; exact mute⟩
      | @store i g S _ _ is sub =>
        cases hq
        obtain ⟨S₁,S₂,lab,e,s,h⟩ := ih (List.nodup_cons.mp nd).2 (sub _ _)
        exact ⟨_::S₁,S₂,_,by rw [e]; rfl,s,h.cons (some (i,g)) (fun s h => by cases h; intro h; exact (List.nodup_cons.mp nd).1 (e ▸ List.mem_append_left _ h)) (fun s h => by cases h; exact ⟨_,rfl,is⟩) nofun⟩

/-! ## The actions -/

theorem quick {effect : Nat → Told → Pick → Rec → Prop} {tick : Option MbOp} {check : Told → Pick → Prop} {c : Nat} {next : Told → Pick → Tree}
    (h : ∀ ⦃m u p r⦄, effect m u p r → ∀ A, .acc A ∈ r.own.flatten → A.op.writes = true → ∀ l ∈ A.fp, ∀ n o, l ≠ .heap n o) (sub : ∀ u p, Saves d t S (next u p)) : Saves d t S (.ask ⟨tick,effect,check,c⟩ next) :=
  .other h sub

theorem mute_meeting {pc arg : Nat} {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool} {check : Told → Pick → Prop}
    (h : ∀ u v A, .acc A ∈ (tail u v).flatten → A.op.writes = true → ∀ l ∈ A.fp, ∀ n o, l ≠ .heap n o) : (Tree.meeting t pc arg ord ok tail present check).Mute := by
  intro m u p r e A hA hw l hl n o
  rw [show r = _ from e] at hA
  unfold Tree.meetRecord at hA
  have met : .acc A ∈ (Tree.met t m pc arg ord u ++ tail u p).flatten → l ≠ .heap n o := by
    intro hA
    rw [List.flatten_append,List.mem_append] at hA
    rcases hA with hA | hA
    · simp only [Tree.met,List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,false_or,Ev.acc.injEq] at hA
      rcases hA with rfl | rfl <;> (rw [List.mem_singleton.mp hl]; exact nofun)
    · exact h u p A hA hw l hl n o
  split at hA
  · dsimp only at hA
    split at hA
    · exact met hA
    · simp only [StepOut.fail,List.flatten_append,List.flatten_cons,List.flatten_nil,List.mem_append,List.mem_cons,List.not_mem_nil,reduceCtorEq,or_false] at hA
      exact met (by simpa using hA)
  · simp at hA

theorem mute_reads {ls : List (List Loc)} {check : Told → Pick → Prop} : (Tree.read ls check).Mute := by
  intro m u p r e A hA hw
  rw [show r = _ from e] at hA
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at hA
  obtain ⟨_,-,h⟩ := hA
  cases h; cases hw

theorem reads {ls : List (List Loc)} {check : Told → Pick → Prop} {next : Told → Pick → Tree} (sub : ∀ u p, Saves d t S (next u p)) : Saves d t S (.ask (Tree.read ls check) next) := .other mute_reads sub

theorem record {w : Option MbOp} {g : Told → Rec} (h : ∀ u A, .acc A ∈ (g u).own.flatten → A.op.writes = true → ∀ l ∈ A.fp, ∀ n o, l ≠ .heap n o) (sub : Saves d t S q) : Saves d t S (Tree.record w g q) :=
  .other (fun {_ _ _ r} e => by rw [show r = _ from e]; exact h _) fun _ _ => sub



theorem mute_transfer {pc a : Nat} {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)} {check : Told → Pick → Prop} : (Tree.transfer t pc a op accesses check).Mute := by
  intro m u p r e A hA
  rw [show r = _ from e] at hA
  exact mute_meeting (t := t) (pc := pc) (arg := a) (ord := false) (ok := ArgOk a) (tail := fun _ _ => []) (present := fun _ _ => true) (check := fun _ _ => True) (by simp) (p := p) rfl A (by simpa using hA)

/-- Every action of a list but a store to the host's memory. -/
theorem mute (o : Op) (no : ∀ w ls rs, o ≠ .gst w ls rs) {pc : Nat} {F : Nat → Nat} : (o.action (env k d t) t pc F).Mute := by
  have rec_ {w : Option MbOp} {g : Told → Rec} (h : ∀ u A, .acc A ∈ (g u).own.flatten → A.op.writes = true → ∀ l ∈ A.fp, ∀ n o, l ≠ .heap n o) : (⟨w,fun _ u _ r => r = g u,fun _ _ => True,0⟩ : Action).Mute :=
    fun _ _ _ r e => by rw [show r = _ from e]; exact h _
  have cell {c : Nat} {l : Loc} (hl : l ∈ [Loc.alloc c 1]) : ∀ n o, l ≠ .heap n o := by rw [List.mem_singleton.mp hl]; exact nofun
  have rows {l : Loc} (hl : l ∈ rectangle t.1 0 128 512) : ∀ n o, l ≠ .heap n o := by
    unfold rectangle at hl
    simp only [List.mem_flatMap,List.mem_map] at hl
    obtain ⟨_,-,_,-,rfl⟩ := hl; exact nofun
  have matrix {a n : Nat} {tr : Bool} {access : Told → List (List Loc) → List (Ev Loc)} {check : Told → Pick → Prop} (h : ∀ u ls A, .acc A ∈ access u ls → A.op.writes = true → A.fp ∈ ls) : (Tree.matrix (env k d t) t pc a tr n access check).Mute := by
    apply mute_meeting; intro u v A hA hw l hl
    obtain ⟨_,hx,hA⟩ := List.mem_flatten.mp hA
    obtain ⟨ls,hc,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hx)
    have hf := h u ls A hA hw
    rw [Env.matrixCells,Rename.flatMapM_eq] at hc
    obtain ⟨xs,hm,rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨ys,hy,hf⟩ := List.mem_flatten.1 hf
    obtain ⟨m,-,hy⟩ := mapM_mem hm _ hy
    obtain ⟨j,-,hf⟩ := mapM_mem hy _ hf
    split at hf; split at hf
    · obtain ⟨o,-,hf⟩ := Option.bind_eq_some_iff.1 hf
      exact fun _ _ e => bytes_near rfl hf l hl (by rw [e]; rfl)
    · cases hf
  cases o
  case gst => exact (no _ _ _ rfl).elim
  all_goals simp only [Op.action,Tree.op,Tree.fixed,Tree.store,Tree.record,Tree.wait,Tree.arrive,Tree.fence,Tree.bar,Tree.barWarp,Tree.tcWait,Tree.regs,Tree.alloc,Tree.relinquish,Tree.dealloc,Tree.tcStore,Tree.matrixStore]
  case ld | gld | fixed => exact mute_reads
  case st =>
    refine rec_ fun u A hA _ l hl => ?_
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at hA
    obtain ⟨⟨fp,v⟩,hm,h⟩ := hA
    cases h
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp (List.of_mem_zip hm).1
    obtain ⟨j,-,rfl⟩ := List.mem_map.mp hl
    exact nofun
  case wait =>
    refine rec_ fun u A hA hw => ?_
    simp at hA; rcases hA with rfl | rfl <;> cases hw
  case arrive =>
    refine rec_ fun u A hA hw l hl => ?_
    simp at hA; subst hA
    obtain ⟨j,-,rfl⟩ := List.mem_map.mp hl
    exact nofun
  case fence => exact rec_ fun u A hA => by simp at hA
  case bar =>
    apply mute_meeting; intro u v A hA hw l hl
    simp only [barEvs,ite_true,List.cons_append,List.nil_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at hA
    rcases hA with rfl | rfl <;> (rw [List.mem_singleton.mp hl]; exact nofun)
  case barWarp | dot | shfl | tcWait => apply mute_meeting; intro u v A hA; simp at hA
  case regs =>
    apply mute_meeting; intro u v A hA hw l hl
    simp at hA; subst hA
    rw [List.mem_singleton.mp hl]; exact nofun
  case alloc =>
    intro m u v r e
    refine mute_meeting (t := t) (pc := pc) (arg := Nat.pair 512 (adr 560)) (ord := false) (ok := ArgOk (Nat.pair 512 (adr 560))) (tail := fun u v => Tree.allocTail t m u v (rectangle t.1 0 128 512)) (present := fun _ _ => true) (check := fun _ _ => True) (fun u v A hA hw l hl => ?_) (p := v) e.1
    unfold Tree.allocTail at hA
    split at hA
    · simp only [List.cons_append,List.nil_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at hA
      rcases hA with rfl | h | rfl | rfl | rfl
      · exact cell hl
      · rw [h] at hl; dsimp only at hl; exact rows hl
      · obtain ⟨_,-,rfl⟩ := List.mem_map.mp hl; exact nofun
      · rw [List.mem_singleton.mp hl]; exact nofun
      · cases hw
    · simp at hA; subst hA; cases hw
  case relinquish =>
    apply mute_meeting; intro u v A hA hw l hl
    split at hA
    · simp at hA; subst hA; exact cell hl
    · simp at hA
  case dealloc =>
    apply mute_meeting; intro u v A hA hw l hl
    split at hA
    · simp at hA
      rcases hA with rfl | h
      · exact cell hl
      · rw [h] at hl; dsimp only at hl; exact rows hl
    · simp at hA
  case tcLd | tcSt => exact mute_transfer
  case ldm => exact matrix fun u ls A hA hw => by obtain ⟨_,-,h⟩ := List.mem_map.mp hA; cases h; cases hw
  case stm => exact matrix fun u ls A hA hw => by obtain ⟨_,hm,h⟩ := List.mem_map.mp hA; cases h; exact (List.of_mem_zip hm).1

/-- Lists of actions of which none stores to the host's memory. -/
def calm (as : List Code) : Bool := as.all fun | .op _ (.gst ..) => false | _ => true

theorem acts {as : List Code} (ok : calm as = true) {K : (Nat → Nat) → Tree} (sub : ∀ F, Saves d t S (K F)) : ∀ F, Saves d t S (Tree.acts (env k d t) t as F K) := by
  induction as with
  | nil => exact sub
  | cons a as ih =>
    simp only [calm,List.all_cons,Bool.and_eq_true] at ok
    intro F
    cases a with
    | run ps drop => exact quick (fun _ _ _ r e A hA => by rw [e.1] at hA; simp at hA) fun _ _ => ih ok.2 _
    | op pc o =>
      rw [Tree.acts,o.tree]
      exact .other (mute o fun w ls rs e => by subst e; exact absurd ok.1 Bool.false_ne_true) fun _ _ => ih ok.2 _

/-- A quarter of the row. -/
theorem quarter {i j : Nat} (hi : i < tasks k t.1) (hj : j < 4) {K : (Nat → Nat) → Tree} (sub : ∀ F, Saves d t S (K F)) :
    ∀ F, Saves d t ((List.range 4).map (fun g => (i,4*j+g)) ++ S) (Tree.acts (env k d t) t (writes k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j) F K) := by
  intro F
  have is {g : Nat} (hg : g < 4) {pc : Nat} {F : Nat → Nat} {rs : List Nat} (hr : rs.length = 4) : Stores d t i (4*j+g) ((Op.gst 8 (pairs k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j g) rs).action (env k d t) t pc F) :=
    ⟨hi,by omega,pc,F,rs,hr,by rw [show (4*j+g)/4 = j by omega,show (4*j+g)%4 = g by omega]⟩
  unfold writes
  simp only [show List.range 4 = [0,1,2,3] from rfl,List.map_cons,List.map_nil,List.cons_append,List.nil_append,Tree.acts]
  rw [Op.tree]; refine .store (is (by decide) rfl) fun _ _ => ?_
  rw [Op.tree]; refine .store (is (by decide) rfl) fun _ _ => ?_
  rw [Op.tree]; refine .store (is (by decide) rfl) fun _ _ => ?_
  rw [Op.tree]; exact .store (is (by decide) rfl) fun _ _ => sub _

theorem calm_chunk {p i n : Nat} : calm (chunk p i n) = true := by
  have r : calm (returned p i n) = true := by unfold returned; split <;> rfl
  unfold chunk calm at *
  simp only [List.all_append,r]
  rfl

theorem soft {w : Option MbOp} {g : Told → Rec} (h : ∀ u A, .acc A ∈ (g u).own.flatten → A.op.writes = false) (sub : Saves d t S q) : Saves d t S (Tree.record w g q) :=
  record (fun u A hA hw => by rw [h u A hA] at hw; cases hw) sub

theorem waits {x : MbWord} {m : Nat} (sub : Saves d t S q) : Saves d t S (Tree.wait t.1 x m q) := soft (fun u A hA => by simp at hA; rcases hA with rfl | rfl <;> rfl) sub

theorem fences {x : Fence} (sub : Saves d t S q) : Saves d t S (Tree.fence x q) := soft (fun u A hA => by simp at hA) sub

theorem op {o : Op} (no : ∀ w ls rs, o ≠ .gst w ls rs) {pc : Nat} (sub : Saves d t S q) : Saves d t S (Tree.op (env k d t) t pc (fun _ => 0) (fun _ => q) o) := by
  rw [o.tree]; exact .other (mute o no) fun _ _ => sub

/-- **A thread stores each group of its row in each of its tasks once.** -/
theorem tree (d : KDecoded) (t : Thread k) : Saves d t ((List.range (tasks k t.1)).flatMap fun i => (List.range 16).map fun g => (i,g)) (State.tree d t) := by
  have ends : Saves d t [] (Loader.returned t.1 .output (prior k t.1 (tasks k t.1)) <| Loader.returned t.1 .output (prior k t.1 (tasks k t.1)+1) Tree.quit) := waits (waits (soft (fun u A hA => by simp at hA) .done))
  have last : Saves d t [] (finish t) := by
    unfold finish
    refine op (o := .bar .finish) nofun ?_
    split
    · exact op (o := .relinquish) nofun (op (o := .dealloc) nofun ends)
    · exact ends
  have task {i : Nat} (hi : i < tasks k t.1) {S : List (Nat × Nat)} {q : Tree} (sub : Saves d t S q) : Saves d t ((List.range 16).map (fun g => (i,g)) ++ S) (body d t i q) := by
    have save : ∀ F, Saves d t ((List.range 16).map (fun g => (i,g)) ++ S) (Tree.saveRow d t (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (shifted k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t)) i (prior k t.1 i + chunks k t.1 i) F fun _ => q) := by
      unfold Tree.saveRow
      have := acts (as := empty 0) (d := d) (t := t) rfl <| fun F => quarter hi (show 0 < 4 by decide) (acts (as := empty 1) rfl <| quarter hi (show 1 < 4 by decide) <| acts (as := empty 2) rfl <| quarter hi (show 2 < 4 by decide) <| acts (as := empty 3) rfl <| quarter hi (show 3 < 4 by decide) <|
        acts (as := emptied (seat t) i (prior k t.1 i + chunks k t.1 i)) rfl fun _ => sub) (over F [(4738,shifted k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t)),(4739,stateAt k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) 0),(4740,0)])
      exact this
    unfold body Tree.bounds Tree.cu
    refine reads fun _ _ => reads fun _ _ => reads fun _ _ => waits (fences ?_)
    have go : ∀ F, Saves d t ((List.range 16).map (fun g => (i,g)) ++ S) (Tree.loadRow d t (readSlot k (seqNo k t.1 i)) (task k t.1 i % 32) (fresh k (seqNo k t.1 i)) i (prior k t.1 i) F fun _ =>
        (List.range (chunks k t.1 i)).foldr (fun a q => Tree.acts (env k d t) t (chunk (seat t) i (prior k t.1 i+a)) (fileOf (head (seat t) i (prior k t.1 i+a) ++ counted t i a (chunks k t.1 i))) fun _ => q) <|
        Tree.fixed 4 [gl k (Arr.wr.addr k + 4*seqNo k t.1 i) 4] (fun _ => writeSlot k (seqNo k t.1 i)) <| Tree.await t.1 .state false i (prior k t.1 i+chunks k t.1 i) 0 <| Tree.fence .tcAfter <|
        Tree.saveRow d t (writeSlot k (seqNo k t.1 i)) (task k t.1 i % 32) (shifted k (writeSlot k (seqNo k t.1 i)) (task k t.1 i % 32) (seat t)) i (prior k t.1 i+chunks k t.1 i) (fileOf (closed t i (prior k t.1 i+chunks k t.1 i))) fun _ => q) := by
      have get {j : Nat} {b : Bool} {slot h p : Nat} : calm (zeros j ++ if b then [] else State.reads k slot h p j) = true := by cases b <;> rfl
      have fil : calm (filled (seat t) i (prior k t.1 i)) = true := by unfold filled; split <;> rfl
      unfold Tree.loadRow
      refine acts get fun _ => acts (as := fill 0) rfl (fun _ => acts get (fun _ => acts (as := fill 1) rfl (fun _ => acts get (fun _ => acts (as := fill 2) rfl (fun _ => acts get (fun _ => acts fil (fun _ => ?_) _) _) _) _) _) _) _
      generalize hg : List.range (chunks k t.1 i) = l
      clear hg
      induction l with
      | nil => exact reads fun _ _ => waits (fences (save _))
      | cons a l ih => exact acts calm_chunk (fun _ => ih) _
    exact go _
  have all : ∀ l : List Nat, (∀ i ∈ l, i < tasks k t.1) → Saves d t (l.flatMap fun i => (List.range 16).map fun g => (i,g)) (l.foldr (body d t) (finish t)) := by
    intro l
    induction l with
    | nil => exact fun _ => last
    | cons i l ih => exact fun h => task (h i (.head _)) (ih fun j hj => h j (.tail _ hj))
  unfold State.tree setup
  have rest := all _ fun _ => List.mem_range.mp
  refine op (o := .regs) nofun ?_
  suffices h : Saves d t ((List.range (tasks k t.1)).flatMap fun i => (List.range 16).map fun g => (i,g)) (Tree.tiles k <| Tree.bar t 2147 .alloc <| Tree.handleRead t.1 <| Tree.parameter k 21 0 4 1 <|
      Tree.acts (env k d t) t setup1 (fileOf (seen (seat t) ++ (2318,(k.arg 21).field 0 4) :: aside t)) fun _ => Tree.acts (env k d t) t setup2 (fileOf (placed (seat t) ++ (2354,factor k) :: aside t)) fun _ => (List.range (tasks k t.1)).foldr (body d t) (finish t)) by
    split
    · exact op (o := .alloc) nofun h
    · exact h
  exact reads fun _ _ => op (o := .bar .alloc) nofun (reads fun _ _ => reads fun _ _ => acts (as := setup1) rfl (fun _ => acts (as := setup2) rfl (fun _ => rest) _) _)

/-- So does the path from the root, which stores nothing before its body. -/
theorem root (P : Paths k d) (hw : 4 ≤ wp t ∧ wp t < 8) (h : Saves d t S (P.body t)) : Saves d t S (P.root t) := by
  have fields {l : List (Nat × Nat × Nat × Nat)} : ∀ {q : Tree}, Saves d t S q → Saves d t S (l.foldr (fun (i,o,w,n) => Tree.parameter k i o w n) q) := by
    induction l with
    | nil => exact id
    | cons a l ih => exact fun sub => reads fun _ _ => ih sub
  have plain {pc arg : Nat} {ord : Bool} {ok : Offers → Bool} {present : Told → Pick → Bool} {check : Told → Pick → Prop} {next : Told → Pick → Tree} (sub : ∀ u p, Saves d t S (next u p)) :
      Saves d t S (.ask (Tree.meeting t pc arg ord ok (fun _ _ => []) present check) next) := .other (mute_meeting fun _ _ A hA => by simp at hA) sub
  refine fields (plain fun _ _ => plain fun _ _ => plain fun _ _ => ?_)
  unfold Tree.publish Tree.dispatch
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  exact fences (op (o := .bar .start) nofun h)

end Saves
end State
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.Saves.tree
