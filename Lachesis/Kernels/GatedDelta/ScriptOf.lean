import Kernels.GatedDelta.SpellState
import Kernels.GatedDelta.ScriptProducts
import Kernels.GatedDelta.ScriptOutput
import Kernels.GatedDelta.Walks
import Kernels.GatedDelta.Links

/-! # The script of every thread of the launch

From the first line to the last: its path spells it, its marks are the
protocol's, and its cues stand in the order of their chunks. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {S : List Line} {q : Tree}

/-! ## The common part of the text -/

/-- Nothing that matters is named at the next `n` meetings. -/
def Blank (n : Nat) (M : List Label) : Prop := ∀ x ∈ M.take n, x = none

namespace Tree.Spells

theorem _root_.Lachesis.GatedDelta.Blank.head {n : Nat} {M : List Label} (h : Blank (n+1) M) : ∀ x ∈ M.head?, x = none := by
  cases M with
  | nil => simp
  | cons a M => rintro _ ⟨⟩; exact h _ (.head _)

theorem _root_.Lachesis.GatedDelta.Blank.tail {n : Nat} {M : List Label} (h : Blank (n+1) M) : Blank n M.tail := by
  cases M with
  | nil => simp [Blank]
  | cons a M => exact fun x hx => h x (.tail _ hx)

theorem off_word : ∀ {x : Channel} {b : Bool}, ∀ w ∈ banks x b, w.off < 1000 := by
  intro x b; cases x <;> cases b <;> decide +kernel

theorem bank {M : List Label} {x : Channel} {b e : Bool} {pc : Nat} (no : ∀ x ∈ M.head?, x = none) (sub : Spells t M.tail S q) : Spells t M S (Tree.bank t x b pc e q) := by
  refine .meet no (by simp) fun _ _ => ?_
  cases e with
  | false => exact sub
  | true =>
    simp only [ite_true]
    have low := @off_word x b
    revert low
    induction banks x b with
    | nil => exact fun _ => sub
    | cons w l ih =>
      intro low
      have hw := low w (.head _)
      exact .record (fun _ τ hτ => by simp only [Rec.touches,List.flatten_cons,List.flatten_nil,List.append_nil,List.filterMap_cons,List.filterMap_nil,List.zipIdx_nil,List.flatMap_nil,List.mem_singleton] at hτ; subst hτ; exact fun l hl => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl; have hb := List.mem_range.mp hb; rintro ⟨-,h⟩; omega) (ih fun w hw => low w (.tail _ hw))

theorem prologue {M : List Label} (no : Blank (initialMeetings t + 1) M) (sub : Spells t (M.drop (initialMeetings t + 1)) S q) : Spells t M S (Tree.prologue t q) := by
  have fields : ∀ l : List (Nat × Nat × Nat × Nat), ∀ {q}, Spells t M S q → Spells t M S (l.foldr (fun (i,o,w,n) => Tree.parameter k i o w n) q) := by
    intro l q sub
    induction l with
    | nil => exact sub
    | cons x l ih => exact .parameter ih
  refine fields _ ?_
  have last {M : List Label} (no : Blank 1 M) (sub : Spells t (M.drop 1) S q) : Spells t M S (Tree.fence (.restricted .mbarInit) (Tree.bar t 356 .start q)) :=
    .fence' (.bar no.head (by simpa using sub))
  have all : ∀ (l : List (Channel × Nat × Nat)) (e : Bool) {M : List Label}, Blank (2*l.length+1) M → Spells t (M.drop (2*l.length+1)) S q →
      Spells t M S (l.foldr (fun (x,a,b) q => Tree.bank t x false a e (Tree.bank t x true b e q)) (Tree.fence (.restricted .mbarInit) (Tree.bar t 356 .start q))) := by
    intro l e
    induction l with
    | nil => exact last
    | cons x l ih =>
      intro M no sub
      have no : Blank (2*l.length+1+1+1) M := by simpa [Nat.mul_add] using no
      refine .bank no.head (.bank no.tail.head (ih no.tail.tail ?_))
      have e : M.tail.tail.drop (2*l.length+1) = M.drop (2*(x::l).length+1) := by simp [List.drop_drop,Nat.mul_add]
      rwa [e]
  unfold Tree.identify
  have three : 3 ≤ initialMeetings t := by unfold initialMeetings; split <;> decide
  have no3 : Blank ((initialMeetings t - 3 + 1)+1+1+1) M := by
    rw [show (initialMeetings t - 3 + 1)+1+1+1 = initialMeetings t + 1 by omega]; exact no
  refine .meet no3.head (by simp) fun _ _ => .meet no3.tail.head (by simp) fun _ _ => .meet no3.tail.tail.head (by simp) fun _ _ => ?_
  have no := no3.tail.tail.tail
  have e : M.tail.tail.tail.drop (initialMeetings t - 3 + 1) = M.drop (initialMeetings t + 1) := by
    simp only [List.tail_drop,← List.drop_one,List.drop_drop]; congr 1; unfold initialMeetings; split <;> rfl
  rw [← e] at sub
  unfold Tree.publish
  dsimp only
  unfold initialMeetings at no sub
  split
  · next z => rw [ite_eq_left z] at no sub; exact all Site.initializers _ no sub
  · next z => rw [ite_eq_right z] at no sub; exact last no sub

end Tree.Spells

/-! ## Every role -/

/-- What a thread does to the buffers. -/
def scriptOf (t : Thread k) : List Line := match role (wp t) with
  | .inverse => Inverse.script t | .state => State.script t | .first => First.script t
  | .second => Second.script t | .loader => Loader.script t | .output => Output.script t

/-- What the warp's lanes name at its meetings. -/
def saidOf (k : KLaunch) (c w : Nat) : List Label :=
  if w < 8 then List.replicate (if w = 0 then 36 else 4) none ++ if w < 4 then Inverse.said k c else State.said k c w else []

theorem spells (h : Setup k d) (t : Thread k) : Tree.Spells t (saidOf k t.1 (wp t)) (scriptOf t) ((walks h).toPaths.root t) := by
  change Tree.Spells t _ _ (Tree.prologue t (Tree.dispatch t (bodyOf d t)))
  have lt := h.wp_lt t
  have n0 : initialMeetings t + 1 = if wp t = 0 then 36 else 4 := by unfold initialMeetings; split <;> rfl
  unfold saidOf scriptOf bodyOf Tree.dispatch
  have front {M : List Label} {S : List Line} {q : Tree} (sub : Tree.Spells t M S q) : Tree.Spells t (List.replicate (if wp t = 0 then 36 else 4) none ++ M) S (Tree.prologue t q) := by
    rw [← n0]
    refine .prologue (fun x hx => ?_) ?_
    · rw [List.take_left' (by simp)] at hx; exact List.eq_of_mem_replicate hx
    · rwa [List.drop_left' (by simp)]
  have rear {S : List Line} {q : Tree} (sub : Tree.Spells t [] S q) : Tree.Spells t [] S (Tree.prologue t (Tree.regs t 359 q)) := .prologue (by simp [Blank]) (by simpa using Tree.Spells.regs (by simp) sub)
  cases hr : role (wp t) with
  | inverse =>
    have hw : wp t < 4 := by unfold role at hr; split_ifs at hr; assumption
    rw [ite_eq_left (show wp t < 8 by omega),ite_eq_left (show wp t < 8 by omega),ite_eq_left hw]
    exact front (Inverse.spells h hw)
  | state =>
    have hw : 4 ≤ wp t ∧ wp t < 8 := by unfold role at hr; split_ifs at hr; omega
    rw [ite_eq_left (show wp t < 8 by omega),ite_eq_left (show wp t < 8 by omega),ite_eq_right (show ¬wp t < 4 by omega)]
    exact front (State.spells h hw)
  | _ =>
    have hw : ¬wp t < 8 := by unfold role at hr; split_ifs at hr <;> omega
    rw [ite_eq_right hw,ite_eq_right hw]
    first | exact rear First.spells | exact rear Second.spells | exact rear (Loader.spells h) | exact rear (Output.spells h)

/-! ## The marks -/

theorem roleW (t : Thread k) (h : wp t < 12) : match role (wp t) with
    | .inverse => wp t < 4 | .state => 4 ≤ wp t ∧ wp t < 8 | .first => wp t = 8 | .second => wp t = 10 | .loader => wp t = 9 | .output => wp t = 11 := by
  unfold role; split_ifs <;> dsimp only <;> omega

/-- A script of tasks and an end has the marks of the protocol's if each part has. -/
theorem whole_ticks {f : Nat → List Line} {E : List Cue} {e : Bool} (task : ∀ i, (f i).filterMap (Line.tick t) = (body (wp t) (ln t) e (chunks k t.1 i)).map fun x => x.op i (prior k t.1 i))
    (last : ∀ i n, (E.map fun c => (i,n,c)).filterMap (Line.tick t) = (drain (wp t)).map fun x => x.op i n) :
    ((List.range (tasks k t.1)).flatMap f ++ E.map fun c => (tasks k t.1,prior k t.1 (tasks k t.1),c)).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) e := by
  rw [List.filterMap_append,List.filterMap_flatMap,last]
  unfold trace
  rw [List.flatMap_congr fun i _ => task i]

/-- The chunks of a task. -/
theorem flat_ticks {N i : Nat} {f : Nat → List Line} {g : Nat → List Tick} (h : ∀ a, (f a).filterMap (Line.tick t) = (g a).map fun x => x.op i (prior k t.1 i)) :
    ((List.range N).flatMap f).filterMap (Line.tick t) = ((List.range N).flatMap g).map fun x => x.op i (prior k t.1 i) := by
  rw [List.filterMap_flatMap,List.map_flatMap]; exact List.flatMap_congr fun a _ => h a

theorem Inverse.script_ticks (hw : wp t < 4) {e : Bool} : (Inverse.script t).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) e := by
  unfold Inverse.script
  refine (List.filterMap_cons_none rfl).trans (whole_ticks (fun i => ?_) fun i n => ?_)
  · unfold Protocol.body; rw [ite_eq_left hw]; exact flat_ticks fun a => Inverse.ticks
  · unfold Protocol.drain; rw [ite_eq_left hw]; rfl

theorem State.script_ticks (hw : 4 ≤ wp t ∧ wp t < 8) {e : Bool} : (State.script t).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) e := by
  have s2 : 32*wp t + ln t - 128 = State.seat t := (State.seats hw).2.1.symm
  have quiet : (State.front t).filterMap (Line.tick t) = [] := by unfold State.front; split <;> rfl
  unfold State.script
  rw [List.filterMap_append,quiet,List.nil_append]
  refine whole_ticks (fun i => ?_) fun i n => ?_
  · unfold Protocol.body State.taskLines
    rw [ite_eq_right (show ¬wp t < 4 by omega),ite_eq_left hw.2,List.filterMap_append,List.filterMap_append,List.map_append,List.map_append]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ (flat_ticks fun a => State.ticks hw)) rfl
    unfold State.opening Protocol.init
    rw [s2]
    by_cases z : State.seat t = 0
    · rw [z]; rfl
    · rw [show (State.seat t == 0) = false by simpa using z,ite_eq_right z]; rfl
  · unfold Protocol.drain; rw [ite_eq_right (show ¬wp t < 4 by omega),ite_eq_left hw.2]; unfold State.ending; split <;> rfl

theorem First.script_ticks (hw : wp t = 8) : (First.script t).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) (decide (elected t)) := by
  refine whole_ticks (E := [⟨1,.wait .kk true 1,[]⟩]) (fun i => ?_) fun i n => ?_
  · rw [hw]
    exact flat_ticks (g := fun a => first (decide (elected t)) (2*a)) fun a => (Step.cues_ticks 1).trans (by cases decide (elected t) <;> rfl)
  · rw [hw]; rfl

theorem Second.script_ticks (hw : wp t = 10) : (Second.script t).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) (decide (elected t)) := by
  refine whole_ticks (E := [⟨1,.wait .ks true 0,[]⟩,⟨2,.wait .qs true 0,[]⟩,⟨3,.wait .state true 0,[]⟩]) (fun i => ?_) fun i n => ?_
  · rw [hw]
    exact flat_ticks (g := second (decide (elected t))) fun a => (Step.cues_ticks 1).trans (by cases decide (elected t) <;> rfl)
  · rw [hw]; rfl

theorem Loader.script_ticks (hw : wp t = 9) : (Loader.script t).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) (decide (elected t)) := by
  refine whole_ticks (fun i => ?_) fun i n => ?_
  · rw [hw]
    exact flat_ticks (g := load (decide (elected t))) fun a => by unfold Loader.block; cases decide (elected t) <;> rfl
  · rw [hw]; rfl

theorem Output.script_ticks (hw : wp t = 11) {e : Bool} : (Output.script t).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) e := by
  refine whole_ticks (fun i => ?_) fun i n => ?_
  · rw [hw,List.filterMap_append]
    change _ = List.map _ ((List.range _).flatMap (Protocol.fetch (ln t)) ++ (List.range _).flatMap (Protocol.store (ln t) _))
    rw [List.map_append]
    refine congrArg₂ (· ++ ·) (flat_ticks fun a => rfl) (flat_ticks fun a => ?_)
    unfold Output.chunkCues Protocol.store
    split
    · rfl
    · rfl
  · rw [hw]; rfl

theorem marks (h : Setup k d) (t : Thread k) : (scriptOf t).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) (decide (elected t)) := by
  have hw := roleW t (h.wp_lt t)
  unfold scriptOf
  split at hw <;> next e => first | exact Inverse.script_ticks hw | exact State.script_ticks hw | exact First.script_ticks hw | exact Second.script_ticks hw | exact Loader.script_ticks hw | exact Output.script_ticks hw

/-! ## The order -/

/-- The chunk and the place within it, as one number. -/
def Line.key (s : Line) : Nat := 10000 * s.2.1 + s.2.2.pos

/-- Lines in order, from `a` on and before `b`. -/
def Keyed (a b : Nat) (S : List Line) : Prop := (S.Pairwise fun s s' => s.key < s'.key) ∧ ∀ s ∈ S, a ≤ s.key ∧ s.key < b ∧ s.2.2.pos < 10000

theorem Keyed.append {a b c : Nat} {S S' : List Line} (h : Keyed a b S) (h' : Keyed b c S') (ab : a ≤ b) (bc : b ≤ c) : Keyed a c (S ++ S') := by
  refine ⟨List.pairwise_append.mpr ⟨h.1,h'.1,fun s hs s' hs' => (h.2 s hs).2.1.trans_le (h'.2 s' hs').1⟩,fun s hs => ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact ⟨(h.2 s hs).1,(h.2 s hs).2.1.trans_le bc,(h.2 s hs).2.2⟩
  · exact ⟨ab.trans (h'.2 s hs).1,(h'.2 s hs).2.1,(h'.2 s hs).2.2⟩

/-- The cues of one chunk. -/
def cueSorted (lo hi : Nat) (B : List Cue) : Bool :=
  decide ((B.map Cue.pos).Pairwise (· < ·)) && B.all fun c => decide (lo ≤ c.pos ∧ c.pos < hi)

theorem Keyed.block {lo hi i n : Nat} {B : List Cue} (h : cueSorted lo hi B = true) (le : hi ≤ 10000) : Keyed (10000*n+lo) (10000*n+hi) (B.map fun c => (i,n,c)) := by
  unfold cueSorted at h
  rw [Bool.and_eq_true,decide_eq_true_eq,List.pairwise_map] at h
  have all := List.all_eq_true.mp h.2
  refine ⟨List.pairwise_map.mpr (h.1.imp fun h => Nat.add_lt_add_left h _),fun s hs => ?_⟩
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
  have := of_decide_eq_true (all c hc)
  simp only [Line.key]
  omega

theorem Keyed.flat {N : Nat} {f : Nat → List Line} {K : Nat → Nat} (mono : ∀ i < N, K i ≤ K (i+1)) (h : ∀ i < N, Keyed (K i) (K (i+1)) (f i)) :
    Keyed (K 0) (K N) ((List.range N).flatMap f) ∧ K 0 ≤ K N := by
  induction N with
  | zero => exact ⟨⟨.nil,by simp⟩,le_rfl⟩
  | succ N ih =>
    obtain ⟨i1,i2⟩ := ih (fun i hi => mono i (by omega)) fun i hi => h i (by omega)
    have := mono N (by omega)
    rw [List.range_succ,List.flatMap_append]
    exact ⟨i1.append (by simpa using h N (by omega)) i2 this,i2.trans this⟩

theorem Keyed.mono {a b a' b' : Nat} {S : List Line} (h : Keyed a b S) (ha : a' ≤ a) (hb : b ≤ b') : Keyed a' b' S :=
  ⟨h.1,fun s hs => ⟨ha.trans (h.2 s hs).1,(h.2 s hs).2.1.trans_le hb,(h.2 s hs).2.2⟩⟩

/-- Blocks at every chunk, or at every other. -/
theorem Keyed.chunks {lo g N i s : Nat} {B : Nat → List Cue} {f : Nat → List Line} (hf : ∀ a, f a = (B a).map fun c => (i,s+g*a,c)) (hg : 0 < g) (pos : 0 < N)
    (h : ∀ a < N, cueSorted lo 10000 (B a) = true) (hl : lo ≤ 10000) : Keyed (10000*s+lo) (10000*(s+g*N)) ((List.range N).flatMap f) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_lt pos
  have mul (a : Nat) : g*(a+1) = g*a+g := by ring
  rw [Nat.zero_add] at *
  obtain ⟨a,b⟩ := Keyed.flat (N := N) (f := f) (K := fun a => 10000*(s+g*a)+lo) (fun a _ => by have := mul a; omega) fun a ha => by
    rw [hf]; exact (Keyed.block (h a (by omega)) le_rfl).mono le_rfl (by have := mul a; omega)
  rw [List.range_succ,List.flatMap_append]
  refine (a.append (c := 10000*(s+g*(N+1))) ?_ b (by have := mul N; omega)).mono (by simp) le_rfl
  rw [List.flatMap_singleton,hf]
  exact (Keyed.block (h N (by omega)) le_rfl).mono le_rfl (by have := mul N; omega)

/-- A script of tasks and an end. -/
theorem Keyed.whole {lo c T : Nat} {f : Nat → List Line} {E : List Cue} (task : ∀ i < T, Keyed (10000*prior k c i+lo) (10000*prior k c (i+1)+lo) (f i))
    (last : cueSorted lo 10000 E = true) (hl : lo ≤ 10000) {j : Nat} : Keyed lo (10000*prior k c T+10000) ((List.range T).flatMap f ++ E.map fun x => (j,prior k c T,x)) := by
  obtain ⟨a,b⟩ := Keyed.flat (K := fun i => 10000*prior k c i+lo) (fun i _ => by have := orderedPrior k c (Nat.le_add_right i 1); omega) task
  have := a.append (Keyed.block (i := j) (n := prior k c T) last le_rfl) b (by omega)
  exact this.mono (Nat.le_add_left ..) le_rfl

theorem two_halves {c i : Nat} : 2 * (chunks k c i / 2) = chunks k c i := by have := chunks_even k c i; omega

/-- The bar for Tensor Memory stands first. -/
theorem Keyed.first {B : List Line} {b : Nat} (hB : Keyed 1 b B) (hb : 1 ≤ b) : Keyed 0 b (opened :: B) :=
  Keyed.append (S := [opened]) (b := 1) ⟨by simp,fun s hs => by obtain rfl := List.mem_singleton.mp hs; decide⟩ hB (by omega) hb

theorem Inverse.ordered (h : Setup k d) (hw : wp t < 4) : ∃ b, Keyed 0 b (Inverse.script t) := by
  refine ⟨_,.first (.whole (lo := 1) (E := Inverse.ending) (fun i hi => ?_) (by decide +kernel) (by omega)) (by omega)⟩
  have pos := h.chunks_pos t.1.isLt hi
  have hh : t.2.val/64 = 0 ∨ t.2.val/64 = 1 := by unfold wp at hw; omega
  have := two_halves (k := k) (c := t.1) (i := i)
  refine (Keyed.chunks (g := 2) (B := fun _ => Inverse.block (t.2/64)) (fun _ => rfl) (by omega) (by omega) (fun _ _ => ?_) (by omega)).mono le_rfl (by rw [prior]; omega)
  rcases hh with e | e <;> rw [e] <;> decide +kernel

theorem State.ordered (h : Setup k d) : ∃ b, Keyed 0 b (State.script t) := by
  have low : Keyed 0 200 (State.front t) := by unfold State.front; split <;> exact ⟨by simp [Line.key,region],by simp [Line.key,region]⟩
  refine ⟨_,low.append (Keyed.whole (lo := 200) (fun i hi => ?_) (by unfold State.ending; split <;> rfl) (by omega)) (by omega) (by omega)⟩
  have pos := h.chunks_pos t.1.isLt hi
  unfold State.taskLines
  have a : Keyed (10000*prior k t.1 i+200) (10000*prior k t.1 i+2440) ((State.opening (State.seat t == 0)).map fun c => (i,prior k t.1 i,c)) := by
    refine .block ?_ (by omega)
    cases State.seat t == 0 <;> decide +kernel
  have b := Keyed.chunks (g := 1) (i := i) (s := prior k t.1 i) (B := fun _ => State.block (ln t == 0)) (fun a => by rw [Nat.one_mul]) (by omega) pos
    (fun _ _ => show cueSorted 2440 10000 _ = true by cases ln t == 0 <;> decide +kernel) (by omega)
  have c : Keyed (10000*(prior k t.1 i+1*chunks k t.1 i)) (10000*prior k t.1 (i+1)+200) (State.closing.map fun c => (i,prior k t.1 i+chunks k t.1 i,c)) := by
    rw [Nat.one_mul]; exact .block (lo := 0) (by decide +kernel) (by omega)
  exact (a.append b (by omega) (by omega)).append c (by omega) (by rw [prior]; omega)

theorem First.ordered (h : Setup k d) : ∃ b, Keyed 0 b (First.script t) := by
  refine ⟨_,.first (.whole (E := [⟨1,.wait .kk true 1,[]⟩]) (fun i hi => ?_) (by decide +kernel) (by omega)) (by omega)⟩
  have pos := h.chunks_pos t.1.isLt hi
  have := two_halves (k := k) (c := t.1) (i := i)
  refine (Keyed.chunks (g := 2) (B := fun _ => First.block (decide (elected t))) (fun _ => rfl) (by omega) (by omega) (fun _ _ => ?_) (by omega)).mono le_rfl (by rw [prior]; omega)
  cases decide (elected t) <;> decide +kernel

theorem Second.ordered (h : Setup k d) : ∃ b, Keyed 0 b (Second.script t) := by
  refine ⟨_,.first (.whole (E := [⟨1,.wait .ks true 0,[]⟩,⟨2,.wait .qs true 0,[]⟩,⟨3,.wait .state true 0,[]⟩]) (fun i hi => ?_) (by decide +kernel) (by omega)) (by omega)⟩
  have pos := h.chunks_pos t.1.isLt hi
  refine (Keyed.chunks (g := 1) (B := fun _ => Second.block (decide (elected t))) (fun a => by rw [Nat.one_mul]) (by omega) (by omega) (fun _ _ => ?_) (by omega)).mono le_rfl (by rw [prior]; omega)
  cases decide (elected t) <;> decide +kernel

theorem Loader.ordered (h : Setup k d) : ∃ b, Keyed 0 b (Loader.script t) := by
  refine ⟨_,.whole (lo := 0) (fun i hi => ?_) (by decide +kernel) (by omega)⟩
  have pos := h.chunks_pos t.1.isLt hi
  refine (Keyed.chunks (g := 1) (B := fun _ => Loader.block (decide (elected t))) (fun a => by rw [Nat.one_mul]) (by omega) (by omega) (fun _ _ => ?_) (by omega)).mono le_rfl (by rw [prior]; omega)
  cases decide (elected t) <;> decide +kernel

theorem Output.ordered (h : Setup k d) : ∃ b, Keyed 0 b (Output.script t) := by
  refine ⟨_,.whole (lo := 0) (fun i hi => ?_) (by decide +kernel) (by omega)⟩
  have pos := h.chunks_pos t.1.isLt hi
  have a : Keyed (10000*prior k t.1 i+0) (10000*prior k t.1 i+80) ((List.range (min (chunks k t.1 i) 4)).flatMap fun a => (Output.fetchCues (20*a) a).map fun c => (i,prior k t.1 i,c)) := by
    refine (Keyed.flat (K := fun a => 10000*prior k t.1 i+20*a) (fun _ _ => by omega) fun a ha => ?_).1.mono (by omega) (by omega)
    have : cueSorted (20*a) (20*(a+1)) (Output.fetchCues (20*a) a) = true := by
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide +kernel
    exact .block this (by omega)
  have b := Keyed.chunks (g := 1) (i := i) (s := prior k t.1 i) (B := Output.chunkCues (chunks k t.1 i)) (fun a => by rw [Nat.one_mul]) (by omega) pos
    (fun _ _ => show cueSorted 80 10000 _ = true by unfold Output.chunkCues; split <;> decide +kernel) (by omega)
  exact (a.append b (by omega) (by omega)).mono le_rfl (by rw [prior]; omega)

theorem ordered (h : Setup k d) (t : Thread k) : (scriptOf t).Pairwise fun s s' => s.2.1 < s'.2.1 ∨ s.2.1 = s'.2.1 ∧ s.2.2.pos < s'.2.2.pos := by
  obtain ⟨b,h⟩ : ∃ b, Keyed 0 b (scriptOf t) := by
    have hw := roleW t (h.wp_lt t)
    unfold scriptOf
    split at hw
    · exact Inverse.ordered h hw
    · exact State.ordered h
    · exact First.ordered h
    · exact Second.ordered h
    · exact Loader.ordered h
    · exact Output.ordered h
  refine h.1.imp_of_mem fun {s s'} hs hs' lt => ?_
  have := (h.2 s hs).2.2
  have := (h.2 s' hs').2.2
  unfold Line.key at lt
  omega

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.spells
#print axioms Lachesis.GatedDelta.marks
#print axioms Lachesis.GatedDelta.ordered
