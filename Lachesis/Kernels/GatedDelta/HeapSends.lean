import Kernels.GatedDelta.Output
import Kernels.GatedDelta.Paths

/-! # The tiles that warp 11 sends

Each lane sends both halves of each chunk, and nothing else of its is a unit's write of the host's memory. What it did
last to an mbarrier before a chunk's copies is the wait for the chunk's stage. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- Its units write no byte of the host's. -/
def Action.Still (a : Action) : Prop := ∀ {m u p r}, a.effect m u p r → ∀ b ∈ r.unit.flatten, b.op.writes = true → ∀ l ∈ b.fp, ∀ n o, l ≠ .heap n o

namespace Output

/-- Half `u` of the chunk `j` of the task `i`. -/
structure Half where
  (i j u : Nat)

namespace Half

/-- The chunk's number in the block. -/
def chunk (s : Half) (k : KLaunch) (c : Nat) : Nat := prior k c s.i + s.j

/-- Where it lies in shared memory. -/
def base (s : Half) (k : KLaunch) (c : Nat) : Nat := 189440 + 16384*(s.chunk k c % 2) + 8192*s.u

def box (s : Half) (k : KLaunch) (c : Nat) : Action :=
  Walk.storeBox k c (rowEnd k c s.i) (headNo k c s.i) (start k (seqNo k c s.i) + 64*s.j) s.u (s.base k c)

/-- What the lane waits for first. -/
def wait (s : Half) (k : KLaunch) (c : Nat) : MbOp := Channel.take .output false s.i (s.chunk k c) 0

structure Of (s : Half) (k : KLaunch) (c : Nat) : Prop where
  task : s.i < tasks k c
  chunk : s.j < chunks k c s.i
  half : s.u < 2

end Half

/-- The tree sends the halves `S` in order, each when the last operation on an mbarrier, first `o`, is the wait for it. -/
inductive Sends (t : Thread k) : Option MbOp → List Half → Tree → Prop
  | done {o : Option MbOp} : Sends t o [] .done
  | other {o : Option MbOp} {S : List Half} {a : Action} {next : Told → Pick → Tree} (still : a.Still)
      (sub : ∀ u p, Sends t (a.tick.or o) S (next u p)) : Sends t o S (.ask a next)
  | send {s : Half} {S : List Half} {next : Told → Pick → Tree} (of : s.Of k t.1)
      (sub : ∀ u p, Sends t (some (s.wait k t.1)) S (next u p)) : Sends t (some (s.wait k t.1)) (s :: S) (.ask (s.box k t.1) next)

/-- At the item `i` the last operation on an mbarrier was `w`; `o` stands for what was before the first item. -/
def Last (o : Option MbOp) (ts : List (Option Tree.Item)) (i : Nat) (w : MbOp) : Prop :=
  (o = some w ∧ ∀ {j : Nat} {y : Tree.Item}, j < i → ts[j]? = some (some y) → y.act.tick = none) ∨
    ∃ (a : Nat) (z : Tree.Item), a < i ∧ ts[a]? = some (some z) ∧ z.act.tick = some w ∧ ∀ {j : Nat} {y : Tree.Item}, a < j → j < i → ts[j]? = some (some y) → y.act.tick = none

theorem Last.cons {o o₁ : Option MbOp} {ts : List (Option Tree.Item)} {i : Nat} {w : MbOp} {tg : Option Tree.Item} (h : Last o₁ ts i w) (ho : o₁ = (tg.bind fun x => x.act.tick).or o) : Last o (tg :: ts) (i+1) w := by
  subst ho
  rcases h with ⟨h,no⟩ | ⟨a,z,lt,ha,hz,no⟩
  · cases ht : tg.bind fun x => x.act.tick with
    | none =>
      rw [ht] at h
      refine .inl ⟨h,?_⟩
      rintro (_|j) y lt hy
      · obtain rfl := Option.some.inj hy; exact ht
      · exact no (by omega) hy
    | some w' =>
      rw [ht] at h
      obtain ⟨x,rfl,hx⟩ := Option.bind_eq_some_iff.mp ht
      refine .inr ⟨0,x,by omega,rfl,hx.trans h,?_⟩
      rintro (_|j) y h1 h2 hy
      · omega
      · exact no (by omega) hy
  · refine .inr ⟨a+1,z,by omega,ha,hz,?_⟩
    rintro (_|j) y h1 h2 hy
    · omega
    · exact no (by omega) (by omega) hy

namespace Sends
variable {o : Option MbOp} {S : List Half} {q q' : Tree}

/-- The halves among the items of a path, and the wait before each. -/
theorem along {e : Env Nat Loc} {m n : Nat} {rs : List Rec} {ts : List (Option Tree.Item)} (p : (Tree.plan e).Path m q rs ts n q') : ∀ {o S}, Sends t o S q →
    ∃ o' S₁ S₂, S = S₁ ++ S₂ ∧ Sends t o' S₂ q' ∧ (∀ s ∈ S₁, ∃ (i : Nat) (x : Tree.Item), ts[i]? = some (some x) ∧ x.act = s.box k t.1) ∧
      ∀ {i : Nat} {x : Tree.Item}, ts[i]? = some (some x) → (x.act.Still ∨ ∃ s : Half, s.Of k t.1 ∧ x.act = s.box k t.1 ∧ Last o ts i (s.wait k t.1)) ∧
        x.act.effect x.m x.told x.pick x.recd ∧ x.Good := by
  induction p with
  | nil => exact fun h => ⟨_,[],_,rfl,h,by simp,by simp⟩
  | skip h _ _ => exact h.elim
  | @does m q r tg _ _ rs ts _ _ h _ ih =>
    intro o S sp
    cases tg with
    | none =>
      obtain ⟨-,rfl,rfl⟩ := h
      obtain ⟨o',S₁,S₂,e,s,h1,h2⟩ := ih sp
      refine ⟨o',S₁,S₂,e,s,fun s hs => by obtain ⟨i,x,h⟩ := h1 s hs; exact ⟨i+1,x,h⟩,?_⟩
      rintro (_|i) x hx
      · cases hx
      · exact ⟨(h2 hx).1.imp_right fun ⟨s,of,e,h⟩ => ⟨s,of,e,h.cons rfl⟩,(h2 hx).2⟩
    | some x0 =>
      obtain ⟨a,next,rfl,⟨rfl,rfl,rfl,eff⟩,good,rfl,rfl⟩ := h
      generalize hq : Tree.ask x0.act next = q0 at sp
      cases sp with
      | done => cases hq
      | other still sub =>
        cases hq
        obtain ⟨o',S₁,S₂,e,s,h1,h2⟩ := ih (sub _ _)
        refine ⟨o',S₁,S₂,e,s,fun s hs => by obtain ⟨i,x,h⟩ := h1 s hs; exact ⟨i+1,x,h⟩,?_⟩
        rintro (_|i) x hx
        · cases hx; exact ⟨.inl still,eff,good⟩
        · exact ⟨(h2 hx).1.imp_right fun ⟨s,of,e,h⟩ => ⟨s,of,e,h.cons rfl⟩,(h2 hx).2⟩
      | @send s S next' of sub =>
        obtain ⟨ha,rfl⟩ := Tree.ask.inj hq
        have tick : x0.act.tick = none := by rw [ha]; rfl
        obtain ⟨o',S₁,S₂,e,s',h1,h2⟩ := ih (sub _ _)
        refine ⟨o',s::S₁,S₂,by rw [e]; rfl,s',fun s' hs => ?_,?_⟩
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨0,x0,rfl,ha⟩
          · obtain ⟨i,x,h⟩ := h1 s' hs; exact ⟨i+1,x,h⟩
        · rintro (_|i) x hx
          · cases hx; exact ⟨.inr ⟨s,of,ha,.inl ⟨rfl,fun lt => absurd lt (by omega)⟩⟩,eff,good⟩
          · exact ⟨(h2 hx).1.imp_right fun ⟨s,of,e,h⟩ => ⟨s,of,e,h.cons (by simp [tick])⟩,(h2 hx).2⟩

/-! ## The actions -/

theorem calm {effect : Nat → Told → Pick → Rec → Prop} {tick : Option MbOp} {check : Told → Pick → Prop} {c : Nat} {next : Told → Pick → Tree} (h : ∀ {m u p r}, effect m u p r → r.unit = [])
    (sub : ∀ u p, Sends t (tick.or o) S (next u p)) : Sends t o S (.ask ⟨tick,effect,check,c⟩ next) :=
  .other (fun e b hb => by rw [h e] at hb; cases hb) sub

theorem meeting {pc arg : Nat} {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool} {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (sub : ∀ u p, Sends t o S (next u p)) : Sends t o S (.ask (Tree.meeting t pc arg ord ok tail present check) next) :=
  calm (fun {_ _ _ r} e => by
    rw [show r = _ from e]; unfold Tree.meetRecord
    split
    · dsimp only; split <;> rfl
    · rfl) sub

theorem reads {ls : List (List Loc)} {check : Told → Pick → Prop} {next : Told → Pick → Tree} (sub : ∀ u p, Sends t o S (next u p)) : Sends t o S (.ask (Tree.read ls check) next) :=
  calm (fun {_ _ _ r} e => by rw [show r = _ from e]) sub

theorem record {w : Option MbOp} {g : Told → Rec} (h : ∀ u, ∀ b ∈ (g u).unit.flatten, b.op.writes = true → ∀ l ∈ b.fp, ∀ n o, l ≠ .heap n o) (sub : Sends t (w.or o) S q) : Sends t o S (Tree.record w g q) :=
  .other (fun {_ _ _ r} e => by rw [show r = _ from e]; exact h _) fun _ _ => sub

theorem alone {w : Option MbOp} {g : Told → Rec} (h : ∀ u, (g u).unit = []) (sub : Sends t (w.or o) S q) : Sends t o S (Tree.record w g q) :=
  record (fun u => by rw [h u]; simp) sub

theorem elect {pc : Nat} {yes no : Tree} (h1 : Sends t o S yes) (h2 : Sends t o S no) : Sends t o S (Tree.whenElected t pc yes no) :=
  meeting fun _ _ => by split <;> assumption

theorem changes {ls : List Loc} {fs : List (MapField × Nat)} (sub : Sends t o S q) : Sends t o S (GatedDelta.changes (env k d t) ls fs q) := by
  unfold GatedDelta.changes
  induction fs with
  | nil => exact sub
  | cons x fs ih => exact .other (fun {_ _ _ r} e b hb => by rw [show r = _ from e.1] at hb; cases hb) fun _ _ => ih

theorem seedMap {b : Fin 4} (sub : Sends t o S q) : Sends t o S (Tree.seedMap t b q) := by
  have piece {o' : Nat} {q : Tree} (sub : Sends t o S q) : Sends t o S (Tree.seedPiece t b o' q) := reads fun _ _ => reads fun _ _ => alone (fun _ => rfl) sub
  exact elect (piece (piece (piece (piece (meeting fun _ _ => sub))))) (meeting fun _ _ => sub)

theorem renew {i pc last : Nat} {js : List (Fin 4)} (sub : Sends t o S q) : Sends t o S (Tree.renew d t i js pc last q) := by
  have old : Sends t o S (Tree.barWarp t (pc+5) <| js.foldr (Tree.change d t i) <| Tree.barWarp t last <| Tree.fence (.tmapRelease none) q) := by
    refine meeting fun _ _ => ?_
    induction js with
    | nil => exact meeting fun _ _ => alone (fun _ => rfl) sub
    | cons j js ih => exact elect (changes ih) ih
  exact elect (alone (fun _ => rfl) (alone (fun _ => rfl) old)) old

theorem loop {f : Nat → Tree → Tree} {F : Nat → List Half} {N : Nat} (step : ∀ a < N, ∀ q S, (∀ o, Sends t o S q) → ∀ o, Sends t o (F a ++ S) (f a q)) (sub : ∀ o, Sends t o S q) :
    ∀ o, Sends t o ((List.range N).flatMap F ++ S) ((List.range N).foldr f q) := by
  have all : ∀ l : List Nat, (∀ a ∈ l, a < N) → ∀ o, Sends t o (l.flatMap F ++ S) (l.foldr f q) := by
    intro l
    induction l with
    | nil => exact fun _ => sub
    | cons a l ih =>
      intro h
      rw [List.flatMap_cons,List.append_assoc]
      exact step a (h a (.head _)) _ _ (ih fun b hb => h b (.tail _ hb))
  exact all _ fun _ => List.mem_range.mp

theorem fetch {pc i z r last h : Nat} (sub : ∀ o, Sends t o S q) : ∀ o, Sends t o S (Output.fetch t pc i z r last h q) := by
  intro o
  have shared {c o' : Nat} : ∀ l ∈ word c o', ∀ n o, l ≠ .heap n o := fun l hl n o e => by obtain ⟨_,-,rfl⟩ := List.mem_map.1 hl; cases e
  have scalar {o : Option MbOp} {r : Nat} {next : Nat → Tree} (sub : ∀ x, Sends t o S (next x)) : Sends t o S (scalar k .gate 0x3f800000 r last h next) := by
    unfold Output.scalar
    dsimp only
    split
    · exact reads fun _ _ => sub _
    · exact sub _
  have number {o : Option MbOp} {op : AluOp} {xs : List Nat} {next : Nat → Tree} (sub : ∀ v, Sends t o S (next v)) : Sends t o S (Tree.calc op xs next) := calm (fun e => by rw [e.1]) fun _ _ => sub _
  have approx {o : Option MbOp} {g : Float.Fn} {xs : List Nat} {next : Nat → Tree} (sub : ∀ v, Sends t o S (next v)) : Sends t o S (Tree.approx g xs next) := calm (fun e => by rw [e.1]) fun _ _ => sub _
  have feed {o : Option MbOp} {o' r : Nat} {q : Tree} (sub : Sends t o S q) : Sends t o S (feed t o' r last h q) := by
    refine record (fun u b hb w => ?_) sub
    dsimp only at hb
    split at hb <;> simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hb
    · rcases hb with rfl | rfl
      · cases w
      · exact shared
    · subst hb; exact shared
  have hop {o : Option MbOp} {a p x : Nat} {next : Nat → Tree} (sub : ∀ x, Sends t o S (next x)) : Sends t o S (hop t a p x next) := meeting fun _ _ => number fun _ => sub _
  unfold Output.fetch sums log
  refine scalar fun g => scalar fun g' => number fun _ => approx fun _ => number fun _ => approx fun _ => ?_
  simp only [scan,show List.range 5 = [0,1,2,3,4] from rfl,List.foldr]
  iterate 10 refine hop fun _ => ?_
  refine meeting fun _ _ => number fun _ => approx fun _ => approx fun _ => ?_
  refine alone (fun _ => rfl) (alone (fun _ => rfl) (alone (fun _ => rfl) (alone (fun _ => rfl) (alone (fun _ => rfl) (alone (fun _ => rfl) (alone (fun _ => rfl) (feed (feed (record (fun u b hb w l hl => ?_) (sub _))))))))))
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at hb
  subst hb
  intro n o e
  subst e
  simp [Access.signal,mb,sm] at hl

/-- **Warp 11 sends each half of each of its chunks.** -/
theorem tree (d : KDecoded) (t : Thread k) : ∀ o, Sends t o ((List.range (tasks k t.1)).flatMap fun i => (List.range (chunks k t.1 i)).flatMap fun j => [⟨i,j,0⟩,⟨i,j,1⟩]) (Output.tree d t) := by
  intro o
  refine reads fun _ _ => seedMap (alone (fun _ => rfl) (reads fun _ _ => reads fun _ _ => ?_))
  have ends {x : Channel} {a : Nat → Nat} {i : Nat} {q : Tree} (sub : ∀ o, Sends t o [] q) : ∀ o, Sends t o [] ((List.range 5).foldr (fun b => Tree.await t.1 x true i (a b) 0) q) := by
    have := loop (t := t) (F := fun _ => []) (f := fun b => Tree.await t.1 x true i (a b) 0) (N := 5) (fun _ _ _ _ sub _ => alone (fun _ => rfl) (sub _)) sub
    rwa [show (List.range 5).flatMap (fun _ => ([] : List Half)) ++ [] = [] from rfl] at this
  have := loop (t := t) (q := _) (S := []) (N := tasks k t.1) (f := round d t) (F := fun i => (List.range (chunks k t.1 i)).flatMap fun j => [⟨i,j,0⟩,⟨i,j,1⟩]) (fun i hi q S sub o => ?_)
    (ends (x := .gate) (i := tasks k t.1) (a := fun a => prior k t.1 (tasks k t.1) + a) (ends (x := .beta) (i := tasks k t.1) (a := fun a => prior k t.1 (tasks k t.1) + a) fun o => show Sends t o [] Tree.quit from alone (fun _ => rfl) .done)) o
  · rw [List.append_nil] at this; exact this
  unfold round
  refine reads fun _ _ => reads fun _ _ => meeting fun _ _ => meeting fun _ _ => renew (alone (fun _ => rfl) ?_)
  have pre := loop (t := t) (F := fun _ => []) (f := fetches t i) (N := min (chunks k t.1 i) 4) (fun _ _ _ _ sub => fetch sub) (S := (List.range (chunks k t.1 i)).flatMap (fun j => [⟨i,j,0⟩,⟨i,j,1⟩]) ++ S)
    (loop (t := t) (q := q) (N := chunks k t.1 i) (f := fun j q => (if j+4 < chunks k t.1 i then fetches t i (j+4) else id) <|
      Output.send t i (prior k t.1 i + j) (start k (seqNo k t.1 i) + 64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) (F := fun j => [⟨i,j,0⟩,⟨i,j,1⟩]) (fun j hj q S sub => ?_) sub)
  · have := pre o
    rwa [show (List.range (min (chunks k t.1 i) 4)).flatMap (fun _ => ([] : List Half)) = [] by simp,List.nil_append] at this
  have one : ∀ o, Sends t o (⟨i,j,0⟩::⟨i,j,1⟩::S) (Output.send t i (prior k t.1 i + j) (start k (seqNo k t.1 i) + 64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) := fun o =>
    alone (fun _ => rfl) (Sends.send (s := ⟨i,j,0⟩) ⟨hi,hj,Nat.zero_lt_two⟩ fun _ _ => Sends.send (s := ⟨i,j,1⟩) ⟨hi,hj,Nat.one_lt_two⟩ fun _ _ => alone (fun _ => rfl) (alone (fun _ => rfl) (alone (fun _ => rfl) (sub _))))
  split
  · exact fetch one
  · exact one

/-- So does the path from the root, which sends nothing before its body. -/
theorem root (P : Paths k d) (hw : wp t = 11) (h : ∀ o, Sends t o S (P.body t)) (o : Option MbOp) : Sends t o S (P.root t) := by
  have fields {l : List (Nat × Nat × Nat × Nat)} : ∀ {o : Option MbOp} {q : Tree}, Sends t o S q → Sends t o S (l.foldr (fun (i,o,w,n) => Tree.parameter k i o w n) q) := by
    induction l with
    | nil => exact id
    | cons a l ih => exact fun sub => reads fun _ _ => ih sub
  refine fields (meeting fun _ _ => meeting fun _ _ => meeting fun _ _ => ?_)
  unfold Tree.publish Tree.dispatch
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  exact alone (fun _ => rfl) (meeting fun _ _ => meeting fun _ _ => h _)

end Sends
end Output
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Output.Sends.tree
