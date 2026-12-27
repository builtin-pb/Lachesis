import Kernels.GatedDelta.NumTrace
import Kernels.GatedDelta.StatePath

/-! # Where the paths of warps 4 to 7 pass -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace State
open Thru

theorem meets_filled (p i n : Nat) : meets (filled p i n) = 3 := by unfold filled; split <;> rfl
theorem meets_get (slot h p j : Nat) (fr : Bool) : meets (zeros j ++ if fr then [] else reads k slot h p j) = 0 := by cases fr <;> rfl

/-- A path through a list of actions comes to what follows it, with some file. -/
theorem _root_.Lachesis.GatedDelta.Tree.Trace.past {n' : Nat} {as : List Code} {F : Nat → Nat} {K : (Nat → Nat) → Tree} {m : Nat} {xs : List Tree.Item} (p : Tree.Trace m (Tree.acts (env k d t) t as F K) xs n' .done) :
    ∃ xs₁ xs₂ F₁, xs = xs₁ ++ xs₂ ∧ Tree.Trace (m + meets as) (K F₁) xs₂ n' .done := by
  induction as generalizing m F xs with
  | nil => exact ⟨[],xs,F,rfl,p⟩
  | cons a as ih =>
    cases a with
    | run ps drop =>
      cases p with
      | cons h eff good rest => obtain ⟨ys₁,ys₂,F₁,rfl,p⟩ := ih rest; exact ⟨_::ys₁,ys₂,F₁,rfl,by simpa [meets,Code.meets,Nat.add_assoc] using p⟩
    | op pc o =>
      rw [Tree.acts,o.tree] at p
      cases p with
      | cons h eff good rest =>
        obtain ⟨ys₁,ys₂,F₁,rfl,p⟩ := ih rest
        rw [Op.action_meets] at p
        exact ⟨_::ys₁,ys₂,F₁,rfl,by simpa [meets,Code.meets,Nat.add_assoc] using p⟩

theorem load_thru {slot h i n : Nat} {fr : Bool} {F : Nat → Nat} : Thru (fun q => Tree.loadRow d t slot h fr i n F fun _ => q) 6 := by
  constructor
  intro q m n' xs p
  unfold Tree.loadRow at p
  dsimp only at p
  obtain ⟨x1,y1,F1,rfl,p1⟩ := p.past
  obtain ⟨x2,y2,F2,rfl,p2⟩ := p1.past
  obtain ⟨x3,y3,F3,rfl,p3⟩ := p2.past
  obtain ⟨x4,y4,F4,rfl,p4⟩ := p3.past
  obtain ⟨x5,y5,F5,rfl,p5⟩ := p4.past
  obtain ⟨x6,y6,F6,rfl,p6⟩ := p5.past
  obtain ⟨x7,y7,F7,rfl,p7⟩ := p6.past
  obtain ⟨x8,y8,F8,rfl,p8⟩ := p7.past
  rw [meets_filled,meets_get,meets_get,meets_get,meets_get] at p8
  exact ⟨x1++x2++x3++x4++x5++x6++x7++x8,_,by simp,p8⟩

theorem save_thru {slot h x i n : Nat} {F : Nat → Nat} : Thru (fun q => Tree.saveRow d t slot h x i n F fun _ => q) 5 := by
  constructor
  intro q m n' xs p
  unfold Tree.saveRow at p
  dsimp only at p
  obtain ⟨x1,y1,F1,rfl,p1⟩ := p.past
  obtain ⟨x2,y2,F2,rfl,p2⟩ := p1.past
  obtain ⟨x3,y3,F3,rfl,p3⟩ := p2.past
  obtain ⟨x4,y4,F4,rfl,p4⟩ := p3.past
  obtain ⟨x5,y5,F5,rfl,p5⟩ := p4.past
  obtain ⟨x6,y6,F6,rfl,p6⟩ := p5.past
  obtain ⟨x7,y7,F7,rfl,p7⟩ := p6.past
  obtain ⟨x8,y8,F8,rfl,p8⟩ := p7.past
  obtain ⟨x9,y9,F9,rfl,p9⟩ := p8.past
  exact ⟨x1++x2++x3++x4++x5++x6++x7++x8++x9,_,by simp,p9⟩

theorem setup_thru (d : KDecoded) (t : Thread k) : Thru (setup d t) (if wp t = 4 then 3 else 2) := by
  have mid : Thru (fun q => Tree.tiles k <| Tree.bar t 2147 .alloc <| Tree.handleRead t.1 <| Tree.parameter k 21 0 4 1 <|
      Tree.acts (env k d t) t setup1 (fileOf (seen (seat t) ++ (2318,(k.arg 21).field 0 4) :: aside t)) fun _ => Tree.acts (env k d t) t setup2 (fileOf (placed (seat t) ++ (2354,factor k) :: aside t)) fun _ => q) 1 := by
    exact Thru.fixed (Thru.ask (c := 1) rfl (Thru.fixed (Thru.fixed (Thru.acts (A := fun q => _) (Thru.acts Thru.id)))))
  unfold setup
  dsimp only
  by_cases e : wp t = 4
  · simp only [e,ite_true]
    exact Thru.ask (c := 1) rfl (Thru.ask (c := 1) rfl mid)
  · simp only [e,ite_false]
    exact Thru.ask (c := 1) rfl mid

/-- An action without a meeting. -/
theorem _root_.Lachesis.GatedDelta.Thru.skip {A : Tree → Tree} {c : Nat} {a : Action} (h : a.meets = 0) (sub : Thru A c) : Thru (fun q => .ask a fun _ _ => A q) c := by
  have := Thru.ask h sub; rwa [Nat.zero_add] at this

theorem chunk_meets (p i n : Nat) : meets (chunk p i n) = 53 := by
  have r : meets (returned p i n) = 0 := by unfold returned; split <;> rfl
  unfold chunk
  simp only [meets_append,r]
  simp [meets,Code.meets,Op.meets,enter,rounded,decays,values,residual,corrected,room,stored,Inverse.hold,Inverse.tell]

/-- **A task of warps 4 to 7**: the row comes, each chunk passes, the row goes, all lanes of a warp at one count of meetings. -/
theorem passes {t : Thread k} {m n i : Nat} {xs : List Tree.Item} (p : Tree.Trace m (tree d t) xs n .done) (hi : i < tasks k t.1) :
    let s := seqNo k t.1 i
    let N := prior k t.1 i
    let Z := chunks k t.1 i
    let M := m + (if wp t = 4 then 3 else 2) + ((List.range i).map fun i => 53*chunks k t.1 i + 11).sum
    (∃ xs₁ xs₂ q, xs = xs₁ ++ xs₂ ∧ Tree.Trace M (Tree.await t.1 .state true i N 0 <| Tree.fence .tcAfter <| Tree.loadRow d t (readSlot k s) (task k t.1 i % 32) (fresh k s) i N (fileOf (opened t i)) fun _ => q) xs₂ n .done) ∧
    (∀ a < Z, ∃ xs₁ xs₂ q, xs = xs₁ ++ xs₂ ∧ Tree.Trace (M + 6 + 53*a) (Tree.acts (env k d t) t (chunk (seat t) i (N+a)) (fileOf (head (seat t) i (N+a) ++ counted t i a Z)) fun _ => q) xs₂ n .done) ∧
    ∃ xs₁ xs₂ q, xs = xs₁ ++ xs₂ ∧ Tree.Trace (M + 6 + 53*Z) (Tree.await t.1 .state false i (N+Z) 0 <| Tree.fence .tcAfter <|
      Tree.saveRow d t (writeSlot k s) (task k t.1 i % 32) (shifted k (writeSlot k s) (task k t.1 i % 32) (seat t)) i (N+Z) (fileOf (closed t i (N+Z))) fun _ => q) xs₂ n .done := by
  have one (i a : Nat) : Thru (fun q => Tree.acts (env k d t) t (chunk (seat t) i (prior k t.1 i+a)) (fileOf (head (seat t) i (prior k t.1 i+a) ++ counted t i a (chunks k t.1 i))) fun _ => q) 53 := by
    have := Thru.acts (e := env k d t) (t := t) (as := chunk (seat t) i (prior k t.1 i+a)) (F := fileOf (head (seat t) i (prior k t.1 i+a) ++ counted t i a (chunks k t.1 i))) Thru.id
    rwa [chunk_meets] at this
  have head {i : Nat} {A : Tree → Tree} {c : Nat} (sub : Thru A c) : Thru (fun q => Tree.bounds k (seqNo k t.1 i) <| Tree.fixed 4 [gl k (Arr.rd.addr k + 4*seqNo k t.1 i) 4] (fun _ => readSlot k (seqNo k t.1 i)) (A q)) c :=
    Thru.skip rfl (Thru.skip rfl (Thru.skip rfl sub))
  have foot {i : Nat} {A : Tree → Tree} {c : Nat} (sub : Thru A c) : Thru (fun q => Tree.fixed 4 [gl k (Arr.wr.addr k + 4*seqNo k t.1 i) 4] (fun _ => writeSlot k (seqNo k t.1 i)) (A q)) c := Thru.skip rfl sub
  have sync {i : Nat} {x : Channel} {b : Bool} {j u : Nat} {A : Tree → Tree} {c : Nat} (sub : Thru A c) : Thru (fun q => Tree.await t.1 x b i j u <| Tree.fence .tcAfter (A q)) c := Thru.skip rfl (Thru.skip rfl sub)
  have loop (i N : Nat) : Thru (fun q => (List.range N).foldr (fun a q => Tree.acts (env k d t) t (chunk (seat t) i (prior k t.1 i+a)) (fileOf (State.head (seat t) i (prior k t.1 i+a) ++ counted t i a (chunks k t.1 i))) fun _ => q) q) (53*N) := by
    have := Thru.foldr (l := List.range N) (c := fun _ => 53) fun a _ => one i a
    simpa [Nat.mul_comm] using this
  have pre {i : Nat} : Thru (fun q => Tree.bounds k (seqNo k t.1 i) <| Tree.fixed 4 [gl k (Arr.rd.addr k + 4*seqNo k t.1 i) 4] (fun _ => readSlot k (seqNo k t.1 i)) q) 0 := head Thru.id
  have come {i : Nat} := head (i := i) (sync (i := i) (x := .state) (b := true) (j := prior k t.1 i) (u := 0) (load_thru (d := d) (t := t) (slot := readSlot k (seqNo k t.1 i)) (h := task k t.1 i % 32) (fr := fresh k (seqNo k t.1 i)) (i := i) (n := prior k t.1 i) (F := fileOf (opened t i))))
  have go {i : Nat} := foot (i := i) (sync (i := i) (x := .state) (b := false) (j := prior k t.1 i + chunks k t.1 i) (u := 0) (save_thru (d := d) (t := t) (slot := writeSlot k (seqNo k t.1 i)) (h := task k t.1 i % 32) (x := shifted k (writeSlot k (seqNo k t.1 i)) (task k t.1 i % 32) (seat t)) (i := i) (n := prior k t.1 i + chunks k t.1 i)
    (F := fileOf (closed t i (prior k t.1 i + chunks k t.1 i)))))
  have whole (i : Nat) : Thru (body d t i) (53*chunks k t.1 i + 11) := by
    have := Thru.comp (come (i := i)) (Thru.comp (loop i (chunks k t.1 i)) (go (i := i)))
    rw [show 53*chunks k t.1 i + 11 = 6 + (53*chunks k t.1 i + 5) by omega]
    exact this
  intro s N Z M
  unfold tree at p
  obtain ⟨x₁,_,rfl,p₁⟩ := (setup_thru d t).on p
  obtain ⟨x₂,xs,r,rfl,p₂⟩ := Thru.round (fun i _ => whole i) hi p₁
  have p₂ : Tree.Trace M (body d t i r) xs n .done := p₂
  refine ⟨?_,fun a ha => ?_,?_⟩
  · obtain ⟨x₃,x₄,rfl,p₃⟩ := (pre (i := i)).on p₂
    exact ⟨x₁++x₂++x₃,x₄,_,by simp,p₃⟩
  · obtain ⟨x₃,_,rfl,p₃⟩ := (come (i := i)).on p₂
    obtain ⟨x₄,x₅,q,rfl,p₄⟩ := Thru.round (c := fun _ => 53) (f := fun a q => Tree.acts (env k d t) t (chunk (seat t) i (prior k t.1 i+a)) (fileOf (State.head (seat t) i (prior k t.1 i+a) ++ counted t i a (chunks k t.1 i))) fun _ => q) (fun a _ => one i a) ha p₃
    refine ⟨x₁++x₂++x₃++x₄,x₅,q,by simp,?_⟩
    simpa [Nat.mul_comm] using p₄
  · obtain ⟨x₃,_,rfl,p₃⟩ := (come (i := i)).on p₂
    obtain ⟨x₄,_,rfl,p₄⟩ := (loop i (chunks k t.1 i)).on p₃
    obtain ⟨x₅,x₆,rfl,p₅⟩ := (foot (i := i) Thru.id).on p₄
    exact ⟨x₁++x₂++x₃++x₄++x₅,x₆,_,by simp,p₅⟩

end State
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.passes
