import Kernels.GatedDelta.NumRan
import Kernels.GatedDelta.JournalOfWalks

/-! # Where a thread's path passes

A finished path through a tree passes every node on the way. `Thru A c`: a path through `A q` comes to `q`, `c` meetings later. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

structure Thru (A : Tree → Tree) (c : Nat) : Prop where
  on : ∀ {q : Tree} {m n : Nat} {xs : List Tree.Item}, Tree.Trace m (A q) xs n .done → ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ Tree.Trace (m+c) q xs₂ n .done

namespace Thru
variable {A B : Tree → Tree} {c c' : Nat}

theorem id : Thru (fun q => q) 0 := ⟨fun p => ⟨[],_,rfl,p⟩⟩

theorem comp (h : Thru A c) (h' : Thru B c') : Thru (fun q => A (B q)) (c+c') := ⟨fun p => by
  obtain ⟨xs₁,_,rfl,p₁⟩ := h.on p
  obtain ⟨ys₁,ys₂,rfl,p₂⟩ := h'.on p₁
  rw [Nat.add_assoc] at p₂
  exact ⟨xs₁++ys₁,ys₂,by simp,p₂⟩⟩

theorem ask {a : Action} (h : a.meets = c) (sub : Thru A c') : Thru (fun q => .ask a fun _ _ => A q) (c+c') := ⟨fun p => by
  cases p with
  | cons e eff good rest =>
    obtain ⟨ys₁,ys₂,rfl,p⟩ := sub.on rest
    rw [h,Nat.add_assoc] at p
    exact ⟨_::ys₁,ys₂,rfl,p⟩⟩

theorem one {a : Action} (h : a.meets = c) : Thru (fun q => .ask a fun _ _ => q) c := ask h id

theorem acts {e : Env Nat Loc} {as : List Code} {F : Nat → Nat} (sub : Thru A c') : Thru (fun q => Tree.acts e t as F fun _ => A q) (meets as + c') := by
  constructor
  intro q m n xs p
  induction as generalizing m F xs with
  | nil => simpa [meets] using sub.on p
  | cons a as ih =>
    cases a with
    | run ps drop =>
      cases p with
      | cons h eff good rest =>
        obtain ⟨ys₁,ys₂,rfl,p⟩ := ih rest
        exact ⟨_::ys₁,ys₂,rfl,by simpa [meets,Code.meets,Nat.add_assoc] using p⟩
    | op pc o =>
      beta_reduce at p
      rw [Tree.acts,o.tree] at p
      cases p with
      | cons h eff good rest =>
        obtain ⟨ys₁,ys₂,rfl,p⟩ := ih rest
        rw [Op.action_meets] at p
        exact ⟨_::ys₁,ys₂,rfl,by simpa [meets,Code.meets,Nat.add_assoc] using p⟩

theorem foldr {α : Type} {f : α → Tree → Tree} {c : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, Thru (f a) (c a)) → Thru (fun q => l.foldr f q) (l.map c).sum
  | [], _ => id
  | a :: l, h => comp (h a (.head _)) (foldr fun b hb => h b (.tail _ hb))

/-- A path through a loop comes to each of its rounds, with the rest of the loop behind. -/
theorem round {f : Nat → Tree → Tree} {c : Nat → Nat} {N a : Nat} (h : ∀ a < N, Thru (f a) (c a)) (ha : a < N) {q : Tree} {m n : Nat} {xs : List Tree.Item}
    (p : Tree.Trace m ((List.range N).foldr f q) xs n .done) :
    ∃ xs₁ xs₂ q', xs = xs₁ ++ xs₂ ∧ Tree.Trace (m + ((List.range a).map c).sum) (f a q') xs₂ n .done := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_lt ha
  rw [show List.range (a+b+1) = List.range a ++ a :: List.range' (a+1) b by
    rw [List.range_eq_range',List.range_eq_range',show a+b+1 = a+(b+1) by omega,← List.range'_append_1,Nat.zero_add,List.range'_succ],List.foldr_append,List.foldr_cons] at p
  obtain ⟨xs₁,xs₂,e,p⟩ := (foldr fun b hb => h b (by have := List.mem_range.mp hb; omega)).on p
  exact ⟨xs₁,xs₂,_,e,p⟩


theorem fixed {w : Nat} {ls : List (List Loc)} {v : Nat → Nat} (sub : Thru A c) : Thru (fun q => Tree.fixed w ls v (A q)) (0+c) := ask rfl sub
theorem record {o : Option MbOp} {g : Told → Rec} (sub : Thru A c) : Thru (fun q => Tree.record o g (A q)) (0+c) := ask rfl sub

theorem fields (i n : Nat) : Thru (Tree.fields k i n) 0 := by
  have := foldr (f := fun (i,o,w,n) => Tree.parameter k i o w n) (c := fun _ => 0) (l := (argumentFields.drop i).take n) fun a _ => one rfl
  rwa [List.map_const',List.sum_replicate_nat,Nat.mul_zero] at this

theorem bank {x : Channel} {b lead : Bool} {pc : Nat} : Thru (Tree.bank t x b pc lead) 1 := by
  cases lead with
  | false => exact one rfl
  | true =>
    have := foldr (f := fun w : MbWord => Tree.init t.1 w.off w.initial) (c := fun _ => 0) (l := banks x b) fun a _ => one rfl
    rw [List.map_const',List.sum_replicate_nat,Nat.mul_zero] at this
    exact ask rfl this

theorem inits {lead : Bool} : Thru (Tree.initialize t lead) 32 := by
  have := foldr (f := fun (x,a,b) q => Tree.bank t x false a lead (Tree.bank t x true b lead q)) (c := fun _ => 2) (l := Site.initializers) fun a _ => comp bank bank
  exact this

/-- The meetings before a role's body. -/
def first (w : Nat) : Nat := (if w = 0 then 36 else 4) + if w < 8 then 0 else 1

theorem root (P : Paths k d) : ∀ {n : Nat} {xs : List Tree.Item}, Tree.Trace 0 (P.root t) xs n .done → ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ Tree.Trace (first (wp t)) (P.body t) xs₂ n .done := by
  intro n xs p
  have dis : Thru (Tree.dispatch t) (if wp t < 8 then 0 else 1) := by
    unfold Tree.dispatch
    split
    · exact id
    · exact one rfl
  have pub : Thru (Tree.publish t) (if wp t = 0 then 33 else 1) := by
    unfold Tree.publish
    split
    · exact comp inits (record (one (c := 1) rfl))
    · exact record (one (c := 1) rfl)
  have ident : Thru (Tree.identify t) 3 := ask (c := 1) (c' := 2) rfl (ask (c := 1) (c' := 1) rfl (one rfl))
  obtain ⟨xs₁,xs₂,e,p⟩ := (comp (comp (fields (k := k) 0 _) (comp ident pub)) dis).on (q := P.body t) p
  refine ⟨xs₁,xs₂,e,?_⟩
  convert p using 1
  unfold first
  split_ifs <;> rfl


/-! ## The bodies of warps 0 to 7 -/

theorem _root_.Lachesis.GatedDelta.meets_append {as bs : List Code} : meets (as ++ bs) = meets as + meets bs := by unfold meets; rw [List.map_append,List.sum_append]

set_option maxRecDepth 100000 in
theorem _root_.Lachesis.GatedDelta.Inverse.pair_meets (p i n : Nat) : meets (Inverse.pair p i n) = meets (Inverse.pair 0 0 0) := by
  have no (p n : Nat) : meets (Inverse.powers p n) = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    unfold Inverse.powers at hc
    rcases List.mem_append.mp hc with h | h
    · split at h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl
      · cases h
    · obtain ⟨_,-,h⟩ := List.mem_flatMap.mp h
      dsimp only at h
      generalize Inverse.col p + _ + _ = z at h
      by_cases g : z ≤ Inverse.row p
      · rw [ite_eq_left g] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl
      · rw [ite_eq_right g] at h
        obtain rfl := List.mem_singleton.mp h; rfl
  have e (p i n : Nat) : meets (Inverse.pair p i n) = 90 := by
    have e1 : meets (Inverse.gates p i n) = 0 := congrArg List.sum (show (Inverse.gates p i n).map Code.meets = [0, 0, 0, 0, 0, 0, 0, 0, 0] from rfl)
    have e2 : meets (Inverse.betas p i n) = 0 := congrArg List.sum (show (Inverse.betas p i n).map Code.meets = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] from rfl)
    have e3 : meets (Inverse.scaled p i n) = 6 := congrArg List.sum (show (Inverse.scaled p i n).map Code.meets = [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] from rfl)
    have e4 : meets (Inverse.diagonal p n) = 22 := congrArg List.sum (show (Inverse.diagonal p n).map Code.meets = [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0] from rfl)
    have e5 : meets (Inverse.joined p n) = 55 := congrArg List.sum (show (Inverse.joined p n).map Code.meets = [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] from rfl)
    have e6 : meets (Inverse.kept p i n) = 1 := congrArg List.sum (show (Inverse.kept p i n).map Code.meets = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] from rfl)
    have e7 : meets (Inverse.weighed p i n) = 6 := congrArg List.sum (show (Inverse.weighed p i n).map Code.meets = [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] from rfl)
    simp only [Inverse.pair,Inverse.part1,Inverse.part2,meets_append,no,e1,e2,e3,e4,e5,e6,e7]
  rw [e,e]

theorem _root_.Lachesis.GatedDelta.Inverse.setup_thru (d : KDecoded) : ∃ c, ∀ t : Thread k, Thru (Inverse.setup d t) c := by
  constructor
  intro t
  unfold Inverse.setup
  dsimp only
  refine fixed (A := fun _ => _) (ask rfl (ask rfl (fixed (A := fun _ => _) (acts (A := fun _ => _) (fixed (A := fun _ => _) (acts (acts (fixed id))))))))

theorem _root_.Lachesis.GatedDelta.Inverse.pair_thru : ∃ u, ∀ (d : KDecoded) (t : Thread k) (i n : Nat) (F : Nat → Nat), Thru (fun q => Tree.acts (env k d t) t (Inverse.pair t.2 i n) F fun _ => q) u := by
  obtain ⟨u,hu⟩ : ∃ u, ∀ p i n, meets (Inverse.pair p i n) = u := ⟨_,Inverse.pair_meets⟩
  refine ⟨u+0,fun d t i n F => ?_⟩
  rw [← hu t.2 i n]
  exact acts id

/-- **Warps 0 to 3** come to each pair of each task, all lanes of a warp at one count of meetings. -/
theorem pair : ∃ C : Nat → Nat → Nat → Nat → Nat, ∀ {t : Thread k} {m n i a : Nat} {xs : List Tree.Item}, Tree.Trace m (Inverse.tree d t) xs n .done →
    i < tasks k t.1 → a < chunks k t.1 i/2 → ∃ xs₁ xs₂ q, xs = xs₁ ++ xs₂ ∧
      Tree.Trace (C m t.1 i a) (Tree.acts (env k d t) t (Inverse.pair t.2 i (prior k t.1 i + 2*a)) (fileOf (Inverse.at_ t i a (chunks k t.1 i/2))) fun _ => q) xs₂ n .done := by
  obtain ⟨s,start⟩ := Inverse.setup_thru (k := k) d
  obtain ⟨u,one⟩ := Inverse.pair_thru (k := k)
  have loop (t : Thread k) (i N : Nat) : Thru (Inverse.pairs d t i N) (((List.range N).map fun _ => u).sum) := foldr fun a _ => one d t _ _ _
  have task (t : Thread k) (i : Nat) : Thru (fun q => Tree.bounds k (seqNo k t.1 i) (Inverse.pairs d t i (chunks k t.1 i / 2) q)) (0+(0+((List.range (chunks k t.1 i/2)).map fun _ => u).sum)) :=
    fixed (fixed (loop t i _))
  refine ⟨fun m c i a => m + s + ((List.range i).map fun i => 0+(0+((List.range (chunks k c i/2)).map fun _ => u).sum)).sum + (0 + (0 + 0)) + ((List.range a).map fun _ => u).sum,?_⟩
  intro t m n i a xs p hi ha
  unfold Inverse.tree at p
  obtain ⟨x₁,_,rfl,p₁⟩ := (start t).on p
  obtain ⟨x₂,_,r,rfl,p₂⟩ := round (f := fun i q => Tree.bounds k (seqNo k t.1 i) (Inverse.pairs d t i (chunks k t.1 i / 2) q)) (fun i _ => task t i) hi p₁
  obtain ⟨x₃,_,rfl,p₃⟩ := (fixed (fixed id) : Thru (Tree.bounds k (seqNo k t.1 i)) _).on p₂
  obtain ⟨x₄,x₅,q,rfl,p₄⟩ := round (f := fun a q => Tree.acts (env k d t) t (Inverse.pair t.2 i (prior k t.1 i + 2*a)) (fileOf (Inverse.at_ t i a (chunks k t.1 i/2))) fun _ => q) (fun a _ => one d t _ _ _) ha p₃
  exact ⟨x₁++x₂++x₃++x₄,x₅,q,by simp,p₄⟩

end Thru
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Thru.root
#print axioms Lachesis.GatedDelta.Thru.pair
