import Kernels.SparseAttention.Tree

/-! # Tagging the end of a numerical calculation

The last arithmetic instruction emits the same empty record as its
predecessors. Its tag may carry a whole tuple of intermediate results
and their relation to the operands, including all rounding choices. -/

namespace Lachesis.SparseAttention
open Front Flow

def Tree.remember (P : (Nat → Nat) → Prop) (next : (Nat → Nat) → Tree) : Tree :=
  .ask { effect := fun _ _ v r => r = ⟨[],[]⟩ ∧ P v.num } fun _ v => next v.num

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs} {pc m n : Nat}

theorem valsPair {b : Regs} {x y : Src Nat} {u v : Nat}
    (h1 : opd 0 b x = some u) (h2 : opd 0 b y = some v) :
    vals 0 b [x,y] = some [u,v] := by rw [vals,h1,vals,h2,vals]

theorem under {bound : Nat} {front : Regs}
    (small : front.all (fun z => z.1 < bound) = true)
    (base : ∀ x v, b.lookup x = some v → x < bound) :
    ∀ x v, (front ++ b).lookup x = some v → x < bound := by
  intro x v hx
  rw [List.lookup_append] at hx
  cases h : front.lookup x with
  | none => rw [h,Option.none_or] at hx; exact base _ _ hx
  | some y =>
    obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
    exact of_decide_eq_true (List.all_eq_true.mp small (x,y) (by simp))

theorem remember (h : Setup k d) {o : AluOp} {x : Nat} {as : List (Src Nat)} {ns : List Nat}
    {P : (Nat → Nat) → Prop} {next : (Nat → Nat) → Tree}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.alu o x as))
    (hs : vals 0 b as = some ns) (hl : as.length = o.arity) (he : ∃ v, o.gives ns v)
    (cont : ∀ v, o.gives ns v → ∃ f, P f ∧ Walk (env k d t) n (pc+1) m ((x,v)::b) (next f)) :
    Walk (env k d t) (n+1) pc m b (Tree.remember P next) := by
  have T := h.ofText t
  refine Go.step T hp hc (fun _ ha => alu_can T ha hs hl he.choose_spec) ?_
  intro s r z ha ht _
  obtain ⟨rfl,v,hv,hz⟩ := alu_did T ha hs hl ht
  obtain ⟨f,ok,go⟩ := cont v hv
  let pick : Pick := ⟨f,fun _ _ _ => none⟩
  let item : Tree.Item :=
    ⟨m, { effect := fun _ _ v r => r = ⟨[],[]⟩ ∧ P v.num }, .all,pick,⟨[],[]⟩⟩
  rw [hz.mt]
  exact .inl ⟨some item,next f,_,_,_,
    ⟨_,_,rfl,⟨rfl,rfl,rfl,rfl,ok⟩,⟨rfl,trivial⟩,rfl,rfl⟩,hz,go⟩

/-- Put known operands up front for a block, keeping the entire
original frame behind them for its continuation. -/
theorem expose (args : Regs) {limit : Nat} {q : Tree}
    (live : ∀ x v, b.lookup x = some v → x < limit) (known : Keeps b args)
    (use : (∀ x v, (args ++ b).lookup x = some v → x < limit) →
      (∀ {pc' m' n' : Nat} {keep : Regs} {q' : Tree},
        Walk (env k d t) n' pc' m' (keep ++ b) q' →
        Walk (env k d t) n' pc' m' (keep ++ (args ++ b)) q') →
      Walk (env k d t) n pc m (args ++ b) q) :
    Walk (env k d t) n pc m b q := by
  have eq (x : Nat) : (args ++ b).lookup x = b.lookup x := by
    rw [List.lookup_append]
    cases he : args.lookup x with
    | none => rfl
    | some v => rw [known.lookup he]; rfl
  have go := use (fun x v hx => live x v ((eq x).symm.trans hx)) (by
    intro pc' m' n' keep q' cont s hs
    refine cont s ⟨hs.pc,hs.mt,?_,trivial⟩
    intro x v hx
    apply hs.kn
    rw [List.lookup_append,eq,← List.lookup_append]
    exact hx)
  intro s hs
  exact go s ⟨hs.pc,hs.mt,fun x _ hx => hs.kn ((eq x).symm.trans hx),trivial⟩

end Walk
end Lachesis.SparseAttention
